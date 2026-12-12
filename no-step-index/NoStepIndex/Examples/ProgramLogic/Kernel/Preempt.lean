module

public import NoStepIndex.Examples.ProgramLogic.Kernel.Boot

/-! # A preemptive kernel on two harts

The second kernel on the context store of `Examples/ProgramLogic/Kernel/Store.lean` and the
scheduler of `Examples/ProgramLogic/Kernel/Sched.lean` (both reused unchanged): the processes run
with interrupts on and are preempted. Before any instruction of a process a timer trap may fire
(`epc := pc; pc := tvec; ie := 0`). The trap handler saves the process's registers in its trap
frame and yields to the scheduler of its hart through the switch; when the scheduler of some
hart, possibly the other one, resumes the process, the handler restores the registers and
returns to the interrupted instruction (`iret`: `pc := epc; ie := 1`).

**The program** (`preemptProg`): the scheduler (`0`–`21`), the switch as the `swtch` instruction
(`22`) and `yield` (`23`–`26`) of `Sched.lean`, the handler at the trap vector `aTvec = 27`,
`procA` at `41`, `procB` at `47`. The register `k0` is the kernel's (process code never uses it)
and `tp` is never written; a process uses `ra`, `a0`, `t0` (`UserRegs`). The trap frame of
process `p` is four cells: `tfRA p`, `tfA0 p`, `tfT0 p`, `tfEpc p` at `60 + p`, `62 + p`,
`64 + p`, `66 + p`. Everything up to the program is stated for every program with the handler
(`HasHandler P Sw sw`: its trap vector, the handler's code, and `yield`, which calls the switch at
`sw`, a switch point of `Sw`), whatever code implements the switch.

    27 TVEC:  load  k0, tp, 1     ; k0 := [curAddr h], the interrupted process p
    28        store ra, k0, 60    ; save ra, a0, t0 in the trap frame of p
    29        store a0, k0, 62
    30        store t0, k0, 64
    31        rdepc a0
    32        store a0, k0, 66    ; save the interrupted pc
    33        jal   YIELD         ; to the scheduler; resumed at 34 on some hart h'
    34        load  k0, tp, 1     ; k0 := [curAddr h'] = p (the scheduler of h' set it)
    35        load  a0, k0, 66
    36        wrepc a0
    37        load  ra, k0, 60    ; restore ra, a0, t0
    38        load  a0, k0, 62
    39        load  t0, k0, 64
    40        iret                ; pc := epc; ie := 1

    41 procA: ei; li t0, 0; 43: load a0, t0, 70; addi a0, a0, 1; store a0, t0, 70; j 43
    47 procB: ei; li t0, 0; 49: load a0, t0, 71; addi ra, a0, 3; store ra, t0, 72;
              addi a0, a0, 1; store a0, t0, 71; beqz t0, 49

**The resources.** `kernelSide p h` is what the kernel keeps for process `p` on hart `h`, which
the process's code never touches: `k0`, `tp`, `[curAddr h] ↦ p`, the trap frame of `p`, the save
cell of `p`'s context with `tokB` of it, and `tokA` of the scheduler's context of `h`.
`userRun p h a ρ` is a running process: `pc = a`, `ie = 1`, `epc` at any value, the registers `ρ`
in `ra a0 t0`, and `kernelSide p h`. On the way into the scheduler the handler turns them into
`procRun p h` of `Sched.lean`, keeping the trap frame.

**The handler's contract** (`handler_spec`) is a lemma about the code at the trap vector, for any
pair `(V, W)` of the client rules: from the state a trap leaves (`pc = aTvec`, `ie = 0`,
`epc = a`), the registers `ρ`, `kernelSide p h`, and a continuation that takes `userRun p h' a ρ`
on any hart `h'` into `V`, the configuration is in `W`. It is `yield_spec` between the saves and
the restores. In xv6's proof the contract is a guarded recursive predicate stored next to the trap
vector, since the code it returns to is verified against it; here it is not stored at all.

**Interruptible instructions** (`step_user`), at the pair `(X ∨ pwp X, pwp X)`: from
`userRun p h a ρ`, the instruction's own cells, and a continuation that takes `userRun p h' a' ρ'`
and the cells after the instruction, on any hart `h'`, into `X ∨ pwp X`, the configuration is in
`pwp X`. The trap may fire again and again before the instruction executes, each time moving the
process to the hart the scheduler picks. The proof is by coinduction (`pwp_acc`) with the family
`userAt` ("the process at `a` with `ρ`, the instruction's cells and the continuation, on some
hart"): the machine rule with interrupts on (`step_instr_user_trap`, from `step_instr_trap`) gives
the instruction's case, which is the continuation, and the trap's, in which `handler_spec` lands
back in the family. The corollaries `step_li_user`, `step_addi_user`, `step_load_user`,
`step_store_user`, `step_beqz_user` and `step_j_user` read like the rules of `Rules.lean` with
`userRun` in place of the bare registers, for any registers of the process (`UserReg`).

**The processes** (`procA_spec`, `procB_spec`), each as an arbitrary process `p`: from the
first-run entry with interrupts off through `ei` (`step_ei_start`), then the loop by
`pwp_pcoind`, the prefix by `pwp_idem`. They are straight-line uses of the interruptible rules and
never mention the handler or the scheduler; of the program they assume that it contains their
code and has the handler (`HasHandler`).

**The initialisation and safety** follow `Examples/ProgramLogic/Kernel/Coop.lean`, with the
contexts, payloads, boot and initialisation of `Examples/ProgramLogic/Kernel/Boot.lean` (`coopCs`,
`coopPay`, `kernelCtx_coop`, `boot_wp`): both processes are parked at their first-run entries, and
their initial records keep their trap frames and private cells (`preempt_wp`). `preempt_safe`: in
the closed world (the base `KBase`, `noLabelDec`), however the harts interleave and whenever the
traps fire, no thread of a configuration reachable from `([.boot], preemptInit)` is stuck.
Everything but `preempt_safe` is over any base `B` with a heap of machine cells
(`HeapIn MCell Nat B`) and any ghost state `GF` with invariants over a signature `U`. The
declarations up to the processes are in the namespace `Kernel.Preempt`; the kernel itself
(`preemptProg`, `preemptInit`, `preempt_wp`, `preempt_safe`) is in `Kernel`, as the other kernels
are. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex.Kernel.Preempt
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The layout and the handler -/

/-- The address of the trap handler. -/
abbrev aTvec : Nat := 27

/-- The trap-frame cell of process `p` that saves `ra`. -/
abbrev tfRA (p : Nat) : Nat := p + 60

/-- The trap-frame cell of process `p` that saves `a0`. -/
abbrev tfA0 (p : Nat) : Nat := p + 62

/-- The trap-frame cell of process `p` that saves `t0`. -/
abbrev tfT0 (p : Nat) : Nat := p + 64

/-- The trap-frame cell of process `p` that saves the interrupted program counter. -/
abbrev tfEpc (p : Nat) : Nat := p + 66

/-- The trap handler: save `ra`, `a0`, `t0` and the interrupted program counter in the trap frame
of the process named by `curAddr h` (`k0` is the kernel's register), yield to the scheduler, and,
resumed (maybe on the other hart), restore them from the trap frame of the process named by the
new hart's `curAddr` and return from the trap. -/
def handlerCode : List (Nat × Instr) :=
  [(27, .load .k0 .tp 1), (28, .store .ra .k0 60), (29, .store .a0 .k0 62),
    (30, .store .t0 .k0 64), (31, .rdepc .a0), (32, .store .a0 .k0 66), (33, .jal aYield),
    (34, .load .k0 .tp 1), (35, .load .a0 .k0 66), (36, .wrepc .a0), (37, .load .ra .k0 60),
    (38, .load .a0 .k0 62), (39, .load .t0 .k0 64), (40, .iret)]

/-- The program `P` has the trap handler: its trap vector is `aTvec`, and it contains the
handler's code and `yield`'s, which calls the switch at `sw`, a switch point of `Sw`. -/
structure HasHandler (P : Program) (Sw : Nat → Prop) (sw : Nat) : Prop where
  /-- The trap vector is the handler's address. -/
  tvec_eq : P.tvec = aTvec
  /-- The handler's code. -/
  handler : Contains P handlerCode
  /-- `yield`, which the handler calls. -/
  yield : Contains P (yieldCode sw)
  /-- The address that `yield` jumps to is a switch point. -/
  swtch : Sw sw

variable {B : Type} [UCMRA B] [HeapIn MCell Nat B] {GF : Type → Type} [∀ X, UCMRA (GF X)]
  {U : Type → Type} [InvIn GF U] {D : (r : Nat) → U (Carrier B GF r) → KProp Nat B GF}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat B GF}

/-! ## The resources of a preempted process -/

/-- The trap frame of process `p`, at any values. -/
abbrev trapFrame (p : Nat) : KProp Nat B GF :=
  iprop((∃ v, MCell.mem (tfRA p) ↦ₘ v) ∗ (∃ v, MCell.mem (tfA0 p) ↦ₘ v) ∗
    (∃ v, MCell.mem (tfT0 p) ↦ₘ v) ∗ ∃ v, MCell.mem (tfEpc p) ↦ₘ v)

/-- The kernel-side resources of process `p` running on hart `h` (one of the two): the kernel's
register `k0`, the thread pointer, the cell `curAddr h` naming `p`, the trap frame of `p`, the save
cell of `p`'s context, `tokB` of it (`p` is running), and `tokA` of the scheduler's context of `h`
(the right to switch back to it). The process's code touches none of them. -/
abbrev kernelSide (p h : Nat) : KProp Nat B GF :=
  iprop(⌜h < 2⌝ ∗ (∃ v, MCell.reg h .k0 ↦ₘ v) ∗ MCell.reg h .tp ↦ₘ sctxAddr h ∗
    MCell.mem (curAddr h) ↦ₘ p ∗ trapFrame p ∗ (∃ v, MCell.mem (ctxAddr p) ↦ₘ v) ∗
    tokB (ctxAddr p) ∗ tokA (sctxAddr h))

/-- The values of the registers a process uses: `ra`, `a0`, `t0`. -/
structure UserRegs where
  /-- The value of `ra`. -/
  ra : Nat
  /-- The value of `a0`. -/
  a0 : Nat
  /-- The value of `t0`. -/
  t0 : Nat

/-- The registers a process may use. -/
abbrev UserReg (r : Reg) : Prop := r = .ra ∨ r = .a0 ∨ r = .t0

namespace UserRegs

/-- The value of a register (`0` for a register a process does not use). -/
abbrev get (ρ : UserRegs) : Reg → Nat
  | .ra => ρ.ra
  | .a0 => ρ.a0
  | .t0 => ρ.t0
  | _ => 0

/-- Set a register (no change for a register a process does not use). -/
abbrev set (ρ : UserRegs) : Reg → Nat → UserRegs
  | .ra, v => ⟨v, ρ.a0, ρ.t0⟩
  | .a0, v => ⟨ρ.ra, v, ρ.t0⟩
  | .t0, v => ⟨ρ.ra, ρ.a0, v⟩
  | _, _ => ρ

/-- The registers after an instruction that writes `wr` (at most one register). -/
def update (ρ : UserRegs) : Option (Reg × Nat) → UserRegs
  | none => ρ
  | some (r, v) => ρ.set r v

/-- The value written to the register `r` by an instruction that writes `wr`, if any. -/
def writeOf (r : Reg) : Option (Reg × Nat) → Option Nat
  | some (r', v) => if r' = r then some v else none
  | none => none

end UserRegs

/-- The resources of process `p` running with interrupts on, on hart `h`, at the address `a`, with
the registers `ρ`: the program counter, the interrupt flag at `1`, `epc` (which a trap writes) at
any value, the three registers of the process, and the kernel side. -/
abbrev userRun (p h a : Nat) (ρ : UserRegs) : KProp Nat B GF :=
  iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 1 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ MCell.reg h .ra ↦ₘ ρ.ra ∗
    MCell.reg h .a0 ↦ₘ ρ.a0 ∗ MCell.reg h .t0 ↦ₘ ρ.t0 ∗ kernelSide p h)

/-! ## The handler's contract -/

variable {V W : KCfg Nat B GF P → KProp Nat B GF}

/-- **The handler's contract**, for any pair `(V, W)` of the client rules (`hstep`, `hsw`, and
`hWV` to chain the steps). Hart `h` at `aTvec` with interrupts off and `epc` at `a`, as a timer
trap leaves it, with the registers `ρ` of the interrupted process `p` and its kernel side: the
handler saves the registers and `a` in the trap frame of `p`, yields (`yield_spec`), and, resumed
on any hart `h'`, restores them and returns to `a` with interrupts on. The continuation gets the
same registers and the kernel side on `h'`. The interrupted code's own resources do not appear:
they stay in the continuation. -/
theorem handler_spec (hH : HasHandler P Sw sw) (hK : KernelCtx cs Pay)
    (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a)
    (hsw : ∀ a, swtchSpec 1 P Sw cs Pay V a ⊢ W a) (hWV : ∀ a, W a ⊢ V a)
    {p h a : Nat} {ρ : UserRegs} (hp : p < 2) {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aTvec ∗ MCell.ie h ↦ₘ 0 ∗ MCell.epc h ↦ₘ a ∗ MCell.reg h .ra ↦ₘ ρ.ra ∗
      MCell.reg h .a0 ↦ₘ ρ.a0 ∗ MCell.reg h .t0 ↦ₘ ρ.t0 ∗ kernelSide p h ∗
      ∀ h', userRun p h' a ρ -∗ V (cut 1, .run h', Φ)) ⊢ W (cut 1, .run h, Φ) := by
  have hc := hH.handler
  have i27 : P.instr 27 = some (.load .k0 .tp 1) := hc.get (by simp [handlerCode])
  have i28 : P.instr 28 = some (.store .ra .k0 60) := hc.get (by simp [handlerCode])
  have i29 : P.instr 29 = some (.store .a0 .k0 62) := hc.get (by simp [handlerCode])
  have i30 : P.instr 30 = some (.store .t0 .k0 64) := hc.get (by simp [handlerCode])
  have i31 : P.instr 31 = some (.rdepc .a0) := hc.get (by simp [handlerCode])
  have i32 : P.instr 32 = some (.store .a0 .k0 66) := hc.get (by simp [handlerCode])
  have i33 : P.instr 33 = some (.jal aYield) := hc.get (by simp [handlerCode])
  have i34 : P.instr 34 = some (.load .k0 .tp 1) := hc.get (by simp [handlerCode])
  have i35 : P.instr 35 = some (.load .a0 .k0 66) := hc.get (by simp [handlerCode])
  have i36 : P.instr 36 = some (.wrepc .a0) := hc.get (by simp [handlerCode])
  have i37 : P.instr 37 = some (.load .ra .k0 60) := hc.get (by simp [handlerCode])
  have i38 : P.instr 38 = some (.load .a0 .k0 62) := hc.get (by simp [handlerCode])
  have i39 : P.instr 39 = some (.load .t0 .k0 64) := hc.get (by simp [handlerCode])
  have i40 : P.instr 40 = some .iret := hc.get (by simp [handlerCode])
  iintro ⟨Hpc, Hie, Hepc, Hra, Ha0, Ht0, ⟨%hh, ⟨%vk, Hk0⟩, Htp, Hcur,
    ⟨⟨%f₁, Hf₁⟩, ⟨%f₂, Hf₂⟩, ⟨%f₃, Hf₃⟩, ⟨%f₄, Hf₄⟩⟩, Hctx, HB, HAs⟩, HK⟩
  -- `load k0 tp 1`: the interrupted process
  iapply step_load hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p) i27
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iapply hWV
  -- save `ra`, `a0`, `t0`
  iapply step_store hstep (v := ρ.ra) (x := p) (off := 60) (m := f₁) i28
  iframe Hpc Hie Hra Hk0 Hf₁
  iintro ⟨Hpc, Hie, Hra, Hk0, Hf₁⟩
  iapply hWV
  iapply step_store hstep (v := ρ.a0) (x := p) (off := 62) (m := f₂) i29
  iframe Hpc Hie Ha0 Hk0 Hf₂
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hf₂⟩
  iapply hWV
  iapply step_store hstep (v := ρ.t0) (x := p) (off := 64) (m := f₃) i30
  iframe Hpc Hie Ht0 Hk0 Hf₃
  iintro ⟨Hpc, Hie, Ht0, Hk0, Hf₃⟩
  iapply hWV
  -- save the interrupted program counter
  iapply step_rdepc hstep (v := ρ.a0) (e := a) i31
  iframe Hpc Hie Ha0 Hepc
  iintro ⟨Hpc, Hie, Ha0, Hepc⟩
  iapply hWV
  iapply step_store hstep (v := a) (x := p) (off := 66) (m := f₄) i32
  iframe Hpc Hie Ha0 Hk0 Hf₄
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hf₄⟩
  iapply hWV
  -- `jal yield`
  iapply step_jal hstep (r := ρ.ra) i33
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iapply hWV
  iapply yield_spec hH.yield hH.swtch hK hstep hsw hWV hp (r := 33 + 1)
  iframe Hpc Hra
  isplitl [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply procRun_intro (va := a) (vk := p) hh
    iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  -- resumed on hart `h'`
  iintro %h' Hpc Hra
    ⟨⟨%hh', Hie, ⟨%e, Hepc⟩, ⟨%va, Ha0⟩, ⟨%vt, Ht0⟩, ⟨%vk', Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩
  iapply hWV
  -- `load k0 tp 1`: the process that the scheduler of `h'` resumed
  iapply step_load hstep (v := vk') (x := sctxAddr h') (off := 1) (m := p) i34
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iapply hWV
  -- restore the interrupted program counter
  iapply step_load hstep (v := va) (x := p) (off := 66) (m := a) i35
  iframe Hpc Hie Ha0 Hk0 Hf₄
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hf₄⟩
  iapply hWV
  iapply step_wrepc hstep (v := a) (e := e) i36
  iframe Hpc Hie Ha0 Hepc
  iintro ⟨Hpc, Hie, Ha0, Hepc⟩
  iapply hWV
  -- restore `ra`, `a0`, `t0`
  iapply step_load hstep (v := 33 + 1) (x := p) (off := 60) (m := ρ.ra) i37
  iframe Hpc Hie Hra Hk0 Hf₁
  iintro ⟨Hpc, Hie, Hra, Hk0, Hf₁⟩
  iapply hWV
  iapply step_load hstep (v := a) (x := p) (off := 62) (m := ρ.a0) i38
  iframe Hpc Hie Ha0 Hk0 Hf₂
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hf₂⟩
  iapply hWV
  iapply step_load hstep (v := vt) (x := p) (off := 64) (m := ρ.t0) i39
  iframe Hpc Hie Ht0 Hk0 Hf₃
  iintro ⟨Hpc, Hie, Ht0, Hk0, Hf₃⟩
  iapply hWV
  -- `iret`
  iapply step_iret hstep (e := a) i40
  iframe Hpc Hie Hepc
  iintro ⟨Hpc, Hie, Hepc⟩
  iapply HK $$ %h'
  unfold userRun kernelSide trapFrame
  iframe Hpc Hie Hra Ha0 Ht0 Htp Hcur Hctx HB HAs
  isplitl [Hepc]
  · iexists a; iexact Hepc
  isplitr
  · ipureintro; exact hh'
  isplitl [Hk0]
  · iexists p; iexact Hk0
  iframe Hf₁ Hf₂ Hf₃ Hf₄

/-! ## Interruptible instructions -/

/-- The footprint of the registers of a process on hart `h`, at the values `ρ`, for an
instruction that writes `wr`: all three are read, at most one is written. -/
abbrev uSlots (h : Nat) (ρ : UserRegs) (wr : Option (Reg × Nat)) : List Slot :=
  [(.reg h .ra, ρ.ra, .ofOption (UserRegs.writeOf .ra wr)),
    (.reg h .a0, ρ.a0, .ofOption (UserRegs.writeOf .a0 wr)),
    (.reg h .t0, ρ.t0, .ofOption (UserRegs.writeOf .t0 wr))]

/-- The cells of the registers (whole) and of `rest`, before the instruction. -/
theorem uSlots_pre {h : Nat} {ρ : UserRegs} {wr : Option (Reg × Nat)} {rest : List Slot} :
    (uSlots h ρ wr ++ rest).map Slot.pre =
      (.reg h .ra, 1, ρ.ra) :: (.reg h .a0, 1, ρ.a0) :: (.reg h .t0, 1, ρ.t0) ::
        rest.map Slot.pre := by
  simp [Slot.pre]

/-- The cells of the registers (whole) and of `rest`, after the instruction: the registers are
`ρ.update wr`. -/
theorem uSlots_post {h : Nat} {ρ : UserRegs} {wr : Option (Reg × Nat)} {rest : List Slot} :
    (uSlots h ρ wr ++ rest).map Slot.post =
      (.reg h .ra, 1, (ρ.update wr).ra) :: (.reg h .a0, 1, (ρ.update wr).a0) ::
        (.reg h .t0, 1, (ρ.update wr).t0) :: rest.map Slot.post := by
  rcases wr with _ | ⟨r, v⟩
  · rfl
  · cases r <;> rfl

/-- The core rule with interrupts on (`step_instr_trap`), for an instruction of a process: its
footprint is the three registers `ρ`, of which it writes `wr`, and the cells `rest`. The
continuation is the conjunction of the instruction's case (the registers `ρ.update wr`, the cells of
`rest` after it) and the timer trap's (all unchanged, `epc` at `a`). -/
theorem step_instr_user_trap (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a) {h a a' : Nat}
    {i : Instr} (hi : P.instr a = some i) {ρ : UserRegs} {wr : Option (Reg × Nat)}
    {rest : List Slot}
    (hexec : ∀ σ : MState, σ (.pc h) = some a → σ (.ie h) = some 1 →
      (∀ s ∈ uSlots h ρ wr ++ rest, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((onSlots h a a' none (uSlots h ρ wr ++ rest)).filterMap Slot.write))
    {E : NSet (IName Nat)} {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 1 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ MCell.reg h .ra ↦ₘ ρ.ra ∗
      MCell.reg h .a0 ↦ₘ ρ.a0 ∗ MCell.reg h .t0 ↦ₘ ρ.t0 ∗ cells (rest.map Slot.pre) ∗
      ((MCell.pc h ↦ₘ a' -∗ MCell.ie h ↦ₘ 1 -∗ (∃ e, MCell.epc h ↦ₘ e) -∗
          MCell.reg h .ra ↦ₘ (ρ.update wr).ra -∗ MCell.reg h .a0 ↦ₘ (ρ.update wr).a0 -∗
          MCell.reg h .t0 ↦ₘ (ρ.update wr).t0 -∗ cells (rest.map Slot.post) -∗ V (E, .run h, Φ)) ∧
        (MCell.pc h ↦ₘ P.tvec -∗ MCell.ie h ↦ₘ 0 -∗ MCell.epc h ↦ₘ a -∗ MCell.reg h .ra ↦ₘ ρ.ra -∗
          MCell.reg h .a0 ↦ₘ ρ.a0 -∗ MCell.reg h .t0 ↦ₘ ρ.t0 -∗ cells (rest.map Slot.pre) -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) := by
  refine Entails.trans ?_ (step_instr_trap hstep hi (a' := a') (ie' := none)
    (rest := uSlots h ρ wr ++ rest) hexec)
  rw [uSlots_pre, uSlots_post]
  simp only [cellsK, cellsT, Option.getD_none]
  iintro ⟨Hpc, Hie, Hepc, Hra, Ha0, Ht0, Hc, HK⟩
  iframe Hpc Hie Hepc Hra Ha0 Ht0
  iapply (cellsK_iff _ _).2
  iframe Hc
  isplit
  · iintro ⟨Hpc, Hie, Hepc, Hc⟩
    icases (cells_cons _ _ _ _).1 $$ Hc with ⟨Hra, Hc⟩
    icases (cells_cons _ _ _ _).1 $$ Hc with ⟨Ha0, Hc⟩
    icases (cells_cons _ _ _ _).1 $$ Hc with ⟨Ht0, Hc⟩
    icases HK with ⟨HK, -⟩
    iapply HK $$ Hpc Hie Hepc Hra Ha0 Ht0 Hc
  · iintro ⟨Hpc, Hie, Hepc, Hc⟩
    icases (cells_cons _ _ _ _).1 $$ Hc with ⟨Hra, Hc⟩
    icases (cells_cons _ _ _ _).1 $$ Hc with ⟨Ha0, Hc⟩
    icases (cells_cons _ _ _ _).1 $$ Hc with ⟨Ht0, Hc⟩
    icases HK with ⟨-, HK⟩
    iapply HK $$ Hpc Hie Hepc Hra Ha0 Ht0 Hc

/-- The family of the generic interruptible step: on some hart, process `p` at `a` with the
registers `ρ`, and `Q` (the instruction's cells and the continuation, which do not depend on the
hart). -/
abbrev userAt (p a : Nat) (ρ : UserRegs) (Q : KProp Nat B GF) (Φ : Empty → KProp Nat B GF) :
    KCfg Nat B GF P → KProp Nat B GF := fun c =>
  iprop(∃ h, ⌜c.1 = cut 1 ∧ c.2.1 = .run h ∧ c.2.2 = Φ⌝ ∗ userRun p h a ρ ∗ Q)

/-- **The generic interruptible step.** Process `p` at the instruction `i` (address `a`), with
interrupts on, its registers `ρ` (of which `i` writes `wr`) and its other cells `rest` (`hexec`,
on every hart, as in `step_instr_trap`): if for every hart `h'` the instruction's result
(`userRun` at `a'` with the registers `ρ.update wr`, the cells of `rest` after it) is in the
coinduction hypothesis `X` or in `pwp X`, the configuration is in `pwp X`.

The timer trap may fire before the instruction, again and again, each time moving the process to
a hart chosen by the scheduler. The proof is by coinduction (`pwp_acc`) with the family
`userAt` of "the process at `a` with `ρ`, the cells and the continuation, on some hart": the
machine rule with interrupts on (`step_instr_user_trap`) gives the instruction's case, which is
the continuation, and the trap's, in which the handler (`handler_spec`) brings the process back
into the family. -/
theorem step_user (hH : HasHandler P Sw sw) (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2)
    {a a' : Nat} {i : Instr} (hi : P.instr a = some i) {ρ : UserRegs}
    {wr : Option (Reg × Nat)} {rest : List Slot}
    (hexec : ∀ (h : Nat) (σ : MState), σ (.pc h) = some a → σ (.ie h) = some 1 →
      (∀ s ∈ uSlots h ρ wr ++ rest, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((onSlots h a a' none (uSlots h ρ wr ++ rest)).filterMap Slot.write))
    {X : KCfg Nat B GF P → KProp Nat B GF} {h : Nat} {Φ : Empty → KProp Nat B GF} :
    iprop(userRun p h a ρ ∗ cellsK (rest.map Slot.pre) iprop(∀ h',
      userRun p h' a' (ρ.update wr) -∗ cellsW (rest.map Slot.post) iprop(X (cut 1, .run h', Φ) ∨
        pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ))) ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h) Φ := by
  refine Entails.trans ?_ (pwp_acc (Y := userAt p a ρ
    (cellsK (rest.map Slot.pre) iprop(∀ h', userRun p h' a' (ρ.update wr) -∗
      cellsW (rest.map Slot.post) iprop(X (cut 1, .run h', Φ) ∨
        pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ))) Φ) ?_)
  · iintro ⟨Hrun, HQ⟩
    iexists h
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitl [Hrun]
    · iexact Hrun
    · iexact HQ
  rintro ⟨E, e, Ψ⟩
  iintro ⟨%h, %hc, ⟨Hpc, Hie, Hepc, Hra, Ha0, Ht0, Hks⟩, HQ⟩
  obtain ⟨rfl, rfl, rfl⟩ := hc
  icases (cellsK_iff _ _).1 $$ HQ with ⟨Hc, HK⟩
  iapply step_instr_user_trap pwp_hstep hi (hexec h)
  iframe Hpc Hie Hepc Hra Ha0 Ht0 Hc
  isplit
  · -- the instruction: its continuation
    iintro Hpc Hie Hepc Hra Ha0 Ht0 Hc
    ihave H := HK $$ %h [Hpc Hie Hepc Hra Ha0 Ht0 Hks]
    · unfold userRun
      iframe Hpc Hie Hepc Hra Ha0 Ht0 Hks
    ihave H := cellsW_elim _ _ $$ [H Hc]
    · isplitl [H]
      · iexact H
      · iexact Hc
    icases H with (H | H)
    · ileft; ileft; iexact H
    · iright
      iapply pwp_mono_hyp (fun _ => or_intro_l)
      iexact H
  · -- the timer trap: the handler, back in the family on the hart that resumes the process
    rw [hH.tvec_eq]
    iintro Hpc Hie Hepc Hra Ha0 Ht0 Hc
    iright
    iapply handler_spec hH hK pwp_hstep pwp_hsw (fun _ => or_intro_r) hp
    iframe Hpc Hie Hepc Hra Ha0 Ht0 Hks
    iintro %h' Hrun
    ileft; iright
    iexists h'
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitl [Hrun]
    · iexact Hrun
    iapply (cellsK_iff _ _).2
    isplitl [Hc]
    · iexact Hc
    · iexact HK

/-- Discharge the hypothesis `hexec` of `step_user` for an instruction whose registers are among
the process's: the writes of the instruction, computed from the values of its footprint. -/
local macro "uexec_tac" : tactic => `(tactic| (
  intro _ σ _ _ hσ
  simp only [uSlots, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, List.not_mem_nil, false_imp_iff, imp_true_iff,
    implies_true, and_true] at hσ
  simp_all [Instr.exec, UserRegs.get, UserRegs.writeOf] <;> rfl))

/-! The rules of the instructions a process uses, with interrupts on, at the pair
`(X ∨ pwp X, pwp X)`: each is `step_user` at the instruction's footprint. The registers are
any of the process's (`UserReg`), equal or not. -/

section user

variable (hH : HasHandler P Sw sw) (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2) {h a : Nat}
  {ρ : UserRegs} {X : KCfg Nat B GF P → KProp Nat B GF} {Φ : Empty → KProp Nat B GF}
include hH hK hp

/-- `li rd n`, interruptible. -/
theorem step_li_user {rd : Reg} {n : Nat} (hrd : UserReg rd)
    (hi : P.instr a = some (.li rd n)) :
    iprop(userRun p h a ρ ∗ ∀ h', userRun p h' (a + 1) (ρ.set rd n) -∗
      (X (cut 1, .run h', Φ) ∨
        pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ)) ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h) Φ :=
  step_user hH hK hp hi (wr := some (rd, n)) (rest := [])
    (by rcases hrd with rfl | rfl | rfl <;> uexec_tac)

/-- `addi rd rs n`, interruptible (`rd` and `rs` may be equal). -/
theorem step_addi_user {rd rs : Reg} {n : Nat} (hrd : UserReg rd) (hrs : UserReg rs)
    (hi : P.instr a = some (.addi rd rs n)) :
    iprop(userRun p h a ρ ∗ ∀ h', userRun p h' (a + 1) (ρ.set rd (ρ.get rs + n)) -∗
      (X (cut 1, .run h', Φ) ∨
        pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ)) ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h) Φ :=
  step_user hH hK hp hi (wr := some (rd, ρ.get rs + n)) (rest := [])
    (by rcases hrd with rfl | rfl | rfl <;> rcases hrs with rfl | rfl | rfl <;> uexec_tac)

/-- `load rd rb off`, interruptible (`rd` and `rb` may be equal). -/
theorem step_load_user {rd rb : Reg} {off m : Nat} (hrd : UserReg rd) (hrb : UserReg rb)
    (hi : P.instr a = some (.load rd rb off)) :
    iprop(userRun p h a ρ ∗ MCell.mem (ρ.get rb + off) ↦ₘ m ∗
      ∀ h', userRun p h' (a + 1) (ρ.set rd m) -∗ MCell.mem (ρ.get rb + off) ↦ₘ m -∗
        (X (cut 1, .run h', Φ) ∨
          pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ)) ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h) Φ :=
  step_user hH hK hp hi (wr := some (rd, m)) (rest := [(.mem (ρ.get rb + off), m, .read 1)])
    (by rcases hrd with rfl | rfl | rfl <;> rcases hrb with rfl | rfl | rfl <;> uexec_tac)

/-- `store rs rb off`, interruptible (`rs` and `rb` may be equal). -/
theorem step_store_user {rs rb : Reg} {off m : Nat} (hrs : UserReg rs) (hrb : UserReg rb)
    (hi : P.instr a = some (.store rs rb off)) :
    iprop(userRun p h a ρ ∗ MCell.mem (ρ.get rb + off) ↦ₘ m ∗
      ∀ h', userRun p h' (a + 1) ρ -∗ MCell.mem (ρ.get rb + off) ↦ₘ ρ.get rs -∗
        (X (cut 1, .run h', Φ) ∨
          pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ)) ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h) Φ :=
  step_user hH hK hp hi (wr := none) (rest := [(.mem (ρ.get rb + off), m, .write (ρ.get rs))])
    (by rcases hrs with rfl | rfl | rfl <;> rcases hrb with rfl | rfl | rfl <;> uexec_tac)

/-- `beqz r t`, interruptible. -/
theorem step_beqz_user {r : Reg} {t : Nat} (hr : UserReg r)
    (hi : P.instr a = some (.beqz r t)) :
    iprop(userRun p h a ρ ∗ ∀ h', userRun p h' (if ρ.get r = 0 then t else a + 1) ρ -∗
      (X (cut 1, .run h', Φ) ∨
        pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ)) ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h) Φ :=
  step_user hH hK hp hi (wr := none) (rest := [])
    (by rcases hr with rfl | rfl | rfl <;> uexec_tac)

/-- `j t`, interruptible. -/
theorem step_j_user {t : Nat} (hi : P.instr a = some (.j t)) :
    iprop(userRun p h a ρ ∗ ∀ h', userRun p h' t ρ -∗
      (X (cut 1, .run h', Φ) ∨
        pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h') Φ)) ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) X (cut 1) (.run h) Φ :=
  step_user hH hK hp hi (wr := none) (rest := []) (by uexec_tac)

end user

/-! ## The processes -/

/-- The first instruction of a process, `ei`, with interrupts still off, for any pair `(V, W)`
(`hstep`): from the resources of process `p` resumed for the first time on hart `h` (`procRun`,
from the payload of its context), the return address `r` in `ra` and its trap frame, interrupts
are enabled and the process runs (`userRun`), with `r` in `ra`. -/
theorem step_ei_start (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a) {p h a r : Nat}
    (hi : P.instr a = some .ei) {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.reg h .ra ↦ₘ r ∗ procRun p h ∗ trapFrame p ∗
      ∀ v₂ v₃, userRun p h (a + 1) ⟨r, v₂, v₃⟩ -∗ V (cut 1, .run h, Φ)) ⊢
      W (cut 1, .run h, Φ) := by
  iintro ⟨Hpc, Hra, ⟨⟨%hh, Hie, Hepc, ⟨%v₂, Ha0⟩, ⟨%v₃, Ht0⟩, Hk0, Htp, Hcur, HAs⟩, Hctx, HB⟩,
    Htf, HK⟩
  iapply step_ei hstep hi
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  iapply HK $$ %v₂ %v₃
  unfold userRun kernelSide
  iframe Hpc Hie Hepc Hra Ha0 Ht0 Hk0 Htp Hcur Htf Hctx HB HAs
  ipureintro; exact hh

/-- The first-run entry of `procA`. -/
abbrev aEntryA : Nat := 41

/-- The loop of `procA`. -/
abbrev aLoopA : Nat := 43

/-- The counter of `procA`. -/
abbrev cntA : Nat := 70

/-- `procA`: enable interrupts, then increment the counter `[cntA]`, for ever. -/
def procACode : List (Nat × Instr) :=
  [(41, .ei), (42, .li .t0 0), (43, .load .a0 .t0 70), (44, .addi .a0 .a0 1),
    (45, .store .a0 .t0 70), (46, .j aLoopA)]

/-- The first-run entry of `procB`. -/
abbrev aEntryB : Nat := 47

/-- The loop of `procB`. -/
abbrev aLoopB : Nat := 49

/-- The counter of `procB`. -/
abbrev cntB : Nat := 71

/-- The second private cell of `procB`. -/
abbrev auxB : Nat := 72

/-- `procB`: enable interrupts, then, for ever, write the counter `[cntB]` plus `3` to `[auxB]`
(through `ra`) and increment the counter; the loop closes with a branch on `t0 = 0`. -/
def procBCode : List (Nat × Instr) :=
  [(47, .ei), (48, .li .t0 0), (49, .load .a0 .t0 71), (50, .addi .ra .a0 3),
    (51, .store .ra .t0 72), (52, .addi .a0 .a0 1), (53, .store .a0 .t0 71),
    (54, .beqz .t0 aLoopB)]

/-- The loop head of `procA` as process `p`: on some hart, at the loop, with `t0` at `0`, and the
counter. -/
abbrev procAHyp (p : Nat) : KCfg Nat B GF P → KProp Nat B GF := fun c =>
  iprop(∃ h r v n, ⌜c.1 = cut 1 ∧ c.2.1 = .run h⌝ ∗ userRun p h aLoopA ⟨r, v, 0⟩ ∗
    MCell.mem cntA ↦ₘ n)

/-- One round of `procA`, by the interruptible rules alone. -/
theorem procAHyp_pwp (hH : HasHandler P Sw sw) (hP : Contains P procACode) (hK : KernelCtx cs Pay)
    {p : Nat} (hp : p < 2) (c : KCfg Nat B GF P) :
    procAHyp p c ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (procAHyp p) c.1 c.2.1 c.2.2 := by
  obtain ⟨E, e, Φ⟩ := c
  have i43 : P.instr 43 = some (.load .a0 .t0 70) := hP.get (by simp [procACode])
  have i44 : P.instr 44 = some (.addi .a0 .a0 1) := hP.get (by simp [procACode])
  have i45 : P.instr 45 = some (.store .a0 .t0 70) := hP.get (by simp [procACode])
  have i46 : P.instr 46 = some (.j aLoopA) := hP.get (by simp [procACode])
  iintro ⟨%h, %r, %v, %n, %hc, Hrun, Hc⟩
  obtain ⟨rfl, rfl⟩ := hc
  iapply step_load_user hH hK hp (by decide) (by decide) i43 (m := n)
  iframe Hrun Hc
  iintro %h₁ Hrun Hc
  iright
  iapply step_addi_user hH hK hp (by decide) (by decide) i44
  iframe Hrun
  iintro %h₂ Hrun
  iright
  iapply step_store_user hH hK hp (by decide) (by decide) i45 (m := n)
  iframe Hrun Hc
  iintro %h₃ Hrun Hc
  iright
  iapply step_j_user hH hK hp i46
  iframe Hrun
  iintro %h₄ Hrun
  ileft
  iexists h₄, r, n + 1, n + 1
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hrun Hc

/-- **`procA`** as process `p`, from its first-run entry on hart `h` with interrupts off: the
resources of `p` resumed on `h`, its trap frame and its counter. After `ei` it runs with
interrupts on, by the interruptible rules: nothing about the handler, the scheduler or the other
process. The loop is by `pwp_pcoind`, the prefix by `pwp_idem`. -/
theorem procA_spec (hH : HasHandler P Sw sw) (hP : Contains P procACode) (hK : KernelCtx cs Pay)
    {p h r : Nat} (hp : p < 2) {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aEntryA ∗ MCell.reg h .ra ↦ₘ r ∗ procRun p h ∗ trapFrame p ∗
      (∃ n, MCell.mem cntA ↦ₘ n)) ⊢ kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  have i41 : P.instr 41 = some .ei := hP.get (by simp [procACode])
  have i42 : P.instr 42 = some (.li .t0 0) := hP.get (by simp [procACode])
  iintro ⟨Hpc, Hra, Hrun, Htf, ⟨%n, Hc⟩⟩
  iapply pwp_idem
  iapply pwp_mono_hyp
    (fun c => pwp_pcoind (procAHyp_pwp (D := D) hH hP hK hp) (E := c.1)
      (e := c.2.1) (Φ := c.2.2))
  iapply step_ei_start pwp_hstep i41
  iframe Hpc Hra Hrun Htf
  iintro %v₂ %v₃ Hrun
  iright
  iapply step_li_user hH hK hp (by decide) i42
  iframe Hrun
  iintro %h' Hrun
  ileft
  iexists h', r, v₂, n
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hrun Hc

/-- The loop head of `procB` as process `p`: on some hart, at the loop, with `t0` at `0`, and the
two private cells. -/
abbrev procBHyp (p : Nat) : KCfg Nat B GF P → KProp Nat B GF := fun c =>
  iprop(∃ h r v n m, ⌜c.1 = cut 1 ∧ c.2.1 = .run h⌝ ∗ userRun p h aLoopB ⟨r, v, 0⟩ ∗
    MCell.mem cntB ↦ₘ n ∗ MCell.mem auxB ↦ₘ m)

/-- One round of `procB`, by the interruptible rules alone. -/
theorem procBHyp_pwp (hH : HasHandler P Sw sw) (hP : Contains P procBCode) (hK : KernelCtx cs Pay)
    {p : Nat} (hp : p < 2) (c : KCfg Nat B GF P) :
    procBHyp p c ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (procBHyp p) c.1 c.2.1 c.2.2 := by
  obtain ⟨E, e, Φ⟩ := c
  have i49 : P.instr 49 = some (.load .a0 .t0 71) := hP.get (by simp [procBCode])
  have i50 : P.instr 50 = some (.addi .ra .a0 3) := hP.get (by simp [procBCode])
  have i51 : P.instr 51 = some (.store .ra .t0 72) := hP.get (by simp [procBCode])
  have i52 : P.instr 52 = some (.addi .a0 .a0 1) := hP.get (by simp [procBCode])
  have i53 : P.instr 53 = some (.store .a0 .t0 71) := hP.get (by simp [procBCode])
  have i54 : P.instr 54 = some (.beqz .t0 aLoopB) := hP.get (by simp [procBCode])
  iintro ⟨%h, %r, %v, %n, %m, %hc, Hrun, Hc, Hx⟩
  obtain ⟨rfl, rfl⟩ := hc
  iapply step_load_user hH hK hp (by decide) (by decide) i49 (m := n)
  iframe Hrun Hc
  iintro %h₁ Hrun Hc
  iright
  iapply step_addi_user hH hK hp (by decide) (by decide) i50
  iframe Hrun
  iintro %h₂ Hrun
  iright
  iapply step_store_user hH hK hp (by decide) (by decide) i51 (m := m)
  iframe Hrun Hx
  iintro %h₃ Hrun Hx
  iright
  iapply step_addi_user hH hK hp (by decide) (by decide) i52
  iframe Hrun
  iintro %h₄ Hrun
  iright
  iapply step_store_user hH hK hp (by decide) (by decide) i53 (m := n)
  iframe Hrun Hc
  iintro %h₅ Hrun Hc
  iright
  iapply step_beqz_user hH hK hp (by decide) i54
  iframe Hrun
  iintro %h₆ Hrun
  simp only [UserRegs.set, UserRegs.get, ↓reduceIte]
  ileft
  iexists h₆, n + 3, n + 1, n + 1, n + 3
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hrun Hc Hx

/-- **`procB`** as process `p`, from its first-run entry on hart `h` with interrupts off: the
resources of `p` resumed on `h`, its trap frame and its two private cells; as `procA_spec`. -/
theorem procB_spec (hH : HasHandler P Sw sw) (hP : Contains P procBCode) (hK : KernelCtx cs Pay)
    {p h r : Nat} (hp : p < 2) {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aEntryB ∗ MCell.reg h .ra ↦ₘ r ∗ procRun p h ∗ trapFrame p ∗
      (∃ n, MCell.mem cntB ↦ₘ n) ∗ (∃ m, MCell.mem auxB ↦ₘ m)) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  have i47 : P.instr 47 = some .ei := hP.get (by simp [procBCode])
  have i48 : P.instr 48 = some (.li .t0 0) := hP.get (by simp [procBCode])
  iintro ⟨Hpc, Hra, Hrun, Htf, ⟨%n, Hc⟩, ⟨%m, Hx⟩⟩
  iapply pwp_idem
  iapply pwp_mono_hyp
    (fun c => pwp_pcoind (procBHyp_pwp (D := D) hH hP hK hp) (E := c.1)
      (e := c.2.1) (Φ := c.2.2))
  iapply step_ei_start pwp_hstep i47
  iframe Hpc Hra Hrun Htf
  iintro %v₂ %v₃ Hrun
  iright
  iapply step_li_user hH hK hp (by decide) i48
  iframe Hrun
  iintro %h' Hrun
  ileft
  iexists h', r, v₂, n, m
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hrun Hc Hx

/-- The initial continuation of process `p` running `procA`: resumed at its first-run entry on
any hart with its payload, from its trap frame and its counter (`procA_spec`, by
`resume_of_kwp`). -/
theorem procA_resume (hH : HasHandler P Sw sw) (hP : Contains P procACode) (hK : KernelCtx cs Pay)
    {p : Nat} (hp : p < 2) :
    iprop(trapFrame p ∗ ∃ n, MCell.mem cntA ↦ₘ n) ⊢
      resume 1 P Pay (fun a => kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2) (ctxAddr p) aEntryA :=
  resume_of_kwp hK hp fun _ => procA_spec hH hP hK hp

/-- The initial continuation of process `p` running `procB`: resumed at its first-run entry on
any hart with its payload, from its trap frame and its two private cells (`procB_spec`, by
`resume_of_kwp`). -/
theorem procB_resume (hH : HasHandler P Sw sw) (hP : Contains P procBCode) (hK : KernelCtx cs Pay)
    {p : Nat} (hp : p < 2) :
    iprop(trapFrame p ∗ (∃ n, MCell.mem cntB ↦ₘ n) ∗ (∃ m, MCell.mem auxB ↦ₘ m)) ⊢
      resume 1 P Pay (fun a => kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2) (ctxAddr p) aEntryB :=
  resume_of_kwp hK hp fun _ => procB_spec hH hP hK hp

end NoStepIndex.Kernel.Preempt

/-! ## The program

The kernel itself (its program, initial state, initialisation and safety) is in the namespace of
the kernels, as the other kernels are; the declarations above stay in `Kernel.Preempt`. -/

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Preempt

variable {B : Type} [UCMRA B] [HeapIn MCell Nat B] {GF : Type → Type} [∀ X, UCMRA (GF X)]
  {U : Type → Type} [InvIn GF U] {D : (r : Nat) → U (Carrier B GF r) → KProp Nat B GF}

/-- The code of the preemptive kernel: the scheduler, the switch as the `swtch` instruction (at
`aSwtch`), `yield`, the trap handler, `procA` and `procB`. -/
def preemptCode : List (Nat × Instr) :=
  schedCode aSwtch ++ swtchCode ++ yieldCode aSwtch ++ handlerCode ++ procACode ++ procBCode

/-- The program of the preemptive kernel, with the trap vector at the handler. -/
def preemptProg : Program where
  instr a := List.lookup a preemptCode
  tvec := aTvec

/-- The program contains the scheduler. -/
theorem preemptProg_sched : Contains preemptProg (schedCode aSwtch) := by unfold Contains; decide

/-- The switch of the program is the `swtch` instruction at `aSwtch`. -/
theorem preemptProg_swtch : IsSwtch preemptProg aSwtch := by decide

/-- The program has the trap handler. -/
theorem preemptProg_handler : HasHandler preemptProg (IsSwtch preemptProg) aSwtch where
  tvec_eq := rfl
  handler := by unfold Contains; decide
  yield := by unfold Contains; decide
  swtch := preemptProg_swtch

/-- The program contains `procA`. -/
theorem preemptProg_procA : Contains preemptProg procACode := by unfold Contains; decide

/-- The program contains `procB`. -/
theorem preemptProg_procB : Contains preemptProg procBCode := by unfold Contains; decide

/-! ## The initialisation

The contexts and payloads are those of `Examples/ProgramLogic/Kernel/Boot.lean` (`coopCs`,
`coopPay`, `kernelCtx_coop`): process `0` runs `procA`, process `1` runs `procB`, both parked at
their first-run entries. -/

/-- The initial contents of the cells: `tp` of each hart at its scheduler's save cell, the save
cells of the processes at the first-run entries of `procA` and `procB`, every other cell `0` (both
harts at the scheduler, interrupts off, both processes runnable, the ghost tokens present). -/
def preemptVal : MCell → Nat
  | .reg h .tp => sctxAddr h
  | .mem 30 => aEntryA
  | .mem 31 => aEntryB
  | _ => 0

/-- The initial state of the preemptive kernel: every cell is present, with `preemptVal`. -/
def preemptInit : MState := fun c => some (preemptVal c)

/-- The content of a cell of the initial state. -/
theorem preemptInit_eq {l : MCell} {v : Nat} (h : preemptInit l = some v) : v = preemptVal l :=
  (Option.some.inj h).symm

/-- The cells the initialisation uses, in its order: as in the cooperative kernel (the
schedulers' cells, the state cells and the processes' save cells with their tokens), then the trap
frames of the two processes and their private cells. -/
abbrev preemptCells : List MCell :=
  schedCells ++
    [.mem (stateAddr 0), .ghost (2 * ctxAddr 0), .mem (stateAddr 1), .ghost (2 * ctxAddr 1),
      .mem (ctxAddr 0), .ghost (2 * ctxAddr 0 + 1), .mem (ctxAddr 1), .ghost (2 * ctxAddr 1 + 1),
      .mem (tfRA 0), .mem (tfA0 0), .mem (tfT0 0), .mem (tfEpc 0),
      .mem (tfRA 1), .mem (tfA0 1), .mem (tfT0 1), .mem (tfEpc 1),
      .mem cntA, .mem cntB, .mem auxB]

/-- **The initialisation**: `boot_wp`, with both processes runnable, and in the processes' slots
their initial records at their first-run entries, from `procA_resume` and `procB_resume`, which
keep the trap frames and the private cells. -/
theorem preempt_wp [Stratified D] {Φ : Empty → KProp Nat B GF} :
    iprop([∗list] l ∈ preemptCells, ∃ v, ⌜preemptInit l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd coopDom (dec D) coopDom coopDom
        (pwp coopDom (dec D) ∅ ⊥ coopDom (.boot : MExpr preemptProg) Φ) := by
  refine bigSepL_append.1.trans ?_
  iintro ⟨Hsched, ⟨%s0, %g0, Hst0⟩, ⟨%t0, %k0, HAp0⟩, ⟨%s1, %g1, Hst1⟩, ⟨%t1, %k1, HAp1⟩,
    ⟨%c0, %d0, Hctx0⟩, ⟨%u0, %j0, HBp0⟩, ⟨%c1, %d1, Hctx1⟩, ⟨%u1, %j1, HBp1⟩,
    ⟨%x0, -, Hf00⟩, ⟨%x1, -, Hf01⟩, ⟨%x2, -, Hf02⟩, ⟨%x3, -, Hf03⟩,
    ⟨%y0, -, Hf10⟩, ⟨%y1, -, Hf11⟩, ⟨%y2, -, Hf12⟩, ⟨%y3, -, Hf13⟩,
    ⟨%n0, -, Hc0⟩, ⟨%n1, -, Hc1⟩, ⟨%n2, -, Hx1⟩, -⟩
  obtain rfl : s0 = 0 := preemptInit_eq g0
  obtain rfl : t0 = 0 := preemptInit_eq k0
  obtain rfl : s1 = 0 := preemptInit_eq g1
  obtain rfl : t1 = 0 := preemptInit_eq k1
  obtain rfl : c0 = aEntryA := preemptInit_eq d0
  obtain rfl : u0 = 0 := preemptInit_eq j0
  obtain rfl : c1 = aEntryB := preemptInit_eq d1
  obtain rfl : u1 = 0 := preemptInit_eq j1
  iapply boot_wp (σ := preemptInit) preemptProg_sched preemptProg_swtch kernelCtx_coop
    swtch_linked (by decide)
  iframe Hsched
  isplitl [Hst0 HAp0]
  · iapply stBody_runnable; iframe Hst0 HAp0
  isplitl [Hst1 HAp1]
  · iapply stBody_runnable; iframe Hst1 HAp1
  iintro - -
  isplitl [Hctx0 HBp0 Hf00 Hf01 Hf02 Hf03 Hc0]
  · ileft
    iframe HBp0
    iexists aEntryA
    iframe Hctx0
    iapply procA_resume preemptProg_handler preemptProg_procA kernelCtx_coop Nat.zero_lt_two
    unfold trapFrame
    iframe Hf00 Hf01 Hf02 Hf03 Hc0
  · ileft
    iframe HBp1
    iexists aEntryB
    iframe Hctx1
    iapply procB_resume preemptProg_handler preemptProg_procB kernelCtx_coop Nat.one_lt_two
    unfold trapFrame
    iframe Hf10 Hf11 Hf12 Hf13 Hc1 Hx1

/-! ## The closed world -/

/-- **The preemptive kernel is safe.** In the closed world (the base `KBase`, `noLabelDec`), from
`preemptInit`, however the two harts interleave and whenever the timer traps are taken, no thread
of any reachable configuration is stuck. -/
theorem preempt_safe (es' : List (MExpr preemptProg)) (σ' : MState)
    (hsteps : ([.boot], preemptInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') :=
  safe_of_wp (ls := preemptCells) (by decide) (fun _ _ => Option.some_ne_none _)
    (preempt_wp (D := noLabelDec (B := KBase) (GF := Over NoLabels RegF))) es' σ' hsteps

end NoStepIndex.Kernel

end

end
