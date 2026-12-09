import NoStepIndex.Examples.Kernel.Coop

/-! # A preemptive kernel on two harts

HEADER

-/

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
handler's code and `yield`'s. -/
structure HasHandler (P : Program) : Prop where
  /-- The trap vector is the handler's address. -/
  tvec_eq : P.tvec = aTvec
  /-- The handler's code. -/
  handler : Contains P handlerCode
  /-- `yield`, which the handler calls. -/
  yield : Contains P yieldCode

variable {U : Type → Type} {D : (r : Nat) → U (Carrier KBase U r) → KProp Nat U}
  {P : Program} {cs : List Nat} {Pay : Nat → Nat → KProp Nat U}

/-! ## The resources of a preempted process -/

/-- The trap frame of process `p`, at any values. -/
abbrev trapFrame (p : Nat) : KProp Nat U :=
  iprop((∃ v, Cell.mem (tfRA p) ↦ₘ v) ∗ (∃ v, Cell.mem (tfA0 p) ↦ₘ v) ∗
    (∃ v, Cell.mem (tfT0 p) ↦ₘ v) ∗ ∃ v, Cell.mem (tfEpc p) ↦ₘ v)

/-- The kernel-side resources of process `p` running on hart `h` (one of the two): the kernel's
register `k0`, the thread pointer, the cell `curAddr h` naming `p`, the trap frame of `p`, the save
cell of `p`'s context, `tokB` of it (`p` is running), and `tokA` of the scheduler's context of `h`
(the right to switch back to it). The process's code touches none of them. -/
abbrev kernelSide (p h : Nat) : KProp Nat U :=
  iprop(⌜h < 2⌝ ∗ (∃ v, Cell.reg h .k0 ↦ₘ v) ∗ Cell.reg h .tp ↦ₘ sctxAddr h ∗
    Cell.mem (curAddr h) ↦ₘ p ∗ trapFrame p ∗ (∃ v, Cell.mem (ctxAddr p) ↦ₘ v) ∗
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
def get (ρ : UserRegs) : Reg → Nat
  | .ra => ρ.ra
  | .a0 => ρ.a0
  | .t0 => ρ.t0
  | _ => 0

/-- Set a register (no change for a register a process does not use). -/
def set (ρ : UserRegs) : Reg → Nat → UserRegs
  | .ra, v => ⟨v, ρ.a0, ρ.t0⟩
  | .a0, v => ⟨ρ.ra, v, ρ.t0⟩
  | .t0, v => ⟨ρ.ra, ρ.a0, v⟩
  | _, _ => ρ

/-- The registers after an instruction that writes `wr` (at most one register). -/
def upd (ρ : UserRegs) : Option (Reg × Nat) → UserRegs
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
abbrev userRun (p h a : Nat) (ρ : UserRegs) : KProp Nat U :=
  iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ ρ.ra ∗
    Cell.reg h .a0 ↦ₘ ρ.a0 ∗ Cell.reg h .t0 ↦ₘ ρ.t0 ∗ kernelSide p h)

/-! ## The handler's contract -/

variable {V W : KCfg Nat U P → KProp Nat U}

/-- **The handler's contract**, for any pair `(V, W)` of the client rules (`hstep`, `hsw`, and
`hWV` to chain the steps). Hart `h` at `aTvec` with interrupts off and `epc` at `a`, as a timer
trap leaves it, with the registers `ρ` of the interrupted process `p` and its kernel side: the
handler saves the registers and `a` in the trap frame of `p`, yields (`yield_spec`), and, resumed
on any hart `h'`, restores them and returns to `a` with interrupts on. The continuation gets the
same registers and the kernel side on `h'`. The interrupted code's own resources do not appear:
they stay in the continuation. -/
theorem handler_spec (hH : HasHandler P) (hK : KernelCtx cs Pay)
    (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a)
    (hsw : ∀ a, swtchSpec 1 P cs Pay V a ⊢ W a) (hWV : ∀ a, W a ⊢ V a)
    {p h a : Nat} {ρ : UserRegs} (hp : p < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aTvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h .ra ↦ₘ ρ.ra ∗
      Cell.reg h .a0 ↦ₘ ρ.a0 ∗ Cell.reg h .t0 ↦ₘ ρ.t0 ∗ kernelSide p h ∗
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
  iapply yield_spec hH.yield hK hstep hsw hWV hp (r := 33 + 1)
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

end NoStepIndex.Kernel.Preempt

end
