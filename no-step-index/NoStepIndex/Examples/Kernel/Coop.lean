import NoStepIndex.Examples.Kernel.Boot

/-! # A cooperative kernel on two harts

Two harts and two processes on the scheduler of `Examples/Kernel/Sched.lean`, with interrupts
off: a process runs until it calls `yield`, which switches to the scheduler of the hart it runs
on; a process may be resumed on either hart.

**The processes.** `procA` (`27`) increments its counter `[cntAddr p] = [40 + p]` and yields, for
ever; `procB` (`33`) adds `2` to a second private cell `[auxAddr p] = [50 + p]`, yields, increments
its counter, yields, for ever (two call sites of `yield`, after each of which the running process
is read again from `curAddr h`, as the hart may have changed). Each is verified as an arbitrary
process `p < 2` (`procA_spec`, `procB_spec`) by `pwp_pcoind` with its loop head, using
`yield_spec` at the pair `(X ∨ pwp X, pwp X)` and nothing about the scheduler, the other process
or the code of the switch: the private cells stay in the caller's continuation. `procA_resume`
and `procB_resume` turn them into the initial continuations of the processes' contexts. Like the
scheduler, they hold for every program that contains their code and `yield`, and for all switch
points `Sw` such that `yield` calls the switch at one of them.

**The kernel.** A program of the cooperative kernel (`CoopCode P sw`) holds the scheduler and
`yield`, both calling the switch at `sw`, `procA` and `procB`; process `0` runs `procA` and
process `1` runs `procB`. The contexts, payloads and boot are those of `Examples/Kernel/Boot.lean`
(`coopCs`, `coopPay`, `boot_spec`: both harts run the scheduler). `coopProg` is the one with the
`swtch` instruction at `aSwtch` (`coopCode`); the one with the switch as a routine is in
`Examples/Kernel/CoopRoutine.lean`.

**The initialisation** (`CoopCode.wp`). The initial state `coopInit` has every cell, all `0`
except `tp` of hart `h` (`sctxAddr h`) and the save cells of the processes (`procA`, `procB`).
From its cells, the two state invariants are allocated (rank `0`, both processes runnable, each
with `tokA` of its context), then the store (rank `1`, in the namespace `storeN`): the
schedulers' slots hold `tokA`, the processes' their initial records with `tokB`. `boot_spec` gives
`kwp` for `boot`, and `store_wp`, with an implementation of the switch, a weakest precondition
against the empty interface at the empty hypothesis over `coopDom = cut 1 ∪ nspace 1 storeN`.
This holds for every program of the cooperative kernel whose switch points `Sw` have an
implementation (`SwtchLinked`); `coop_wp` is the instance at `coopProg` with `swtch_linked`.

**Safety** (`CoopCode.safe`, and its instance `coop_safe`): in the closed world (no application
labels, `coopDec`), however the two harts interleave, no thread of any configuration reachable
from `([.boot], coopInit)` is stuck (`safe_of_wp` of `Boot.lean`, from `pwp_adequacy`). -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The processes -/

/-- The second private cell of process `p` (used by `procB`). -/
abbrev auxAddr (p : Nat) : Nat := p + 50

/-- The address of `procA`. -/
abbrev aProcA : Nat := 27

/-- The address of `procB`. -/
abbrev aProcB : Nat := 33

/-- `procA`: increment the counter of the running process, yield, for ever. -/
def procACode : List (Nat × Instr) :=
  [(27, .load .k0 .tp 1), (28, .load .a0 .k0 40), (29, .addi .a0 .a0 1),
    (30, .store .a0 .k0 40), (31, .jal aYield), (32, .j aProcA)]

/-- `procB`: add `2` to the second private cell, yield, increment the counter, yield, for ever (two
call sites of `yield`; the running process is read again after each, as the hart may differ). -/
def procBCode : List (Nat × Instr) :=
  [(33, .load .k0 .tp 1), (34, .load .a0 .k0 50), (35, .addi .a0 .a0 2),
    (36, .store .a0 .k0 50), (37, .jal aYield), (38, .load .k0 .tp 1), (39, .load .a0 .k0 40),
    (40, .addi .a0 .a0 1), (41, .store .a0 .k0 40), (42, .jal aYield), (43, .j aProcB)]

variable {U : Type → Type} {D : (r : Nat) → U (Carrier KBase U r) → KProp Nat U}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat U}

/-- The loop head of `procA` as process `p`: on some hart `h`, at `procA`, with any return
address, the resources of `p` running on `h`, and the counter of `p`. -/
abbrev procAHyp (p : Nat) : KCfg Nat U P → KProp Nat U := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h⌝ ∗ Cell.pc h ↦ₘ aProcA ∗
    (∃ r, Cell.reg h .ra ↦ₘ r) ∗ procRun p h ∗ ∃ v, Cell.mem (cntAddr p) ↦ₘ v)

/-- One round of `procA`: the loop head comes back after `yield`, possibly on another hart. -/
theorem procAHyp_pwp (hP : Contains P procACode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2) (a : KCfg Nat U P) :
    procAHyp p a ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (procAHyp p) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  have i27 : P.instr 27 = some (.load .k0 .tp 1) := hP.get (by simp [procACode])
  have i28 : P.instr 28 = some (.load .a0 .k0 40) := hP.get (by simp [procACode])
  have i29 : P.instr 29 = some (.addi .a0 .a0 1) := hP.get (by simp [procACode])
  have i30 : P.instr 30 = some (.store .a0 .k0 40) := hP.get (by simp [procACode])
  have i31 : P.instr 31 = some (.jal aYield) := hP.get (by simp [procACode])
  have i32 : P.instr 32 = some (.j aProcA) := hP.get (by simp [procACode])
  iintro ⟨%h, %ha, Hpc, ⟨%r, Hra⟩,
    ⟨⟨%hh, Hie, Hepc, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩, ⟨%v, Hc⟩⟩
  obtain ⟨rfl, rfl⟩ := ha
  iapply step_load pwp_hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p) i27
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iright
  iapply step_load pwp_hstep (v := va) (x := p) (off := 40) (m := v) i28
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_addi_self pwp_hstep (x := v) i29
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iright
  iapply step_store pwp_hstep (v := v + 1) (x := p) (m := v) i30
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_jal pwp_hstep (r := r) i31
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iright
  iapply yield_spec hy hSw hK pwp_hstep pwp_hsw (fun _ => or_intro_r) hp (r := 31 + 1)
  iframe Hpc Hra
  isplitl [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply procRun_intro (va := v + 1) (vk := p) hh
    iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  iintro %h' Hpc Hra Hrun
  icases procRun_ie $$ Hrun with ⟨Hie, Hrun⟩
  iright
  iapply step_j pwp_hstep i32
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  ileft
  iexists h'
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc
  isplitl [Hra]
  · iexists _; iexact Hra
  isplitl [Hie Hrun]
  · iapply Hrun $$ Hie
  · iexists _; iexact Hc

/-- **`procA`** as process `p`: from `procA` on hart `h`, with any return address, the resources
of `p` running on `h` and its counter, the thread is safe against the store's interface. Only
`yield_spec` is used: nothing about the scheduler or the other process. -/
theorem procA_spec (hP : Contains P procACode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {p h r : Nat} (hp : p < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aProcA ∗ Cell.reg h .ra ↦ₘ r ∗ procRun p h ∗
      (∃ v, Cell.mem (cntAddr p) ↦ₘ v)) ⊢ kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hra, Hrun, Hc⟩
  iapply pwp_pcoind (procAHyp_pwp (D := D) hP hy hSw hK hp)
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hrun Hc
  iexists r
  iexact Hra

/-- The loop head of `procB` as process `p`: on some hart `h`, at `procB`, with any return
address, the resources of `p` running on `h`, and the two private cells of `p`. -/
abbrev procBHyp (p : Nat) : KCfg Nat U P → KProp Nat U := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h⌝ ∗ Cell.pc h ↦ₘ aProcB ∗
    (∃ r, Cell.reg h .ra ↦ₘ r) ∗ procRun p h ∗ (∃ v, Cell.mem (cntAddr p) ↦ₘ v) ∗
    ∃ v, Cell.mem (auxAddr p) ↦ₘ v)

/-- One round of `procB`: two calls of `yield`, each resumed possibly on another hart; the loop
head comes back after the second. -/
theorem procBHyp_pwp (hP : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2) (a : KCfg Nat U P) :
    procBHyp p a ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (procBHyp p) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  have i33 : P.instr 33 = some (.load .k0 .tp 1) := hP.get (by simp [procBCode])
  have i34 : P.instr 34 = some (.load .a0 .k0 50) := hP.get (by simp [procBCode])
  have i35 : P.instr 35 = some (.addi .a0 .a0 2) := hP.get (by simp [procBCode])
  have i36 : P.instr 36 = some (.store .a0 .k0 50) := hP.get (by simp [procBCode])
  have i37 : P.instr 37 = some (.jal aYield) := hP.get (by simp [procBCode])
  have i38 : P.instr 38 = some (.load .k0 .tp 1) := hP.get (by simp [procBCode])
  have i39 : P.instr 39 = some (.load .a0 .k0 40) := hP.get (by simp [procBCode])
  have i40 : P.instr 40 = some (.addi .a0 .a0 1) := hP.get (by simp [procBCode])
  have i41 : P.instr 41 = some (.store .a0 .k0 40) := hP.get (by simp [procBCode])
  have i42 : P.instr 42 = some (.jal aYield) := hP.get (by simp [procBCode])
  have i43 : P.instr 43 = some (.j aProcB) := hP.get (by simp [procBCode])
  iintro ⟨%h, %ha, Hpc, ⟨%r, Hra⟩,
    ⟨⟨%hh, Hie, Hepc, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩, Hc, ⟨%w, Hx⟩⟩
  obtain ⟨rfl, rfl⟩ := ha
  -- the first half: the second private cell
  iapply step_load pwp_hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p) i33
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iright
  iapply step_load pwp_hstep (v := va) (x := p) (off := 50) (m := w) i34
  iframe Hpc Hie Ha0 Hk0 Hx
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hx⟩
  iright
  iapply step_addi_self pwp_hstep (x := w) i35
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iright
  iapply step_store pwp_hstep (v := w + 2) (x := p) (m := w) i36
  iframe Hpc Hie Ha0 Hk0 Hx
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hx⟩
  iright
  iapply step_jal pwp_hstep (r := r) i37
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iright
  iapply yield_spec hy hSw hK pwp_hstep pwp_hsw (fun _ => or_intro_r) hp (r := 37 + 1)
  iframe Hpc Hra
  isplitl [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply procRun_intro (va := w + 2) (vk := p) hh
    iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  -- the second half, on hart `h'`: the counter
  iintro %h' Hpc Hra
    ⟨⟨%hh', Hie, Hepc, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩
  icases Hc with ⟨%v, Hc⟩
  iright
  iapply step_load pwp_hstep (v := vk) (x := sctxAddr h') (off := 1) (m := p) i38
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iright
  iapply step_load pwp_hstep (v := va) (x := p) (off := 40) (m := v) i39
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_addi_self pwp_hstep (x := v) i40
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iright
  iapply step_store pwp_hstep (v := v + 1) (x := p) (m := v) i41
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_jal pwp_hstep (r := 37 + 1) i42
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iright
  iapply yield_spec hy hSw hK pwp_hstep pwp_hsw (fun _ => or_intro_r) hp (r := 42 + 1)
  iframe Hpc Hra
  isplitl [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply procRun_intro (va := v + 1) (vk := p) hh'
    iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  -- back to the loop head, on hart `h''`
  iintro %h'' Hpc Hra Hrun
  icases procRun_ie $$ Hrun with ⟨Hie, Hrun⟩
  iright
  iapply step_j pwp_hstep i43
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  ileft
  iexists h''
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc
  isplitl [Hra]
  · iexists _; iexact Hra
  isplitl [Hie Hrun]
  · iapply Hrun $$ Hie
  isplitl [Hc]
  · iexists _; iexact Hc
  · iexists _; iexact Hx

/-- **`procB`** as process `p`: from `procB` on hart `h`, with any return address, the resources
of `p` running on `h` and its two private cells, the thread is safe against the store's
interface. Only `yield_spec` is used, at two call sites. -/
theorem procB_spec (hP : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {p h r : Nat} (hp : p < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aProcB ∗ Cell.reg h .ra ↦ₘ r ∗ procRun p h ∗
      (∃ v, Cell.mem (cntAddr p) ↦ₘ v) ∗ (∃ v, Cell.mem (auxAddr p) ↦ₘ v)) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hra, Hrun, Hc, Hx⟩
  iapply pwp_pcoind (procBHyp_pwp (D := D) hP hy hSw hK hp)
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hrun Hc Hx
  iexists r
  iexact Hra

/-- The initial continuation of process `p` running `procA`: resumed at `procA` on any hart with
its payload, from its counter. -/
theorem procA_resume (hP : Contains P procACode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2) :
    iprop(∃ v, Cell.mem (cntAddr p) ↦ₘ v) ⊢
      resume 1 P Pay (fun a => kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2) (ctxAddr p) aProcA := by
  iintro Hc %h Hpc Hra Hctx HB Hpay
  rw [hK.pay_proc p h hp]
  iapply procA_spec hP hy hSw hK hp (r := aProcA)
  iframe Hpc Hra Hc
  isplitl [Hpay]
  · iexact Hpay
  isplitl [Hctx]
  · iexists _; iexact Hctx
  · iexact HB

/-- The initial continuation of process `p` running `procB`: resumed at `procB` on any hart with
its payload, from its two private cells. -/
theorem procB_resume (hP : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2) :
    iprop((∃ v, Cell.mem (cntAddr p) ↦ₘ v) ∗ (∃ v, Cell.mem (auxAddr p) ↦ₘ v)) ⊢
      resume 1 P Pay (fun a => kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2) (ctxAddr p) aProcB := by
  iintro ⟨Hc, Hx⟩ %h Hpc Hra Hctx HB Hpay
  rw [hK.pay_proc p h hp]
  iapply procB_spec hP hy hSw hK hp (r := aProcB)
  iframe Hpc Hra Hc Hx
  isplitl [Hpay]
  · iexact Hpay
  isplitl [Hctx]
  · iexists _; iexact Hctx
  · iexact HB

/-! ## The program -/

/-- A program of the cooperative kernel with the switch at `sw`: it contains the scheduler and
`yield`, both calling the switch at `sw`, `procA` and `procB`. What is at `sw` is not said. -/
structure CoopCode (P : Program) (sw : Nat) : Prop where
  /-- The scheduler. -/
  sched : Contains P (schedCode sw)
  /-- `yield`. -/
  yield : Contains P (yieldCode sw)
  /-- `procA`. -/
  procA : Contains P procACode
  /-- `procB`. -/
  procB : Contains P procBCode

/-- The code of the cooperative kernel: the scheduler, the switch as the `swtch` instruction (at
`aSwtch`), `yield`, `procA` and `procB`. -/
def coopCode : List (Nat × Instr) :=
  schedCode aSwtch ++ swtchCode ++ yieldCode aSwtch ++ procACode ++ procBCode

/-- The program of the cooperative kernel. Interrupts stay off, so the trap handler is never
used. -/
def coopProg : Program where
  instr a := List.lookup a coopCode
  tvec := 0

/-- The program is one of the cooperative kernel, with the switch at `aSwtch`. -/
theorem coopProg_code : CoopCode coopProg aSwtch where
  sched := by unfold Contains; decide
  yield := by unfold Contains; decide
  procA := by unfold Contains; decide
  procB := by unfold Contains; decide

/-- The switch of the program is the `swtch` instruction at `aSwtch`. -/
theorem coopProg_swtch : IsSwtch coopProg aSwtch := by decide

/-! ## The initialisation -/

/-- The initial contents of the cells: `tp` of each hart at its scheduler's save cell, the save
cells of the processes at `procA` and `procB`, every other cell `0` (both harts at the
scheduler, interrupts off, both processes runnable, the ghost tokens present). -/
def coopVal : Cell → Nat
  | .reg h .tp => sctxAddr h
  | .mem 30 => aProcA
  | .mem 31 => aProcB
  | _ => 0

/-- The initial state of the cooperative kernel: every cell is present, with `coopVal`. -/
def coopInit : MState := fun c => some (coopVal c)

/-- The content of a cell of the initial state. -/
theorem coopInit_eq {l : Cell} {v : Nat} (h : coopInit l = some v) : v = coopVal l :=
  (Option.some.inj h).symm

/-- The cells the initialisation uses, in its order: for each hart, its scheduler's resources and
the two tokens of its scheduler's context; for each process, its state cell and `tokA` of its
context (the state invariant), its save cell and `tokB` (its slot in the store); the private cells
of the processes. -/
abbrev coopCells : List Cell :=
  [.pc 0, .ie 0, .epc 0, .reg 0 .a0, .reg 0 .t0, .reg 0 .k0, .reg 0 .ra, .reg 0 .tp,
    .mem (curAddr 0), .mem (sctxAddr 0), .ghost (2 * sctxAddr 0 + 1), .ghost (2 * sctxAddr 0),
    .pc 1, .ie 1, .epc 1, .reg 1 .a0, .reg 1 .t0, .reg 1 .k0, .reg 1 .ra, .reg 1 .tp,
    .mem (curAddr 1), .mem (sctxAddr 1), .ghost (2 * sctxAddr 1 + 1), .ghost (2 * sctxAddr 1),
    .mem (stateAddr 0), .ghost (2 * ctxAddr 0), .mem (stateAddr 1), .ghost (2 * ctxAddr 1),
    .mem (ctxAddr 0), .ghost (2 * ctxAddr 0 + 1), .mem (ctxAddr 1), .ghost (2 * ctxAddr 1 + 1),
    .mem (cntAddr 0), .mem (cntAddr 1), .mem (auxAddr 1)]

/-- **The initialisation**, for every program of the cooperative kernel (`CoopCode P sw`) whose
switch at `sw` is a switch point of `Sw` with an implementation (`hlink`). From the initial cells,
allocate the two state invariants (rank `0`, with both processes runnable) and the store (rank
`1`: the processes' slots hold their initial records, from `procA_resume` and `procB_resume`; the
schedulers' slots hold `tokA`); `boot` is then safe against the interface (`boot_spec`), hence a
weakest precondition against the empty interface at the empty hypothesis over `coopDom`
(`store_wp`). Nothing here depends on the code at the switch points. -/
theorem CoopCode.wp [Stratified D] (hP : CoopCode P sw) (hSw : Sw sw)
    (hlink : SwtchLinked 1 D P Sw coopCs coopPay storeN) {Φ : Empty → KProp Nat U} :
    iprop([∗list] l ∈ coopCells, ∃ v, ⌜coopInit l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd coopDom (dec D) coopDom coopDom
        (pwp coopDom (dec D) ∅ ⊥ coopDom (.boot : MExpr P) Φ) := by
  iintro ⟨⟨%v1, %e1, Hpc0⟩, ⟨%v2, %e2, Hie0⟩, ⟨%ve, -, Hepc0⟩, ⟨%v3, -, Ha00⟩, ⟨%v4, -, Ht00⟩,
    ⟨%v5, -, Hk00⟩, ⟨%v6, -, Hra0⟩, ⟨%v7, %e7, Htp0⟩, ⟨%v8, -, Hcur0⟩, ⟨%v9, -, Hsv0⟩,
    ⟨%v10, %e10, HB0⟩, ⟨%v11, %e11, HA0⟩,
    ⟨%w1, %f1, Hpc1⟩, ⟨%w2, %f2, Hie1⟩, ⟨%we, -, Hepc1⟩, ⟨%w3, -, Ha01⟩, ⟨%w4, -, Ht01⟩,
    ⟨%w5, -, Hk01⟩, ⟨%w6, -, Hra1⟩, ⟨%w7, %f7, Htp1⟩, ⟨%w8, -, Hcur1⟩, ⟨%w9, -, Hsv1⟩,
    ⟨%w10, %f10, HB1⟩, ⟨%w11, %f11, HA1⟩,
    ⟨%s0, %g0, Hst0⟩, ⟨%t0, %k0, HAp0⟩, ⟨%s1, %g1, Hst1⟩, ⟨%t1, %k1, HAp1⟩,
    ⟨%c0, %d0, Hctx0⟩, ⟨%u0, %j0, HBp0⟩, ⟨%c1, %d1, Hctx1⟩, ⟨%u1, %j1, HBp1⟩,
    ⟨%n0, -, Hc0⟩, ⟨%n1, -, Hc1⟩, ⟨%x1, -, Hx1⟩, -⟩
  obtain rfl : v1 = aSched := coopInit_eq e1
  obtain rfl : v2 = 0 := coopInit_eq e2
  obtain rfl : v7 = sctxAddr 0 := coopInit_eq e7
  obtain rfl : v10 = 0 := coopInit_eq e10
  obtain rfl : v11 = 0 := coopInit_eq e11
  obtain rfl : w1 = aSched := coopInit_eq f1
  obtain rfl : w2 = 0 := coopInit_eq f2
  obtain rfl : w7 = sctxAddr 1 := coopInit_eq f7
  obtain rfl : w10 = 0 := coopInit_eq f10
  obtain rfl : w11 = 0 := coopInit_eq f11
  obtain rfl : s0 = 0 := coopInit_eq g0
  obtain rfl : t0 = 0 := coopInit_eq k0
  obtain rfl : s1 = 0 := coopInit_eq g1
  obtain rfl : t1 = 0 := coopInit_eq k1
  obtain rfl : c0 = aProcA := coopInit_eq d0
  obtain rfl : u0 = 0 := coopInit_eq j0
  obtain rfl : c1 = aProcB := coopInit_eq d1
  obtain rfl : u1 = 0 := coopInit_eq j1
  have hst : NSet.Subset (nspace (0 : Nat) stateN) coopDom := fun k hk =>
    Or.inl (nspace_subset_cut Nat.zero_lt_one k hk)
  have hstore : NSet.Subset (nspace (1 : Nat) storeN) coopDom := fun _ hk => Or.inr hk
  -- the state invariants: both processes runnable
  imod stInv_alloc (D := D) (E := coopDom) (fun l => exists_not_mem l) hst 0 $$ [Hst0 HAp0]
    with #HI0
  · iexists 0
    iframe Hst0
    ileft
    iframe HAp0
    ipureintro; rfl
  imod stInv_alloc (D := D) (E := coopDom) (fun l => exists_not_mem l) hst 1 $$ [Hst1 HAp1]
    with #HI1
  · iexists 0
    iframe Hst1
    ileft
    iframe HAp1
    ipureintro; rfl
  -- the store: the schedulers' slots hold `tokA`, the processes' their initial records
  imod store_alloc (D := D) (P := P) (Sw := Sw) (cs := coopCs) (Pay := coopPay) (E := coopDom)
    (fun l => exists_not_mem l) hstore $$ [HA0 HA1 Hctx0 HBp0 Hctx1 HBp1 Hc0 Hc1 Hx1] with #HS
  · isplitl [HA0]
    · iright; iexact HA0
    isplitl [HA1]
    · iright; iexact HA1
    isplitl [Hctx0 HBp0 Hc0]
    · ileft
      iframe HBp0
      iexists aProcA
      iframe Hctx0
      iapply procA_resume hP.procA hP.yield hSw kernelCtx_coop Nat.zero_lt_two
      iexists _; iexact Hc0
    isplitl [Hctx1 HBp1 Hc1 Hx1]
    · ileft
      iframe HBp1
      iexists aProcB
      iframe Hctx1
      iapply procB_resume hP.procB hP.yield hSw kernelCtx_coop Nat.one_lt_two
      isplitl [Hc1]
      · iexists _; iexact Hc1
      · iexists _; iexact Hx1
    iempintro
  imodintro
  iapply store_wp hlink
  isplitr
  · iexact HS
  iapply boot_spec hP.sched hSw kernelCtx_coop (Nst := stateN)
  iframe Hpc0 Hpc1 HI0 HI1
  isplitl [Hie0 Hepc0 Ha00 Ht00 Hk00 Hra0 Htp0 Hcur0 Hsv0 HB0]
  · iapply schedRes_intro
    iframe Hie0 Hepc0 Ha00 Ht00 Hk00 Hra0 Htp0 Hcur0 Hsv0 HB0
  · iapply schedRes_intro
    iframe Hie1 Hepc1 Ha01 Ht01 Hk01 Hra1 Htp1 Hcur1 Hsv1 HB1

/-- **The initialisation** of the cooperative kernel, with the switch as the `swtch` instruction
(`swtch_linked`). -/
theorem coop_wp [Stratified D] {Φ : Empty → KProp Nat U} :
    iprop([∗list] l ∈ coopCells, ∃ v, ⌜coopInit l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd coopDom (dec D) coopDom coopDom
        (pwp coopDom (dec D) ∅ ⊥ coopDom (.boot : MExpr coopProg) Φ) :=
  coopProg_code.wp coopProg_swtch swtch_linked

/-! ## The closed world -/

/-- **Safety** of every program of the cooperative kernel (`CoopCode P sw`) whose switch at `sw`
is a switch point of `Sw` with an implementation (`hlink`): from `coopInit`, however the two harts
interleave, no thread of any reachable configuration is stuck (`CoopCode.wp`, `safe_of_wp`). -/
theorem CoopCode.safe (hP : CoopCode P sw) (hSw : Sw sw)
    (hlink : SwtchLinked 1 coopDec P Sw coopCs coopPay storeN)
    (es' : List (MExpr P)) (σ' : MState) (hsteps : ([.boot], coopInit) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  safe_of_wp (by decide) (fun _ _ => Option.some_ne_none _) (hP.wp hSw hlink) es' σ' hsteps

/-- **The cooperative kernel is safe.** From `coopInit`, however the two harts interleave, no
thread of any reachable configuration is stuck. -/
theorem coop_safe (es' : List (MExpr coopProg)) (σ' : MState)
    (hsteps : ([.boot], coopInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') :=
  coopProg_code.safe coopProg_swtch swtch_linked es' σ' hsteps

end NoStepIndex.Kernel

end
