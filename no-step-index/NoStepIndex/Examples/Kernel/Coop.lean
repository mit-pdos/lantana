import NoStepIndex.Examples.Kernel.Sched
import NoStepIndex.Tower.Adequacy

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
process `1` runs `procB`. The contexts are `coopCs` (the schedulers' of the two harts and the
processes'), with the payloads `coopPay`. `boot_spec`: both harts run the scheduler.
`coopProg` is the one with the `swtch` instruction at `aSwtch` (`coopCode`); the one with the
switch as a routine is in `Examples/Kernel/CoopRoutine.lean`.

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
from `([.boot], coopInit)` is stuck (`pwp_adequacy`, unchanged). The step from the initialisation
to safety, for any initial state and cells, is `safe_of_wp`. -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The processes -/

/-- The counter of process `p`, its first private cell. -/
abbrev cntAddr (p : Nat) : Nat := p + 40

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

/-- The interrupt flag of a running process: taken out of its resources and put back. -/
theorem procRun_ie {p h : Nat} :
    procRun (U := U) p h ⊢ iprop(Cell.ie h ↦ₘ 0 ∗ (Cell.ie h ↦ₘ 0 -∗ procRun p h)) := by
  iintro ⟨⟨%hh, Hie, Hrest⟩, Hctx, HB⟩
  iframe Hie
  iintro Hie
  isplitl [Hie Hrest]
  · isplitr
    · ipureintro; exact hh
    isplitl [Hie]
    · iexact Hie
    · iexact Hrest
  isplitl [Hctx]
  · iexact Hctx
  · iexact HB

/-- The resources of a running process, from its cells. -/
theorem procRun_intro {p h va vk : Nat} (hh : h < 2) :
    iprop(Cell.ie h ↦ₘ 0 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .a0 ↦ₘ va ∗
      Cell.reg h .k0 ↦ₘ vk ∗ Cell.reg h .tp ↦ₘ sctxAddr h ∗ Cell.mem (curAddr h) ↦ₘ p ∗
      (∃ v, Cell.reg h .t0 ↦ₘ v) ∗ tokA (sctxAddr h) ∗ (∃ v, Cell.mem (ctxAddr p) ↦ₘ v) ∗
      tokB (ctxAddr p)) ⊢ procRun (U := U) p h := by
  iintro ⟨Hie, Hepc, Ha0, Hk0, Htp, Hcur, Ht0, HAs, Hctx, HB⟩
  isplitl [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs]
  · isplitr
    · ipureintro; exact hh
    isplitl [Hie]
    · iexact Hie
    isplitl [Hepc]
    · iexact Hepc
    isplitl [Ha0]
    · iexists va; iexact Ha0
    isplitl [Ht0]
    · iexact Ht0
    isplitl [Hk0]
    · iexists vk; iexact Hk0
    isplitl [Htp]
    · iexact Htp
    isplitl [Hcur]
    · iexact Hcur
    · iexact HAs
  isplitl [Hctx]
  · iexact Hctx
  · iexact HB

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

/-! ## The boot -/

/-- **The boot.** With the scheduler's resources of both harts and the two state invariants,
`boot` is safe against the store's interface: both harts run the scheduler (`sched_spec`). -/
theorem boot_spec (hP : Contains P (schedCode sw)) (hSw : Sw sw) (hK : KernelCtx cs Pay)
    {Nst : Name → Prop} {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc 0 ↦ₘ aSched ∗ schedRes 0 ∗ Cell.pc 1 ↦ₘ aSched ∗ schedRes 1 ∗
      stInv Nst 0 ∗ stInv Nst 1) ⊢ kwp 1 D P Sw cs Pay (cut 1) .boot Φ := by
  iintro ⟨Hpc0, Hres0, Hpc1, Hres1, #H0, #H1⟩
  iapply step_boot kwp_hstep
  isplitl [Hpc0 Hres0]
  · iapply sched_spec hP hSw hK (Nst := Nst) Nat.zero_lt_two
    iframe Hpc0 Hres0 H0 H1
  · iapply sched_spec hP hSw hK (Nst := Nst) Nat.one_lt_two
    iframe Hpc1 Hres1 H0 H1

/-! ## The program and its contexts -/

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

/-- The contexts of the cooperative kernel: the schedulers' of the two harts and the two
processes'. -/
abbrev coopCs : List Nat := [sctxAddr 0, sctxAddr 1, ctxAddr 0, ctxAddr 1]

/-- The payloads of the cooperative kernel: `procPay` at the processes' contexts and `schedPay`
at the schedulers'. -/
def coopPay (c h : Nat) : KProp Nat U :=
  if c = ctxAddr 0 then procPay 0 h else if c = ctxAddr 1 then procPay 1 h
  else if c = sctxAddr 0 then schedPay 0 h else schedPay 1 h

/-- The payloads of the cooperative kernel fit at `1`. -/
instance payFits_coopPay : PayFits 1 (coopPay (U := U)) where
  fits c h := by
    unfold coopPay
    repeat' first | exact fits_procPay _ _ _ | exact fits_schedPay _ _ _ | split

/-- The contexts and payloads of the cooperative kernel are those of the scheduler. -/
theorem kernelCtx_coop : KernelCtx (U := U) coopCs coopPay where
  pay_proc p h hp := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rfl
    · rfl
  pay_sched h' h hh := by
    obtain rfl | rfl : h' = 0 ∨ h' = 1 := by omega
    · rfl
    · rfl
  mem_proc p hp := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · decide
    · decide
  mem_sched h hh := by
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · decide
    · decide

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

/-- The namespace of the state invariants (of rank `0`). -/
abbrev stateN : Name → Prop := fun _ => True

/-- The namespace of the store (of rank `1`). -/
abbrev storeN : Name → Prop := fun _ => True

/-- The domain of the cooperative kernel: the names below `1` and those of the store. -/
abbrev coopDom : NSet (IName Nat) := NSet.union (cut 1) (nspace 1 storeN)

/-- The resources of the scheduler of hart `h`, from its cells. -/
theorem schedRes_intro {h ve va vt vk vr vc vs : Nat} :
    iprop(Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ ve ∗ Cell.reg h .a0 ↦ₘ va ∗ Cell.reg h .t0 ↦ₘ vt ∗
      Cell.reg h .k0 ↦ₘ vk ∗ Cell.reg h .ra ↦ₘ vr ∗ Cell.reg h .tp ↦ₘ sctxAddr h ∗
      Cell.mem (curAddr h) ↦ₘ vc ∗ Cell.mem (sctxAddr h) ↦ₘ vs ∗ tokB (sctxAddr h)) ⊢
      schedRes (U := U) h := by
  iintro ⟨Hie, Hepc, Ha0, Ht0, Hk0, Hra, Htp, Hcur, Hsv, HB⟩
  isplitl [Hie]
  · iexact Hie
  isplitl [Hepc]
  · iexists _; iexact Hepc
  isplitl [Ha0]
  · iexists _; iexact Ha0
  isplitl [Ht0]
  · iexists _; iexact Ht0
  isplitl [Hk0]
  · iexists _; iexact Hk0
  isplitl [Hra]
  · iexists _; iexact Hra
  isplitl [Htp]
  · iexact Htp
  isplitl [Hcur]
  · iexists _; iexact Hcur
  isplitl [Hsv]
  · iexists _; iexact Hsv
  · iexact HB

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

/-- No application labels: the cooperative kernel has native invariants only. -/
abbrev CoopLabels : Type → Type := fun _ => PEmpty

/-- The decoder of the closed kernel: there is no application label to interpret. -/
def coopDec : (r : Nat) → CoopLabels (Carrier KBase CoopLabels r) → KProp Nat CoopLabels :=
  fun _ u => nomatch u

/-- The decoder of the closed kernel is stratified: there is nothing to check. -/
instance stratified_coopDec : Stratified coopDec := ⟨fun _ u => nomatch u⟩

/-- **Adequacy in the closed world**, for a kernel booted from the state `σ`: if the points-to
assertions of the distinct cells `ls`, all present in `σ`, give `boot` a weakest precondition
against the empty interface at the empty hypothesis over `coopDom`, then however the two harts
interleave, no thread of any configuration reachable from `([.boot], σ)` is stuck
(`exists_heap_init`, `pwp_adequacy`). -/
theorem safe_of_wp {σ : MState} {ls : List Cell} (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none)
    (hwp : iprop([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd coopDom (dec coopDec) coopDom coopDom
        (pwp coopDom (dec coopDec) ∅ ⊥ coopDom (.boot : MExpr P) fun _ => iprop(⌜True⌝)))
    (es' : List (MExpr P)) (σ' : MState) (hsteps : ([.boot], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := Nat) (G := Unit) (U := CoopLabels) σ hnd hls
    unit_valid
  refine (pwp_adequacy (S := coopDom) (d := dec coopDec) (U := CoopLabels)
    (φ := fun _ => True) hb ?_ es' σ' hsteps).1
  refine hinit.trans ?_
  iintro ⟨HSI, Hls, -⟩
  imod hwp $$ Hls with Hwp
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iexact Hwp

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
