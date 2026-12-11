import NoStepIndex.Examples.Kernel.Sched
import NoStepIndex.Tower.Adequacy

/-! # The assembly of the kernels: contexts, boot, closed world

What the kernels on the context store of `Examples/Kernel/Store.lean` and the scheduler of
`Examples/Kernel/Sched.lean` (`Coop.lean`, `Preempt.lean`, `Fork.lean`, and with the scheduler of
`LockSched.lean`, `LockKernel.lean`) share besides the scheduler.

**The contexts** (`coopCs`): the schedulers' of the two harts and the two processes'. With the
payloads `procPay` and `schedPay` of `Sched.lean` at them (`coopPay`), they are the scheduler's
(`kernelCtx_coop`), and the payloads fit at the rank `1` of the store (`payFits_coopPay`). The
counter `[cntAddr p] = [40 + p]` is a private cell of process `p` in the kernels whose processes
have one.

**The boot** (`boot_spec`): with the scheduler's resources of both harts and the two state
invariants, `boot` is safe against the store's interface, as both harts run the scheduler
(`sched_spec`). The state invariants are in the namespace `stateN` (rank `0`), the store in
`storeN` (rank `1`), and the domain of a kernel is `coopDom = cut 1 ∪ nspace 1 storeN`, over
which `store_wp` gives the weakest precondition against the empty interface.

**The closed world**: no application labels (`CoopLabels`), and the decoder `coopDec`, stratified
by the library's instance for no labels (`stratified_pEmpty`). `safe_of_wp` is the step from an
initialisation to safety: if the points-to assertions of the distinct cells of an initial state
give `boot` a weakest precondition against the empty interface at the empty hypothesis, over any
domain and at any decoder, then no thread of any configuration reachable from `boot` in that
state is stuck (`exists_heap_init`, `pwp_adequacy`). -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-- The counter of process `p`, a private cell of its code. -/
abbrev cntAddr (p : Nat) : Nat := p + 40

variable {U : Type → Type} {D : (r : Nat) → U (Carrier KBase U r) → KProp Nat U}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat U}

/-! ## The contexts and payloads -/

/-- The contexts of the kernels: the schedulers' of the two harts and the two processes'. -/
abbrev coopCs : List Nat := [sctxAddr 0, sctxAddr 1, ctxAddr 0, ctxAddr 1]

/-- The payloads of the kernels on the scheduler of `Sched.lean`: `procPay` at the processes'
contexts and `schedPay` at the schedulers'. -/
def coopPay (c h : Nat) : KProp Nat U :=
  if c = ctxAddr 0 then procPay 0 h else if c = ctxAddr 1 then procPay 1 h
  else if c = sctxAddr 0 then schedPay 0 h else schedPay 1 h

/-- The payloads `coopPay` fit at `1`. -/
instance payFits_coopPay : PayFits 1 (coopPay (U := U)) where
  fits c h := by
    unfold coopPay
    repeat' first | exact fits_procPay _ _ _ | exact fits_schedPay _ _ _ | split

/-- The contexts `coopCs` and payloads `coopPay` are those of the scheduler. -/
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

/-- The namespace of the state invariants (of rank `0`). -/
abbrev stateN : Name → Prop := fun _ => True

/-- The namespace of the store (of rank `1`). -/
abbrev storeN : Name → Prop := fun _ => True

/-- The domain of the kernels: the names below `1` and those of the store. -/
abbrev coopDom : NSet (IName Nat) := NSet.union (cut 1) (nspace 1 storeN)

/-! ## The closed world -/

/-- No application labels: the closed kernels have native invariants only. -/
abbrev CoopLabels : Type → Type := fun _ => PEmpty

/-- The decoder of the closed kernels: there is no application label to interpret. It is
stratified by the library's instance for no labels (`stratified_pEmpty`). -/
def coopDec : (r : Nat) → CoopLabels (Carrier KBase CoopLabels r) → KProp Nat CoopLabels :=
  fun _ u => nomatch u

/-- **Adequacy in the closed world**, for a kernel booted from the state `σ`, over any domain `S`
and at any decoder `d`: if the points-to assertions of the distinct cells `ls`, all present in
`σ`, give `boot` a weakest precondition against the empty interface at the empty hypothesis over
`S`, then however the two harts interleave, no thread of any configuration reachable from
`([.boot], σ)` is stuck (`exists_heap_init`, `pwp_adequacy`). -/
theorem safe_of_wp {I : Type} [Rank I] {U : Type → Type} {S : NSet (IName I)}
    {d : Label I KBase U → KProp I U} {σ : MState} {ls : List Cell} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ l ≠ none)
    (hwp : iprop([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd S d S S (pwp S d ∅ ⊥ S (.boot : MExpr P) fun _ => iprop(⌜True⌝)))
    (es' : List (MExpr P)) (σ' : MState) (hsteps : ([.boot], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := I) (G := Unit) (U := U) σ hnd hls unit_valid
  refine (pwp_adequacy (S := S) (d := d) (φ := fun _ => True) hb ?_ es' σ' hsteps).1
  refine hinit.trans ?_
  iintro ⟨HSI, Hls, -⟩
  imod hwp $$ Hls with Hwp
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iexact Hwp

end NoStepIndex.Kernel

end
