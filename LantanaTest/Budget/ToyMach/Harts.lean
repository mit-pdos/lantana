/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.Harts

/-! # Tests of the two harts with units

The power-on with units of the depths `primaryDepth` and `secondaryDepth` in the harts' promises,
after which the invariant on the flag is allocated and the two harts run by `primary_spec` and
`secondary_spec`. The test is at a signature `S` and a knowledge `G`.
See `docs/budget.md`, §10. -/

namespace LantanaTest.Budget.ToyMach.Harts

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.ToyMach Lantana.Model
open scoped Lantana.Measure

/-- The namespace of the invariant of the events in the tests of the harts with units. -/
abbrev hartsEventsN : Namespace := nroot.@"toyBudgetHartsTest"

section Harts

variable {S : Sig} {G : S.Know} {g : Nat}
  [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]

/-- The power-on with units of the depths `primaryDepth` and `secondaryDepth` in the harts'
promises, the era's invariants allocated by an assumed model update and the other threads'
weakest preconditions assumed: the two harts run from the counts zero with their promises. -/
example (i : ThreadId) (d₃ : Depth) :
    (code(∃ es, eventsVar es) : S.Code).handle ↑hartsEventsN ⊢ powerVar g false -∗
      (∀ γs, resvVar γs none -∗ queueVar γs [] -∗ outQuarter γs [] -∗
        S.mupdAt G ∅ ∅ iprop(∃ γ, sendInv g γs γ ∗ sentVar γ [] ∗ resvAlways g γs)) -∗
      (∀ γs γr k₃, Budgeted.eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ -∗
        S.wpDevAt G γs g (3 * g + 3) (fun _ => 0) {k₃} .top) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        S.wpPower G i) -∗
      S.wpPower G i := by
  iintro #Hinv Hp Halloc Hd Hw
  iapply Budgeted.wpPower_on_era i g Budgeted.primaryDepth Budgeted.secondaryDepth d₃ $$ Hp
  iintro %es %_ He
  iinv Hinv with HE Hclose₁
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera Hμ Ho Hp #R Hm Hp₁ Hp₂ Hp₃
  rw [eraMirror_reset]
  icases Hμ with ⟨Hl, Hv, Hq⟩
  imod Halloc $$ Hv Hq Ho with ⟨%γ, #Hs, Hsent, #Hres⟩
  imod Budgeted.storeInv_alloc g γs γr k₁ Budgeted.primaryDepth (E := ∅) $$ Hl Hp₁
    with ⟨#HI, Hq, Hpp⟩
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iexists _
    iexact He'
  imodintro
  isplitl [Hsent Hq Hpp]
  · iapply Budgeted.primary_spec $$ R HI Hs Hsent Hq Hpp
  isplitl [Hp₂]
  · iapply Budgeted.secondary_spec $$ R HI Hres Hp₂
  isplitl [Hd Hp₃]
  · iapply Hd $$ Hp₃
  · iapply Hw $$ Hp Hm

end Harts

end LantanaTest.Budget.ToyMach.Harts
