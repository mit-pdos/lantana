/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.Device

/-! # Tests of the device with units

The device's loop head at a bill of one obligation, paid by a unit, and the power-on with a unit
of the depth `deviceDepth` in the device's promise, after which the device runs by
`dev_spec_era`. Every test is at a signature `S` and a knowledge `G`.
See `docs/budget.md`, §10. -/

namespace LantanaTest.Budget.ToyMach.Device

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.ToyMach Lantana.Model
open scoped Lantana.Measure

/-- The namespace of the invariant of the events in the tests of the device with units. -/
abbrev devEventsN : Namespace := nroot.@"toyBudgetDevTest"

section Device

variable {S : Sig} {G : S.Know} {g : Nat}

/-- The device that owes `k`, at its loop head with a witness of its arm: a unit of `k` pays the
wait, and the caller owes the device at its pop arm. -/
example {γs : EraNames} {i : ThreadId} {c : Idx → Nat} {kw : FairWitId} {e : Nat} {k : OblId}
    {ℓ : Layer} (α : Fuel) (he : c (.arm i) = e) :
    (∀ c', S.wpDevAt G γs g i c' {k} .pop) ⊢ Fair.wit kw (.arm i) e -∗
      Fair.fuels kw α ∅ -∗ Budget.unit {k} ℓ Budgeted.topDepth -∗
      S.wpDevAt G γs g i c {k} .top :=
  Budgeted.dev_top_wit α c he

/-! ## The device from the power-on -/

section Registry
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]

/-- The power-on with a unit of the depth `deviceDepth` in the device's promise, the other
threads' weakest preconditions assumed: the invariant on what was sent is allocated after the
step, and the device runs from the counts zero with its promise in its bill. -/
example (i : ThreadId) (d₁ d₂ : Depth) :
    (code(∃ es, eventsVar es) : S.Code).handle ↑devEventsN ⊢ toyAlways -∗ powerVar g false -∗
      (∀ γs γr k₁, Budgeted.eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
        S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      (∀ γs γr k₂, Budgeted.eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
        S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        S.wpPower G i) -∗
      S.wpPower G i := by
  iintro #Hinv #Ht Hp Hw₁ Hw₂ Hw
  iapply Budgeted.wpPower_on_era i g d₁ d₂ Budgeted.deviceDepth $$ Hp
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
  icases Hμ with ⟨-, -, Hq⟩
  imod sentVar_alloc with ⟨%γ, Hsent, -⟩
  imod Code.handle_alloc (sendContent γs γ) G ↑(sendN.@g) $$ [Hq Ho Hsent] with #Hs
  · iapply sendContent_join $$ Hq Ho Hsent
    ipureintro
    exact ⟨rfl, List.nil_prefix⟩
  ihave #Hs : sendInv g γs γ $$ [Hs]
  · iunfold sendInv
    iexact Hs
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iexists _
    iexact He'
  imodintro
  isplitl [Hw₁ Hp₁]
  · iapply Hw₁ $$ Hp₁
  isplitl [Hw₂ Hp₂]
  · iapply Hw₂ $$ Hp₂
  isplitl [Hp₃]
  · iapply Budgeted.dev_spec_era $$ R Hs Ht Hp₃
  · iapply Hw $$ Hp Hm

end Registry

end Device

end LantanaTest.Budget.ToyMach.Device
