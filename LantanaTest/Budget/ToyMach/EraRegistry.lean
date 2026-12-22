/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.EraRegistry
public import Lantana.ToyMach.System.EraCut
public import NoStepIndex.ProofMode.Codes

/-! # Tests of a thread's promise with a unit

A promise with a unit read in the era's registry, and the power thread's loop with units of any
depths in the three promises. Every test is at a signature `S` and a knowledge `G`.
See `docs/budget.md`, §10. -/

namespace LantanaTest.Budget.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.ToyMach Lantana.Model
open scoped Lantana.Measure Lantana.TrProp

section EraRegistry

variable {S : Sig} {G : S.Know} {g : Nat}
  [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]

/-- A thread that holds its promise with a unit reads the promise's layer from the era's
registry, or finds the era over; the unit stays in the promise. -/
example (γr : CrashRegistry.Names) (j : ThreadId) (k : OblId) (t : Promise)
    (d : Depth) (E : NSet Name) (hN : ↑(eraRegN.@g) ⊆ E) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ Budgeted.eraPromise γr g j k t d -∗
      S.fupdAt G E E iprop(Budgeted.eraPromise γr g j k t d ∗
        (Wit.layer k ((eraSpec S g).layer t) ∨ eraOver g)) := by
  iintro #R Hp
  imod CrashRegistry.registry_acc ((eraSpec S g).regN_subset hN) $$ R with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · unfold Budgeted.eraPromise ToyMach.eraPromise
    icases Hp with ⟨Hk, Hown, Hkk, HP, W, HU⟩
    icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
    icases CrashRegistry.layer_lookup ht $$ Ho with ⟨Ho, #W'⟩
    imod Hclose $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho HL
    imodintro
    iframe Hk Hown Hkk HP W HU
    ileft
    iexact W'
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iframe Hp
    iright
    rw [eraSpec_dead]
    iexact HD

/-- The power thread's loop, by coinduction: the power-on with units of any depths in the three
promises, then the cut; the forked threads' weakest preconditions are assumed. -/
example (i : ThreadId) (d₁ d₂ d₃ : Depth) :
    (code(∃ es, eventsVar es) : S.Code).handle ↑eventsN ⊢
      □ (∀ g γs γr k₁, eraName g γs -∗ Budgeted.eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
        S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      □ (∀ g γs γr k₂, CrashRegistry.registry (eraSpec S g) γr -∗
        Budgeted.eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
        S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      □ (∀ g γs γr k₃, Budgeted.eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ -∗
        S.wpDevAt G γs g (3 * g + 3) (fun _ => 0) {k₃} .top) -∗
      ∀ g, powerVar g false -∗ S.wpPower G i := by
  iintro #Hinv #Hw₁ #Hw₂ #Hd %g Hp
  iapply (wpPower_coind (i := i) (I := fun g => powerVar g false)) $$ [] %g Hp
  iintro !> %gh' %hg #IH %g Hp
  iapply Budgeted.wpPower_on_era i g d₁ d₂ d₃ $$ Hp
  iintro %es %_ He
  iinv Hinv with HE Hclose₁
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera - - Hp #R Hm Hp₁ Hp₂ Hp₃
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iexists _
    iexact He'
  imodintro
  isplitl [Hp₁]
  · iapply Hw₁ $$ Hera Hp₁
  isplitl [Hp₂]
  · iapply Hw₂ $$ R Hp₂
  isplitl [Hp₃]
  · iapply Hd $$ Hp₃
  iapply wpPower_cut_era i g γr (⊤ \ ↑eventsN) (eraRegN_subset_diff_eventsN g) $$ R Hm Hp
  iintro %es₁ %_ He₁
  iinv Hinv with HE Hclose₁
  imodintro
  icases HE with ⟨%es₂, He₂⟩
  imod eventsVar_update _ _ (es₁ ++ [.powerOff]) $$ He₁ He₂ with ⟨-, He₁, He₂⟩
  imod Hclose₁ $$ [He₂] with -
  · iexists _
    iexact He₂
  imodintro
  iframe He₁
  iintro Hp -
  iapply IH $$ %(g + 1) Hp

end EraRegistry

end LantanaTest.Budget.ToyMach
