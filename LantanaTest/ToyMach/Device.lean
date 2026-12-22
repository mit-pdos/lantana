/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.Device

/-! # Tests of the device's standing promise

The reading of the device's part of the link; a snapshot taken after a pop that emits guarantees
the goal of the promise made at the count before; half of the queue at the empty queue guarantees
the goal of every promise of the device; and the power-on, after which the device runs by
`dev_spec_era`. Every test is at a signature `S` and a knowledge `G`.
See `docs/toymach.md`, §9. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.ToyMach Lantana.Model
open scoped Lantana.Measure Lantana.TrProp

/-- The namespace of the invariant of the events in the tests of the device. -/
abbrev devEventsN : Namespace := nroot.@"toyDevTest"

section Device

variable {S : Sig} {G : S.Know} {g : Nat}

/-! ## The guarantees -/

/-- The device's part of the link reads, against the state interpretation, that while the era is
live a promise `devPops` of the bytes it has emitted is registered. -/
example (tags : OblMap Promise) (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ devLink g tags ⊢@{S.iProp}
      ⌜σ.Live g → ∃ k, get? tags k = some (Promise.devPops (openBytes es).length)⌝ :=
  devLink_fact

/-- The quarter of the bytes emitted after a pop that emits `b` gives a snapshot, which with the
era's names guarantees the goal of the promise made at the count before the pop. -/
example (γs : EraNames) (bs : List Nat) (b : Nat) :
    eraName g γs ⊢@{S.iProp} outQuarter γs (bs ++ [b]) -∗
      outQuarter γs (bs ++ [b]) ∗
        ∃ R : S.iProp, S.guarAt G 0 R ((eraSpec S g).goal (.devPops bs.length)) ∗ R := by
  iintro #Hn Ho
  ihave #Hs := outShare_snap _ _ _ $$ Ho
  iframe Ho
  iexists iprop(eraName g γs ∗ outSnap γs (bs ++ [b]))
  isplitr
  · iapply guar_outSnap_devPops
    simp
  · iframe Hn Hs

/-- Half of the queue at the empty queue, with the era's names, guarantees the goal of every
promise of the device. -/
example (γs : EraNames) (m : Nat) :
    ⊢ S.guarAt G 0 iprop(eraName g γs ∗ queueVar γs []) ((eraSpec S g).goal (.devPops m)) :=
  guar_queueVar_devPops

/-! ## The device from the power-on -/

section Registry
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]

/-- The power-on with the device's reserve, the global formula and the other threads' weakest
preconditions assumed: the invariant on what was sent is allocated from the queue at the reset
machine, and the device runs from the counts zero with its promise in its bill. -/
example (i : ThreadId) (μ₁ μ₂ : Measure) :
    (code(∃ es, eventsVar es) : S.Code).handle ↑devEventsN ⊢ toyAlways -∗ powerVar g false -∗
      (∀ γs γr k₁, eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
        S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      (∀ γs γr k₂, eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
        S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        S.wpPower G i) -∗
      S.wpPower G i := by
  iintro #Hinv #Ht Hp Hw₁ Hw₂ Hw
  iapply wpPower_on_era i g μ₁ μ₂ deviceReserve $$ Hp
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
  · iapply dev_spec_era $$ R Hs Ht Hp₃
  · iapply Hw $$ Hp Hm

end Registry

end Device

end LantanaTest.ToyMach
