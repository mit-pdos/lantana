/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Events.Step
public import LantanaTest.Events.Run

/-! # A language whose steps emit events: the property and the end-to-end theorem

`gEvents`: always, the events so far are those the state determines. An `alwaysI` holding
`True` guarantees it, by the rule `guar_stateEvents` (`guar_alwaysI_events`) or by the class
`StateEventsFact` and the inferred guarantee. `adequacy`: on every fairly scheduled behavior of
the counter from the state `0`, at every position, the events so far are those the state of that
position determines.
See `docs/adequacy.md`, §2.1.
-/

@[expose] public noncomputable section

namespace LantanaTest.Events

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana
open scoped Lantana.TrSpec Lantana.TrProp

/-- Always, the events so far are those the state determines. -/
def gEvents {GF : BundledGFunctors} : TrSpec Exp St Nat GF :=
  □ₛ TrSpec.stateEvents fun n es _ => es = eventsUpTo n

/-- At every position, the events so far are those the state determines. -/
def rEvents : TrProp (EventCfg Exp St Nat) :=
  □ₜ TrProp.stateEvents fun n es _ => es = eventsUpTo n

theorem gEvents_external_subset {GF : BundledGFunctors} :
    (gEvents (GF := GF)).external ⊆ rEvents :=
  TrProp.subset_refl _

/-- The namespace of the always. -/
def eventsN : Namespace := nroot.@"events"

section Guarantee
variable {GF : BundledGFunctors} [ModelGS Empty GF] [TemporalGS Exp St Nat GF]

/-- `True` guarantees the atom: the state interpretation alone determines the events so far. -/
theorem guar_true_stateEvents :
    ⊢@{IProp GF} iprop(True) ⊨ₜ TrSpec.stateEvents fun n es _ => es = eventsUpTo n :=
  guar_stateEvents _ _ fun n es tp => by
    rw [stateInterp_eq]
    iintro ⟨%h, -⟩
    ipureintro
    exact h

/-- The always holding `True` guarantees the property. -/
theorem guar_alwaysI_events : ⊢@{IProp GF} alwaysI eventsN iprop(True) ⊨ₜ gEvents :=
  guar_alwaysI_valid guar_true_stateEvents

/-- The state interpretation and `True` determine the events so far. -/
instance stateEventsFact_true :
    StateEventsFact (GF := GF) iprop(True)
      fun n es (_ : ThreadPool Exp) => es = eventsUpTo n where
  stateEvents_fact n es tp := by
    rw [stateInterp_eq]
    iintro ⟨%h, -⟩
    ipureintro
    exact h

/-- The same guarantee, inferred. -/
example : ⊢@{IProp GF} alwaysI eventsN iprop(True) ⊨ₜ
    □ₛ TrSpec.stateEvents fun n es _ => es = eventsUpTo n :=
  IntoGuar.into_guar

end Guarantee

/-- **The events of the counter.** On every behavior from the counter at the state `0` on which
the counter is fairly scheduled, at every position, the events so far are the numbers below the
state of that position that are not `2` modulo `3`. The events recorded at position `0` are
arbitrary. -/
theorem adequacy (τ : Trace (EventCfg Exp St Nat)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([.count], 0)) :
    ∀ k, Trace.events ⟨k, τ.seq⟩ = (List.range (τ.seq k).cfg.2).filter fun m => m % 3 ≠ 2 := by
  have h := lwp_adequacy_temporal (GF := EventsGF) (Idx := Empty) 0 [.count] gEvents rEvents
    gEvents_external_subset τ hbeh hfair (Fairness.Assumptions.hold_empty _) hpos hinit ?_
  · intro k
    exact h k (hpos ▸ Nat.zero_le k)
  · intro _ _
    refine ⟨0, ?_⟩
    imodintro
    iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
    isplitr
    · rw [stateInterp_eq]
      ipureintro
      rfl
    rw [show List.range [Exp.count].length = [0] from rfl]
    iintro - HT -
    icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HB⟩
    imod alwaysI_alloc (N := eventsN) (P := iprop(True)) $$ [] with #HA
    · inext
      itrivial
    imodintro
    iexists alwaysI eventsN iprop(True)
    isplitr
    · iapply guar_alwaysI_events
    iframe HA
    iintro -
    imodintro
    iapply BigSepL.bigSepL_singleton.mpr
    iapply counter_spec $$ HB

/-! ## Checks -/

/-- The theorem applies to the run of the counter. -/
example (es₀ : List Nat) (k : Nat) :
    Trace.events ⟨k, run es₀⟩ = (List.range k).filter fun m => m % 3 ≠ 2 := by
  have h := adequacy ⟨0, run es₀⟩ (isBehavior_run es₀) (fairScheduling_run es₀) rfl
    (run_cfg es₀ 0) k
  rwa [run_cfg] at h

/-! The theorem depends only on the standard axioms. -/

/--
info: 'LantanaTest.Events.adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

end LantanaTest.Events
