/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Programs

/-! # ToyMach: the safety half of the theorem

The global formula's reading, always, gives the two safety properties on traces: the events
so far are always well formed (`always_toySpec_external_subset_eventsWellFormed`), and, while
the power is on, the primary never holds the reservation (`always_toySpec_external_subset_resvSafe`:
at each position the power is off, or the generation is `g` and the reservation's fact of era `g`
holds from there on, in particular there).  With the start (`toy_start`), one application of
adequacy gives the safety half of the toy's theorem (`toy_safety`), and under strong fairness of
the three families (`toy_safety_of_strongFair`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris
open scoped Lantana.TrProp Lantana.TrSpec

variable {GF : BundledGFunctors}

/-- Always, the global formula's reading says that the events so far are well formed. -/
theorem always_toySpec_external_subset_eventsWellFormed :
    (□ₛ toySpec (GF := GF)).external ⊆ eventsWellFormed :=
  TrProp.always_mono TrProp.and_elim_left

/-- Always, the global formula's reading says that the primary does not hold the reservation while
the power is on: the power is off, or the generation is `g` and the reservation's fact of era
`g` holds now. -/
theorem always_toySpec_external_subset_resvSafe :
    (□ₛ toySpec (GF := GF)).external ⊆ resvSafe := by
  refine TrProp.always_mono fun τ h (hp : τ.now.cfg.2.pow = true) => ?_
  rcases h.2 with (h' : τ.now.cfg.2.pow = false) | ⟨g, (hg : τ.now.cfg.2.gen = g), hr, -⟩
  · rw [hp] at h'
    cases h'
  · exact TrProp.always_elim τ hr ⟨hp, hg⟩

/-- **The toy's theorem, its safety half.**  On every behaviour from the initial configuration
that is fairly scheduled and on which the declared assumptions hold, no thread is ever stuck,
the events so far are always well formed, and, while the power is on, the primary never holds
the reservation. -/
theorem toy_safety (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ := by
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := toy_adequacy 0 (□ₛ toySpec) (eventsWellFormed ∧ₜ resvSafe)
    (TrProp.and_intro (always_toySpec_external_subset_eventsWellFormed (GF := ToyGF))
      (always_toySpec_external_subset_resvSafe (GF := ToyGF)))
    τ hbeh hfair hhold hpos hinit (toy_start 0)
  exact ⟨h₃, h₁, h₂⟩

/-- **The toy's theorem, its safety half, under strong fairness**: on every fairly scheduled
behaviour from the initial configuration on which every action of the three families is strongly
fair. -/
theorem toy_safety_of_strongFair (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ := by
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := toy_adequacy_of_strongFair 0 (□ₛ toySpec)
    (eventsWellFormed ∧ₜ resvSafe)
    (TrProp.and_intro (always_toySpec_external_subset_eventsWellFormed (GF := ToyGF))
      (always_toySpec_external_subset_resvSafe (GF := ToyGF)))
    τ hbeh hfair hv hp ha hpos hinit (toy_start 0)
  exact ⟨h₃, h₁, h₂⟩

end Lantana.ToyMach
