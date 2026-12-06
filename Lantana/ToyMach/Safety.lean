/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Invariants

/-! # ToyMach: the safety half of the theorem

The global formula's reading, always, gives the two safety properties on traces: the events
so far are always well formed (`always_toySpec_external_subset_eventsWellFormed`), and, while
the power is on, the primary never holds the reservation
(`always_toySpec_external_subset_resvSafe`: at each position the power is off, or the
generation is `g` and the reservation's fact of era `g` holds from there on, in particular
there).  The toy's theorem is in `Lantana.ToyMach.Liveness`.
See `docs/toymach.md`, §4.1. -/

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

end Lantana.ToyMach
