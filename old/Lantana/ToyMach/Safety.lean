/- Waits for `old/Lantana/ToyMach/Readings.lean` (its `toySpec`, `eraReadings`, `resvSpec`),
which waits for the structure `CrashRegistry.Readings` and `Readings.spec` of the crash
registry; the file uses no ghost state. -/
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Readings

/-! # ToyMach: the safety half of the theorem

The global formula's reading, always, gives the two safety items on traces: the events so far
are always well formed, and, while the power is on, the primary never holds the reservation,
since at each position the power is off or the reservation's fact of the current era holds from
there on.  The toy's theorem is in `Lantana.ToyMach.System.Liveness`.
See `docs/toymach.md`, §4.1. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris
open scoped Lantana.TrProp

theorem always_toySpec_external_subset_eventsWellFormed :
    (□ₜ toySpec) ⊆ eventsWellFormed :=
  TrProp.always_mono TrProp.and_elim_left

theorem always_toySpec_external_subset_resvSafe :
    (□ₜ toySpec) ⊆ resvSafe := by
  refine TrProp.always_mono fun τ h (hp : τ.now.cfg.2.pow = true) => ?_
  rcases h.2 with (h' : τ.now.cfg.2.pow = false) | ⟨g, (hg : τ.now.cfg.2.gen = g), hr, -⟩
  · rw [hp] at h'
    cases h'
  · exact TrProp.always_elim τ hr ⟨hp, hg⟩

end Lantana.ToyMach
