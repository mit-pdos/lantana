/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Ordinal

/-! # Comparisons of layers

The tactics `layer_lt` and `layer_le` prove the comparisons of fuel layers that the rules of
funds ask: a hypothesis, two numerals, or a numeral and `ω`.
See `docs/budget.md`, §2. -/

public section

namespace Lantana

/-- `layer_lt` proves `ℓ < ℓ'` for layers from a hypothesis, for two numerals, or for a numeral
and `ω`. -/
macro "layer_lt" : tactic =>
  `(tactic| first
    | assumption
    | exact Ordinals.Ordinal.zero_lt_one
    | exact Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)
    | exact Ordinals.Ordinal.ofNat_lt_omega _)

/-- `layer_le` proves `ℓ ≤ ℓ'` for layers that are equal, from a hypothesis, or by `layer_lt`. -/
macro "layer_le" : tactic =>
  `(tactic| first
    | exact Ordinals.Ordinal.le_rfl
    | assumption
    | exact Ordinals.Ordinal.zero_le _
    | exact Ordinals.Ordinal.le_of_lt (by layer_lt))

end Lantana
