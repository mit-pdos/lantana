/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Algebra.Measure

/-! # Tests of the measures

The notation of measures, the interpretation of numerals by `Measure.rep`, and that `▽` at a
higher layer dominates everything below.
See `Lantana/Algebra/Measure.lean`. -/

namespace LantanaTest.Algebra.Measure

open Ordinals Ordinal Lantana Measure

/-! ## Notation: numerals, `+`, `*`, `^`, `▽`, `ℵ`, `⟪hwf, a⟫` -/

example : Measure := 5 * ▽ + 5
example (μ : Measure) : Measure := μ * ▽ + 1
-- The exponent is a measure: in `▽ ^ 2` Lean would read `2` as a `Nat`.
example : Measure := ▽ ^ (2 : Measure) * ℵ
example : Measure := ⟪Nat.lt_wfRel.wf, 3⟫
example (n : Nat) : Measure := n + 1

/-! ## Interpretation of numerals -/

example (ℓ : Layer) : rep ℓ (3 : Measure) = (3 : Fuel) := rep_ofNat ℓ 3

example (ℓ : Layer) (n : Nat) : rep ℓ (n : Measure) = (n : Fuel) := rep_nat ℓ n

example (ℓ : Layer) : rep ℓ (2 + 3 : Measure) = (5 : Fuel) := by
  rw [rep_add, rep_ofNat, rep_ofNat]
  exact nadd_ofNat 2 3

/-! ## Layers: `▽` at a higher layer dominates everything below -/

example (μ : Measure) : rep 0 μ < rep 1 ▽ :=
  layer_dominates μ zero_lt_one

example (ℓ : Layer) (μ : Measure) : rep ℓ μ < rep ℓ (μ + 1) :=
  rep_lt_rep_add_one_of_le μ Ordinal.le_rfl

example (ℓ : Layer) : rep ℓ (5 : Measure) < rep ℓ ℵ :=
  rep_embed_lt_rep_large ℓ _ 5

end LantanaTest.Algebra.Measure
