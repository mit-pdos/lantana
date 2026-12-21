/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Layer

/-! # Tests of the layer tactics

The layer tactics compare layers written with numerals and `succ`, go down a successor and
through hypotheses, and refuse a comparison that does not hold.
See `Lantana/Budget/Core/Layer.lean`. -/

namespace LantanaTest.Budget.Layer

open Lantana

/-- A layer that is a numeral. -/
abbrev lowLayer : Layer := 2

/-- A layer that is written with `succ`. -/
abbrev highLayer : Layer := (3 : Layer).succ.succ.succ

example : lowLayer < highLayer := by layer_lt
example : lowLayer ≤ highLayer := by layer_le
example : (3 : Layer).succ.succ < highLayer := by layer_lt
example : highLayer < highLayer.succ := by layer_lt
example : highLayer < 7 := by layer_lt
example : (3 : Layer) ≤ 3 := by layer_le
example : (5 : Layer) < Ordinals.Ordinal.omega := by layer_lt
example (L : Layer) (h : highLayer < L) : lowLayer < L := by layer_lt
example (L : Layer) (h : highLayer ≤ L) : lowLayer < L := by layer_lt
example (L L' : Layer) (h : highLayer < L) (h' : L ≤ L') : lowLayer ≤ L' := by layer_le
example (ℓ : Layer) : ℓ < ℓ.succ.succ := by layer_lt
example (ℓ : Layer) : ℓ ≤ ℓ := by layer_le
example (ℓ : Layer) : 0 ≤ ℓ := by layer_le
example (ℓ L : Layer) (h : ℓ.succ < L) : ℓ < L := by layer_lt
example (ℓ L : Layer) (h : ℓ < L) : ℓ.succ ≤ L := by layer_le
example (ℓ L : Layer) (h : ℓ < L) : 0 < L := by layer_lt
example (ℓ₁ ℓ₂ L : Layer) (h₁ : ℓ₁ < ℓ₂) (h₂ : ℓ₂ ≤ L) : ℓ₁ < L := by layer_lt

/-- error: layer_lt: the layer 6 is not below the layer 2 -/
#guard_msgs in
example : highLayer < lowLayer := by layer_lt

/--
error: layer_lt: the layer
  L
is not known to be below the layer
  ℓ
-/
#guard_msgs in
example (ℓ L : Layer) (h : ℓ < L) : L < ℓ := by layer_lt

/--
error: layer_le: the layer
  L
is not known to be at or below the layer
  ℓ
-/
#guard_msgs in
example (ℓ L : Layer) (h : ℓ < L) : L ≤ ℓ := by layer_le

/- A layer that is not known yet is not chosen by the tactic. -/
/--
error: layer_lt: a layer of the comparison
  lowLayer < ?L
is not known yet: give the layer to the rule that asks the comparison
-/
#guard_msgs in
example : ∃ L : Layer, lowLayer < L := ⟨?L, by layer_lt⟩

end LantanaTest.Budget.Layer
