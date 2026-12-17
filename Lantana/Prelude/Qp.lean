/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Iris.Algebra.Frac

/-! # Positive rationals

Facts on Iris-Lean's positive rationals `Qp` that it does not state: `+` is associative and
commutative, a summand is at most any bound of the sum, `1 + q` is never at most `1`, and halving
is additive (beside its `Qp.half_add_half`). -/

@[expose] public section

namespace Iris.Qp

theorem add_assoc (p q r : Qp) : p + q + r = p + (q + r) :=
  Subtype.ext (Rat.add_assoc p.val q.val r.val)

theorem add_comm (p q : Qp) : p + q = q + p :=
  Subtype.ext (Rat.add_comm p.val q.val)

theorem le_of_add_le_left {p q r : Qp} (h : p + q ≤ r) : p ≤ r := by
  have := q.2
  simp only [Qp.le_iff, Qp.val_add] at *
  grind

theorem not_one_add_le_one (q : Qp) : ¬(1 : Qp) + q ≤ 1 := by
  have := q.2
  simp only [Qp.le_iff, Qp.val_add, Qp.val_one]
  grind

theorem half_add (p q : Qp) : (p + q).half = p.half + q.half :=
  Subtype.ext (by grind)

end Iris.Qp
