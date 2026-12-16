/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Iris.Algebra.Frac

/-! # Positive rationals

A fact on Iris-Lean's positive rationals `Qp`, beside its `Qp.half_add_half`: halving is
additive. -/

@[expose] public section

namespace Iris.Qp

theorem half_add (p q : Qp) : (p + q).half = p.half + q.half :=
  Subtype.ext (by grind)

end Iris.Qp
