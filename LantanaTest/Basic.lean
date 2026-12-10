/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Iris.Algebra.StepIndexChoice

/-! Smoke tests: the package imports Iris, whose step index is the ordinals. -/

example : Iris.SI = Ordinals.Ordinal.{3} := rfl
