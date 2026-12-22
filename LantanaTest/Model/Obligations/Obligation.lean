/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.Obligation

/-! # Tests of obligations

A step lowers the fuel or discharges, and nothing steps out of a discharge; the order is
reflexive; the owner condition, decided. See `Lantana/Model/Obligations/Obligation.lean`. -/

@[expose] public section

namespace LantanaTest.Model.Obligations.Obligation

open Ordinals Ordinal Lantana Lantana.Model

example : Obligation.Step (.assigned 2 0) (.assigned 1 3) :=
  .inl (ofNat_lt_ofNat_iff.mpr (by decide))

example : Obligation.Step (.assigned 2 0) .discharged := .inr trivial

example : ¬Obligation.Step .discharged (.assigned 1 0) := by
  simp [Obligation.Step]

example (g : Obligation) : g.le g := Obligation.le_refl g

example : Obligation.CondOwner 3 0 (.assigned 1 3) := rfl

example : decide (Obligation.CondOwner 3 0 (.assigned 1 4)) = false := rfl

end LantanaTest.Model.Obligations.Obligation

end
