/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Level
public import Lantana.Prelude.OrdinalLevel
public import NoStepIndex.Model.Tower.Rank

/-! # Ranks as levels

The ranks of a tower are levels (`Level.ofRank`): the order of levels is the order of the ranks,
with the same least element and successors, so the maximum of levels is the maximum of ranks
(`Level.max_eq_rank_max`). At the ordinals, the ranks of a world, `Level.ofRank` is the instance
`Ordinal.instLevel` up to the unfolding of instances. -/

@[expose] public noncomputable section

namespace Lantana

open NoStepIndex

universe u

/-- The ranks of a tower, ordered as levels. -/
instance Level.ofRank {I : Type u} [Rank I] : Level I where
  lt_wf := Rank.lt_wf
  lt_trans := Std.lt_trans
  lt_trichotomy := Std.lt_trichotomy
  le_iff_lt_or_eq := Std.le_iff_lt_or_eq
  succ := Rank.succ
  lt_succ := Rank.lt_succ
  succ_le_of_lt := Rank.succ_le_of_lt
  zero := Rank.zero
  zero_le := Rank.zero_le

theorem Level.max_eq_rank_max {I : Type u} [Rank I] (a b : I) :
    Level.max a b = Max.max a b := by
  by_cases h : a < b
  · rw [Level.max_of_lt h]
    exact (Std.LawfulOrderLeftLeaningMax.max_eq_right _ _ (Std.not_le.2 h)).symm
  · rw [Level.max_of_not_lt h]
    exact (Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ (Std.not_lt.1 h)).symm

/-- At the ordinals, the ranks of a world, the two orders of levels are one instance. -/
example : (Level.ofRank : Level Ordinals.Ordinal.{u}) = Ordinal.instLevel := by
  with_reducible_and_instances rfl

end Lantana

end
