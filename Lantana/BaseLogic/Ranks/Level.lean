/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Level
public import NoStepIndex.Model.Tower.Rank

/-! # Ranks as levels

The ranks of a tower are levels (`Level.ofRank`): the order of levels is the order of the ranks,
with the same least element and successors, so the maximum of levels is the maximum of ranks
(`Level.max_eq_rank_max`). At a world, whose ranks are the ordinals, `Level.ofRank` is the
instance `Ordinal.instLevel` up to the unfolding of instances. -/

@[expose] public noncomputable section

namespace Lantana

open NoStepIndex

universe u

/-- The ranks of a tower, ordered as levels. -/
instance Level.ofRank {I : Type u} [Rank I] : Level I where
  lt_wf := Rank.lt_wf
  lt_trans := Rank.lt_trans
  lt_trichotomy := Rank.lt_trichotomy
  le_iff_lt_or_eq := Rank.le_iff_lt_or_eq
  succ := Rank.succ
  lt_succ := Rank.lt_succ
  succ_le_of_lt := Rank.succ_le_of_lt
  zero := Rank.zero
  zero_le := Rank.zero_le

theorem Level.max_eq_rank_max {I : Type u} [Rank I] (a b : I) :
    Level.max a b = Rank.max a b := rfl

end Lantana

end
