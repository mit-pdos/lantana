/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the ranks of a world (`Lantana/BaseLogic/Ranks/OrdinalRank.lean`), at a world that
is a variable: its ranks are the ordinals, written `0`, `r + 1` and `max a b` or with the
operations of the rank order; instance search ranks a proposition and compares ranks in either
spelling, `rank_decide` decides comparisons, and the levels of the ranks are those of the
ordinals. -/

namespace LantanaTest.Ranks

open Iris Iris.BI Iris.ProofMode Lantana

variable {GF : WorldSig} [InvGS GF] {N : Namespace} {r s : GF.I}

/-! ## Two spellings of the ranks -/

example : (Rank.zero : GF.I) = 0 ∧ Rank.succ r = r + 1 ∧ Rank.max r s = max r s :=
  ⟨Rank.zero_eq_zero, Rank.succ_eq_add_one r, Rank.max_eq_max r s⟩

example : Rank.succ (Rank.max r Rank.zero) = max r 0 + 1 := by simp

/-! ## Ranks found by instance search -/

/-- A conjunction of a proposition of rank `0` and one of rank `r + 1` has rank `r + 1`. -/
example (P Q : IProp GF) [HasRank P 0] [HasRank Q (r + 1)] : HasRank iprop(P ∗ Q) (r + 1) :=
  inferInstance

example (P Q : IProp GF) [HasRank P r] [HasRank Q (r + 1)] : HasRank iprop(P ∗ Q ∗ P) (r + 1) :=
  inferInstance

/-- A maximum of finite ranks is computed. -/
example (P Q : IProp GF) [HasRank P 1] [HasRank Q (Rank.succ 2)] : HasRank iprop(P ∗ Q) 3 :=
  inferInstance

/-- The handle of an invariant whose content has rank `max r s + 1` fits at `max r s + 2`. -/
example (P : IProp GF) [HasRank P (max r s + 1)] : FitsBelow (max r s + 2) (inv N P) :=
  inferInstance

example (P : IProp GF) [HasRank P (r + 1)] : FitsBelow (Rank.succ (Rank.succ (r + 1))) (inv N P) :=
  inferInstance

example : RankLe (Rank.succ r) (r + 2) ∧ RankLe (max r 1) (max (max r 1) s + 1) ∧
    RankLe (0 : GF.I) r ∧ RankLe (Rank.max 3 1 : GF.I) (max r 2 + 3) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

example : True := by
  fail_if_success have : RankLe (r + 1) r := inferInstance
  fail_if_success have : RankLe (2 : GF.I) (Rank.succ 0) := inferInstance
  trivial

/-! ## Deciding comparisons -/

/-- Finite ranks, at a world that is a variable. -/
example : (Rank.succ (Rank.succ 2) : GF.I) = 4 ∧ (Rank.succ 2 : GF.I) < 4 ∧
    max (1 : GF.I) 3 = 1 + 2 ∧ ¬(5 : GF.I) ≤ Rank.max 4 0 := by
  rank_decide

/-- Ranks above a common rank. -/
example : r < r + 1 ∧ Rank.succ r ≤ r + 2 ∧ r + 1 ≠ r ∧ Rank.succ (r + 1) = r + 2 := by
  rank_decide

example (P : IProp GF) [HasRank P (r + 1)] : Fits (r + 3) (inv N P) :=
  HasRank.fits_of_le (by rank_decide)

/-! ## The levels of the ranks

The ranks of a tower order its levels (`Level.ofRank`); at a world they are the ordinals, whose
levels are `Ordinal.instLevel`: the two are one instance, up to the unfolding of instances. -/

example : (Level.ofRank : Level GF.I) = Ordinal.instLevel := by
  with_reducible_and_instances rfl

end LantanaTest.Ranks
