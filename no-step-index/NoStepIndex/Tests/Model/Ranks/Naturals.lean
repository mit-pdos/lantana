module

public import NoStepIndex.Model.Tower.HasRank

/-! # The naturals as ranks

The rank order of the examples that need no limit rank: the natural numbers (`Rank Nat`), with
rank inference at their numerals (`RankLe.nat_zero`, `RankLe.nat_succ`), since `decide` does not
reduce at the transparency of instances. The core is general in the rank order and gives the
instance at the ordinals (`Model/Tower/Rank.lean`). The instances here keep the namespaces of the
classes they instantiate, `NoStepIndex` and `NoStepIndex.RankLe`, and not the namespace of an
example. -/

@[expose] public section

namespace NoStepIndex

instance : Rank Nat where
  lt_wf := Nat.lt_wfRel.wf
  succ := Nat.succ
  lt_succ := Nat.lt_succ_self
  succ_le_of_lt := Nat.succ_le_of_lt
  zero := 0
  zero_le := Nat.zero_le

namespace RankLe

instance nat_zero (r : Nat) : RankLe (0 : Nat) r := ⟨Nat.zero_le r⟩

instance nat_succ {r s : Nat} [h : RankLe r s] : RankLe (r + 1) (s + 1) :=
  ⟨Nat.succ_le_succ h.le⟩

end RankLe

end NoStepIndex

end
