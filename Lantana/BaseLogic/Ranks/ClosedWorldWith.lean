/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Names

/-! # Closed worlds with names

`WorldSig.closedWith G N`, the world signature of the cameras `G` at the ranks
`Ordinals.Ordinal` with the names `N` at every rank (`(closedWith G N).NameAt r` is `N`) and
the registry of invariants over its labels as its ghost state at the ranks, with numerals, `+`
and `max` at its ranks; `WorldSig.closedWith.RankValue`, the number of a finite rank found by
instance search, which computes a maximum of numerals (`rankEq_max`) and compares finite ranks
(`RankLe.closedWith`). The interpretation of the names is the development's (`InvGS`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

universe u

/-! ## The world signature -/

/-- The closed world signature of the cameras `G` with the names `N` at every rank: the ranks
`Ordinals.Ordinal`, one universe below the cameras, and the registry of invariants over the
labels of the names as the ghost state at the ranks. A `def`, so that the instances stated over a
world signature are found at it. -/
def WorldSig.closedWith (G : GSig.{u + 1}) (N : Type (u + 1)) : WorldSig.{u + 1} where
  I := Ordinals.Ordinal.{u}
  G := G
  F := Over (fun _ => N) RegF
  U := fun _ => N

namespace WorldSig.closedWith

variable {G : GSig.{u + 1}} {N : Type (u + 1)}

/-! The numerals, `+` and `max` of the ordinals, at the rank order of a closed world with
names. -/

instance (n : Nat) : OfNat (closedWith G N).I n := inferInstanceAs (OfNat Ordinals.Ordinal n)

instance : Add (closedWith G N).I := inferInstanceAs (Add Ordinals.Ordinal)

instance : Max (closedWith G N).I := inferInstanceAs (Max Ordinals.Ordinal)

theorem rank_max (a b : (closedWith G N).I) : Rank.max a b = max a b := by
  by_cases h : a < b
  · rw [Rank.max_of_lt h]
    exact (Ordinals.Ordinal.max_eq_right (Ordinals.Ordinal.le_of_lt h)).symm
  · rw [Rank.max_of_not_lt h]
    exact (Ordinals.Ordinal.max_eq_left (Ordinals.Ordinal.not_lt.mp h)).symm

end WorldSig.closedWith

/-! ## The value of a finite rank, by instance search

The operations of the ordinals do not reduce at the transparency of instance search, so
`RankValue a n` computes the number `n` of a rank `a` built from numerals, `Rank.zero`,
`Rank.succ`, `+`, `max` and `Rank.max`, as a term of `Nat` that unification evaluates. -/

namespace WorldSig.closedWith

variable {G : GSig.{u + 1}} {N : Type (u + 1)} {n m : Nat}

/-- The rank `a` is the number `n`. -/
class RankValue (a : (closedWith G N).I) (n : outParam Nat) : Prop where
  eq : a = Ordinals.Ordinal.ofNat n

/-- The thunk `a` returns the numeral `n`. A numeral is read under a binder: instance search
indexes a numeral by its value, so it never tries an instance stated for `OfNat.ofNat n`. -/
class RankNumeral (a : Unit → (closedWith G N).I) (n : outParam Nat) : Prop where
  eq : a () = Ordinals.Ordinal.ofNat n

instance RankNumeral.ofNat (n : Nat) :
    RankNumeral (fun _ => (OfNat.ofNat n : (closedWith G N).I)) n :=
  ⟨rfl⟩

instance (priority := low) RankValue.numeral (a : (closedWith G N).I)
    [h : RankNumeral (fun _ => a) n] : RankValue a n :=
  ⟨h.eq⟩

instance RankValue.zero : RankValue (Rank.zero : (closedWith G N).I) 0 := ⟨rfl⟩

instance RankValue.succ (a : (closedWith G N).I) [h : RankValue a n] :
    RankValue (Rank.succ a) (n + 1) :=
  ⟨by rw [h.eq]; rfl⟩

instance RankValue.add (a b : (closedWith G N).I) [h : RankValue a n] [h' : RankValue b m] :
    RankValue (a + b) (n + m) :=
  ⟨by rw [h.eq, h'.eq]; exact (Ordinals.Ordinal.ofNat_add n m).symm⟩

/-- The maximum is computed as `n + (m - n)`, which reduces on numerals. -/
instance RankValue.max (a b : (closedWith G N).I) [h : RankValue a n] [h' : RankValue b m] :
    RankValue (max a b) (n + (m - n)) := by
  refine ⟨?_⟩
  rw [h.eq, h'.eq]
  by_cases hnm : n ≤ m
  · rw [Nat.add_sub_cancel' hnm]
    exact Ordinals.Ordinal.max_eq_right (Ordinals.Ordinal.ofNat_le_ofNat_iff.mpr hnm)
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hnm), Nat.add_zero]
    exact Ordinals.Ordinal.max_eq_left
      (Ordinals.Ordinal.ofNat_le_ofNat_iff.mpr (Nat.le_of_not_le hnm))

instance RankValue.rankMax (a b : (closedWith G N).I) [RankValue a n] [RankValue b m] :
    RankValue (Rank.max a b) (n + (m - n)) :=
  rank_max a b ▸ RankValue.max a b

theorem RankValue.le_iff {a b : (closedWith G N).I} [h : RankValue a n] [h' : RankValue b m] :
    a ≤ b ↔ n ≤ m := by
  rw [h.eq, h'.eq]
  exact Ordinals.Ordinal.ofNat_le_ofNat_iff

theorem RankValue.lt_iff {a b : (closedWith G N).I} [h : RankValue a n] [h' : RankValue b m] :
    a < b ↔ n < m := by
  rw [h.eq, h'.eq]
  exact Ordinals.Ordinal.ofNat_lt_ofNat_iff

theorem RankValue.eq_iff {a b : (closedWith G N).I} [h : RankValue a n] [h' : RankValue b m] :
    a = b ↔ n = m := by
  rw [h.eq, h'.eq]
  exact Ordinals.Ordinal.ofNat_inj

/-- Instance search computes a maximum of finite ranks as a numeral. -/
instance (priority := default + 1) rankEq_max (a b : (closedWith G N).I) [RankValue a n]
    [RankValue b m] : RankEq (Rank.max a b) (OfNat.ofNat (n + (m - n))) :=
  ⟨(RankValue.rankMax a b).eq⟩

end WorldSig.closedWith

section RankLe
open WorldSig.closedWith

/-- `a ≤ b` between finite ranks of a closed world with names, as a side condition found by
instance search (after the structural instances of `RankLe` fail): `n - m` reduces to `0` for
the numbers `n`, `m` of `a`, `b`. -/
instance (priority := low) RankLe.closedWith {G : GSig.{u + 1}} {N : Type (u + 1)} {n m : Nat}
    (a b : (WorldSig.closedWith G N).I) [RankValue a n] [RankValue b m] [h : RankEq (n - m) 0] :
    RankLe a b :=
  ⟨RankValue.le_iff.mpr (Nat.sub_eq_zero_iff_le.mp h.eq)⟩

end RankLe

end Lantana
