/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Tower.RankLe
public import Ordinals.Ordinal.Arith

/-! # The ranks of a world: the ordinals

The ranks of every world are the ordinals, with their numerals, `+` and `max`; the operations of
the rank order are these (`Rank.zero_eq_zero`, `Rank.succ_eq_add_one`, `Rank.max_eq_max`).
`RankValue a n`, the number of a finite rank, and `RankOffset a b n`, a rank `b` followed by `n`
successors, are found by instance search: they compute a maximum of numerals
(`RankEq.max_numeral`), compare ranks (`RankLe.offset`) and decide comparisons (`rank_decide`).
The instances of `RankEq` and `RankLe` read `0`, `a + 1` and `max a b` as `Rank.zero`,
`Rank.succ a` and `Rank.max a b`. -/

@[expose] public noncomputable section

namespace Lantana

open NoStepIndex Ordinals

universe u

/-! ## The operations of the rank order -/

namespace Rank

/-- The least rank is `0`. -/
@[simp] theorem zero_eq_zero : (Rank.zero : Ordinal.{u}) = 0 := rfl

/-- The successor of a rank is `a + 1`. -/
@[simp] theorem succ_eq_add_one (a : Ordinal.{u}) : Rank.succ a = a + 1 :=
  (Ordinal.add_one_eq_succ a).symm

/-- The maximum of two ranks is their maximum as ordinals. -/
@[simp] theorem max_eq_max (a b : Ordinal.{u}) : Rank.max a b = Max.max a b := by
  by_cases h : a < b
  · rw [NoStepIndex.Rank.max_of_lt h]
    exact (Ordinal.max_eq_right (Ordinal.le_of_lt h)).symm
  · rw [NoStepIndex.Rank.max_of_not_lt h]
    exact (Ordinal.max_eq_left (Ordinal.not_lt.mp h)).symm

end Rank

/-! ## The value of a finite rank, by instance search

The operations of the ordinals do not reduce at the transparency of instance search, so
`RankValue a n` computes the number `n` of a rank `a` built from numerals, `Rank.zero`,
`Rank.succ`, `+`, `max` and `Rank.max`, as a term of `Nat` that unification evaluates. -/

variable {n m : Nat}

/-- The finite rank `a` is the number `n`. -/
class RankValue (a : Ordinal.{u}) (n : outParam Nat) : Prop where
  eq : a = Ordinal.ofNat n

/-- The thunk `a` returns the numeral `n`. A numeral is read under a binder: instance search
indexes a numeral by its value, so it never tries an instance stated for `OfNat.ofNat n`. -/
class RankNumeral (a : Unit → Ordinal.{u}) (n : outParam Nat) : Prop where
  eq : a () = Ordinal.ofNat n

instance RankNumeral.ofNat (n : Nat) :
    RankNumeral (fun _ => (OfNat.ofNat n : Ordinal.{u})) n :=
  ⟨rfl⟩

instance (priority := low) RankValue.numeral (a : Ordinal.{u})
    [h : RankNumeral (fun _ => a) n] : RankValue a n :=
  ⟨h.eq⟩

instance RankValue.zero : RankValue (Rank.zero : Ordinal.{u}) 0 := ⟨rfl⟩

instance RankValue.succ (a : Ordinal.{u}) [h : RankValue a n] :
    RankValue (Rank.succ a) (n + 1) :=
  ⟨by rw [h.eq]; rfl⟩

instance RankValue.add (a b : Ordinal.{u}) [h : RankValue a n] [h' : RankValue b m] :
    RankValue (a + b) (n + m) :=
  ⟨by rw [h.eq, h'.eq]; exact (Ordinal.ofNat_add n m).symm⟩

/-- The maximum is computed as `n + (m - n)`, which reduces on numerals. -/
instance RankValue.max (a b : Ordinal.{u}) [h : RankValue a n] [h' : RankValue b m] :
    RankValue (Max.max a b) (n + (m - n)) := by
  refine ⟨?_⟩
  rw [h.eq, h'.eq]
  by_cases hnm : n ≤ m
  · rw [Nat.add_sub_cancel' hnm]
    exact Ordinal.max_eq_right (Ordinal.ofNat_le_ofNat_iff.mpr hnm)
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hnm), Nat.add_zero]
    exact Ordinal.max_eq_left (Ordinal.ofNat_le_ofNat_iff.mpr (Nat.le_of_not_le hnm))

instance RankValue.rankMax (a b : Ordinal.{u}) [RankValue a n] [RankValue b m] :
    RankValue (Rank.max a b) (n + (m - n)) :=
  Rank.max_eq_max a b ▸ RankValue.max a b

theorem RankValue.le_iff {a b : Ordinal.{u}} [h : RankValue a n] [h' : RankValue b m] :
    a ≤ b ↔ n ≤ m := by
  rw [h.eq, h'.eq]
  exact Ordinal.ofNat_le_ofNat_iff

theorem RankValue.lt_iff {a b : Ordinal.{u}} [h : RankValue a n] [h' : RankValue b m] :
    a < b ↔ n < m := by
  rw [h.eq, h'.eq]
  exact Ordinal.ofNat_lt_ofNat_iff

theorem RankValue.eq_iff {a b : Ordinal.{u}} [h : RankValue a n] [h' : RankValue b m] :
    a = b ↔ n = m := by
  rw [h.eq, h'.eq]
  exact Ordinal.ofNat_inj

/-- Instance search computes a maximum of finite ranks as a numeral. -/
instance (priority := default + 1) RankEq.max_numeral (a b : Ordinal.{u}) [RankValue a n]
    [RankValue b m] : RankEq (Rank.max a b) (OfNat.ofNat (n + (m - n))) :=
  ⟨(RankValue.rankMax a b).eq⟩

/-! ## A rank above another, by instance search

`RankOffset a b n` reads the rank `a` as the rank `b` followed by `n` successors, written
`Rank.succ`, `+ 1` or `+ k` for a finite rank `k`; a finite rank is `0` followed by its number,
and a rank of no such form is itself followed by none. -/

/-- The rank `a` is the rank `b` followed by `n` successors. -/
class RankOffset (a : Ordinal.{u}) (b : outParam Ordinal.{u}) (n : outParam Nat) : Prop where
  eq : a = b + Ordinal.ofNat n

instance (priority := high) RankOffset.ofValue (a : Ordinal.{u}) [h : RankValue a n] :
    RankOffset a 0 n :=
  ⟨by rw [h.eq, Ordinal.zero_add]⟩

instance RankOffset.succ {a b : Ordinal.{u}} [h : RankOffset a b n] :
    RankOffset (Rank.succ a) b (n + 1) :=
  ⟨by rw [h.eq]; exact (Ordinal.add_succ b (Ordinal.ofNat n)).symm⟩

instance RankOffset.add {a b c : Ordinal.{u}} [h : RankOffset a b n] [h' : RankValue c m] :
    RankOffset (a + c) b (n + m) :=
  ⟨by rw [h.eq, h'.eq, Ordinal.add_assoc, Ordinal.ofNat_add]⟩

instance (priority := low) RankOffset.refl (a : Ordinal.{u}) : RankOffset a a 0 :=
  ⟨(Ordinal.add_zero a).symm⟩

theorem RankOffset.le_iff {a b c : Ordinal.{u}} [h : RankOffset a b n] [h' : RankOffset c b m] :
    a ≤ c ↔ n ≤ m := by
  rw [h.eq, h'.eq, Ordinal.add_le_add_iff_left]
  exact Ordinal.ofNat_le_ofNat_iff

theorem RankOffset.lt_iff {a b c : Ordinal.{u}} [h : RankOffset a b n] [h' : RankOffset c b m] :
    a < c ↔ n < m := by
  rw [h.eq, h'.eq, Ordinal.add_lt_add_iff_left]
  exact Ordinal.ofNat_lt_ofNat_iff

theorem RankOffset.eq_iff {a b c : Ordinal.{u}} [h : RankOffset a b n] [h' : RankOffset c b m] :
    a = c ↔ n = m := by
  rw [h.eq, h'.eq]
  exact ⟨fun e => Ordinal.ofNat_inj.mp (Ordinal.add_left_cancel b e), fun e => e ▸ rfl⟩

/-! ## The instances of `RankEq` and `RankLe` at `0`, `a + 1` and `max a b` -/

namespace RankEq

instance (priority := high) max_zero_left_ordinal (a : Ordinal.{u}) :
    RankEq (Rank.max 0 a) a :=
  ⟨NoStepIndex.Rank.max_zero_left a⟩

instance (priority := high) max_zero_right_ordinal (a : Ordinal.{u}) :
    RankEq (Rank.max a 0) a :=
  ⟨NoStepIndex.Rank.max_zero_right a⟩

instance (priority := high) max_add_one_left (a : Ordinal.{u}) :
    RankEq (Rank.max (a + 1) a) (a + 1) :=
  ⟨by
    rw [← Rank.succ_eq_add_one]
    exact NoStepIndex.Rank.max_of_le (NoStepIndex.Rank.le_succ a)⟩

instance (priority := high) max_add_one_right (a : Ordinal.{u}) :
    RankEq (Rank.max a (a + 1)) (a + 1) :=
  ⟨by
    rw [← Rank.succ_eq_add_one]
    exact NoStepIndex.Rank.max_of_lt (NoStepIndex.Rank.lt_succ a)⟩

end RankEq

namespace RankLe

instance zero_ordinal (b : Ordinal.{u}) : RankLe (0 : Ordinal.{u}) b := ⟨Ordinal.zero_le b⟩

instance max_left_ordinal {a b c : Ordinal.{u}} [h₁ : RankLe a c] [h₂ : RankLe b c] :
    RankLe (Max.max a b) c :=
  ⟨Ordinal.max_le_iff.mpr ⟨h₁.le, h₂.le⟩⟩

instance (priority := low) le_max_left_ordinal {a b c : Ordinal.{u}} [h : RankLe a b] :
    RankLe a (Max.max b c) :=
  ⟨Ordinal.le_trans h.le (Ordinal.le_max_left b c)⟩

instance (priority := low) le_max_right_ordinal {a b c : Ordinal.{u}} [h : RankLe a c] :
    RankLe a (Max.max b c) :=
  ⟨Ordinal.le_trans h.le (Ordinal.le_max_right b c)⟩

/-- `a ≤ c` for a rank `a` that is `b` followed by `n` successors and a rank `c` that is `d`
followed by `m`, from `b ≤ d` and `n ≤ m`, as a side condition found by instance search (after
the structural instances fail): `n - m` reduces to `0`. -/
instance (priority := low) offset {a b c d : Ordinal.{u}} [h : RankOffset a b n]
    [h' : RankOffset c d m] [e : RankEq (n - m) 0] [hbd : RankLe b d] : RankLe a c :=
  ⟨by
    rw [h.eq, h'.eq]
    exact Ordinal.add_le_add hbd.le
      (Ordinal.ofNat_le_ofNat_iff.mpr (Nat.sub_eq_zero_iff_le.mp e.eq))⟩

end RankLe

/-- Decide a comparison of ranks: `≤`, `<` and `=` between finite ranks
(`RankValue`) or between ranks above a common rank (`RankOffset`) become comparisons of
their numbers, then `decide`. -/
macro "rank_decide" : tactic =>
  `(tactic| ((simp only [RankValue.le_iff, RankValue.lt_iff, RankValue.eq_iff,
    RankOffset.le_iff, RankOffset.lt_iff, RankOffset.eq_iff, ne_eq]) <;> decide))

end Lantana
