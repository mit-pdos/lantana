/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Mask.FUpd
public import Lantana.BaseLogic.Ranks.Names

/-! # Closed worlds

`WorldSig.closedWith G N`, the world signature of the cameras `G` at the ranks `Ordinals.Ordinal`
with the names `N` at every rank (a name `n : N` is one of the world by coercion), and
`WorldSig.closed G`, the closed world with no names and the empty interpretation
`WorldSig.closed.invGS`. At their ranks: numerals, `+`, `max`, and `WorldSig.closedWith.RankValue`,
the number of a finite rank found by instance search, which computes a maximum of numerals
(`rankEq_max`) and compares finite ranks (`RankLe.closed`, `rank_decide`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

universe u v

/-! ## The world signatures -/

/-- The closed world signature of the cameras `G` with the names `N` at every rank, lifted to the
universe of the cameras: the ranks `Ordinals.Ordinal`, one universe below the cameras, and the
registry of invariants over the labels of the names. A `def`, so that the instances stated over
a world signature are found at it. -/
def WorldSig.closedWith (G : GSig.{max (u + 1) (v + 1)}) (N : Type v) :
    WorldSig.{max (u + 1) (v + 1)} where
  I := Ordinals.Ordinal.{max u v}
  G := G
  F := Over (fun _ => ULift.{max (u + 1) (v + 1)} N) RegF
  U := fun _ => ULift.{max (u + 1) (v + 1)} N

/-- The closed world signature of the cameras `G`: the closed world with no names. -/
abbrev WorldSig.closed (G : GSig.{u + 1}) : WorldSig.{u + 1} :=
  WorldSig.closedWith.{u, 0} G PEmpty

namespace WorldSig.closedWith

variable {G : GSig.{max (u + 1) (v + 1)}} {N : Type v} {r : (closedWith.{u, v} G N).I}

/-! ## The names -/

/-- The name `n`, at the rank `r`. -/
@[coe] def name (n : N) : (closedWith.{u, v} G N).NameAt r := ULift.up n

/-- The element of `N` that the name `u` is. -/
@[coe] def ofName (u : (closedWith.{u, v} G N).NameAt r) : N := ULift.down u

instance : CoeTail N ((closedWith.{u, v} G N).NameAt r) := ⟨name⟩

instance : CoeOut ((closedWith.{u, v} G N).NameAt r) N := ⟨ofName⟩

/-! ## The ranks

The numerals, `+` and `max` of the ordinals, at the rank order of a closed world. -/

instance (n : Nat) : OfNat (closedWith.{u, v} G N).I n := inferInstanceAs (OfNat Ordinals.Ordinal n)

instance : Add (closedWith.{u, v} G N).I := inferInstanceAs (Add Ordinals.Ordinal)

instance : Max (closedWith.{u, v} G N).I := inferInstanceAs (Max Ordinals.Ordinal)

theorem rank_max (a b : (closedWith.{u, v} G N).I) : Rank.max a b = max a b := by
  by_cases h : a < b
  · rw [Rank.max_of_lt h]
    exact (Ordinals.Ordinal.max_eq_right (Ordinals.Ordinal.le_of_lt h)).symm
  · rw [Rank.max_of_not_lt h]
    exact (Ordinals.Ordinal.max_eq_left (Ordinals.Ordinal.not_lt.mp h)).symm

end WorldSig.closedWith

/-! ## The interpretation of the closed world with no names -/

namespace WorldSig.closed

variable {G : GSig.{u + 1}}

/-- No names: the empty interpretation. -/
def interp : (r : (closed G).I) → (closed G).NameAt r → IProp (closed G) :=
  fun _ u => nomatch u.down

instance : Stratified (interp (G := G)) := ⟨fun _ u => nomatch u.down⟩

/-- The interpretation of the names: there are none. -/
instance invGS : InvGS (closed G) := ⟨interp⟩

end WorldSig.closed

/-! ## The value of a finite closed rank, by instance search

The operations of the ordinals do not reduce at the transparency of instance search, so
`RankValue a n` computes the number `n` of a rank `a` built from numerals, `Rank.zero`,
`Rank.succ`, `+`, `max` and `Rank.max`, as a term of `Nat` that unification evaluates. -/

namespace WorldSig.closedWith

variable {G : GSig.{max (u + 1) (v + 1)}} {N : Type v} {n m : Nat}

/-- The closed rank `a` is the number `n`. -/
class RankValue (a : (closedWith.{u, v} G N).I) (n : outParam Nat) : Prop where
  eq : a = Ordinals.Ordinal.ofNat n

/-- The thunk `a` returns the numeral `n`. A numeral is read under a binder: instance search
indexes a numeral by its value, so it never tries an instance stated for `OfNat.ofNat n`. -/
class RankNumeral (a : Unit → (closedWith.{u, v} G N).I) (n : outParam Nat) : Prop where
  eq : a () = Ordinals.Ordinal.ofNat n

instance RankNumeral.ofNat (n : Nat) :
    RankNumeral (fun _ => (OfNat.ofNat n : (closedWith.{u, v} G N).I)) n :=
  ⟨rfl⟩

instance (priority := low) RankValue.numeral (a : (closedWith.{u, v} G N).I)
    [h : RankNumeral (fun _ => a) n] : RankValue a n :=
  ⟨h.eq⟩

instance RankValue.zero : RankValue (Rank.zero : (closedWith.{u, v} G N).I) 0 := ⟨rfl⟩

instance RankValue.succ (a : (closedWith.{u, v} G N).I) [h : RankValue a n] :
    RankValue (Rank.succ a) (n + 1) :=
  ⟨by rw [h.eq]; rfl⟩

instance RankValue.add (a b : (closedWith.{u, v} G N).I) [h : RankValue a n] [h' : RankValue b m] :
    RankValue (a + b) (n + m) :=
  ⟨by rw [h.eq, h'.eq]; exact (Ordinals.Ordinal.ofNat_add n m).symm⟩

/-- The maximum is computed as `n + (m - n)`, which reduces on numerals. -/
instance RankValue.max (a b : (closedWith.{u, v} G N).I) [h : RankValue a n] [h' : RankValue b m] :
    RankValue (max a b) (n + (m - n)) := by
  refine ⟨?_⟩
  rw [h.eq, h'.eq]
  by_cases hnm : n ≤ m
  · rw [Nat.add_sub_cancel' hnm]
    exact Ordinals.Ordinal.max_eq_right (Ordinals.Ordinal.ofNat_le_ofNat_iff.mpr hnm)
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hnm), Nat.add_zero]
    exact Ordinals.Ordinal.max_eq_left
      (Ordinals.Ordinal.ofNat_le_ofNat_iff.mpr (Nat.le_of_not_le hnm))

instance RankValue.rankMax (a b : (closedWith.{u, v} G N).I) [RankValue a n] [RankValue b m] :
    RankValue (Rank.max a b) (n + (m - n)) :=
  rank_max a b ▸ RankValue.max a b

theorem RankValue.le_iff {a b : (closedWith.{u, v} G N).I} [h : RankValue a n]
    [h' : RankValue b m] : a ≤ b ↔ n ≤ m := by
  rw [h.eq, h'.eq]
  exact Ordinals.Ordinal.ofNat_le_ofNat_iff

theorem RankValue.lt_iff {a b : (closedWith.{u, v} G N).I} [h : RankValue a n]
    [h' : RankValue b m] : a < b ↔ n < m := by
  rw [h.eq, h'.eq]
  exact Ordinals.Ordinal.ofNat_lt_ofNat_iff

theorem RankValue.eq_iff {a b : (closedWith.{u, v} G N).I} [h : RankValue a n]
    [h' : RankValue b m] : a = b ↔ n = m := by
  rw [h.eq, h'.eq]
  exact Ordinals.Ordinal.ofNat_inj

/-- Instance search computes a maximum of finite ranks as a numeral. -/
instance (priority := default + 1) rankEq_max (a b : (closedWith.{u, v} G N).I) [RankValue a n]
    [RankValue b m] : RankEq (Rank.max a b) (OfNat.ofNat (n + (m - n))) :=
  ⟨(RankValue.rankMax a b).eq⟩

end WorldSig.closedWith

section RankLe
open WorldSig.closedWith

/-- `a ≤ b` between finite closed ranks, as a side condition found by instance search (after the
structural instances of `RankLe` fail): `n - m` reduces to `0` for the numbers `n`, `m` of `a`,
`b`. -/
instance (priority := low) RankLe.closed {G : GSig.{max (u + 1) (v + 1)}} {N : Type v}
    {n m : Nat} (a b : (WorldSig.closedWith.{u, v} G N).I) [RankValue a n] [RankValue b m]
    [h : RankEq (n - m) 0] : RankLe a b :=
  ⟨RankValue.le_iff.mpr (Nat.sub_eq_zero_iff_le.mp h.eq)⟩

end RankLe

/-- Decide a comparison of finite closed ranks: `≤`, `<` and `=` become comparisons of their
numbers (`WorldSig.closedWith.RankValue`), then `decide`. -/
macro "rank_decide" : tactic =>
  `(tactic| ((simp only [WorldSig.closedWith.RankValue.le_iff,
    WorldSig.closedWith.RankValue.lt_iff, WorldSig.closedWith.RankValue.eq_iff, ne_eq]) <;>
    decide))

end Lantana
