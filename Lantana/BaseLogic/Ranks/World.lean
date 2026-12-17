/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Logic
public import Lantana.BaseLogic.Ranks.Floor
public import Lantana.Prelude.Level
public import Lantana.Prelude.OrdinalLevel
public import NoStepIndex.Model.InvTower.Registry
public import NoStepIndex.Model.Tower.HasRank
public import NoStepIndex.Model.Tower.Rank
public import Ordinals.Ordinal.Arith

/-! # The worlds of the tower

A world signature `GF` fixes the cameras of the first-order ghost state, the ghost state at the
ranks with the registry of invariants among its components, and the labels of the registry, with
a native label for every raw predicate. Its ranks `GF.I` are the ordinals, one universe below the
cameras, and `IProp GF` is the type of propositions of the tower of worlds at that signature. The
ranks are the package's (`Rank`, `HasRank`, `Fits`, `RankEq`, `RankLe`), exported here with some
lemmas of their namespaces; instance search computes the finite ranks, and the ranks are also
levels (`Level.ofRank`). See `docs/program-logic.md`, §2.2. -/

@[expose] public noncomputable section

/-! ## The ranks of a world: the ordinals

The rank order on the ordinals, with their numerals, `+` and `max`; instance search computes
the number of a finite rank (`RankValue`) and a rank above another (`RankOffset`). -/

namespace Lantana

open NoStepIndex Ordinals

universe u

/-! ### The operations of the rank order -/

namespace Rank

/-- The least rank is `0`. -/
@[simp] theorem zero_eq_zero : (Rank.zero : Ordinal.{u}) = 0 := rfl

/-- The successor of a rank is `a + 1`. -/
@[simp] theorem succ_eq_add_one (a : Ordinal.{u}) : Rank.succ a = a + 1 :=
  (Ordinal.add_one_eq_succ a).symm

/-- The maximum of two ranks is their maximum as ordinals. -/
@[simp] theorem max_eq_max (a b : Ordinal.{u}) : max a b = Max.max a b := rfl

end Rank

/-! ### The value of a finite rank, by instance search

The operations of the ordinals do not reduce at the transparency of instance search, so
`RankValue a n` computes the number `n` of a rank `a` built from numerals, `Rank.zero`,
`Rank.succ`, `+` and `max`, as a term of `Nat` that unification evaluates. -/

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
    [RankValue b m] : RankEq (max a b) (OfNat.ofNat (n + (m - n))) :=
  ⟨(RankValue.max a b).eq⟩

/-! ### A rank above another, by instance search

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

/-! ### The instances of `RankEq` and `RankLe` at `0`, `a + 1` and `max a b` -/

namespace RankEq

instance (priority := high) max_zero_left_ordinal (a : Ordinal.{u}) :
    RankEq (max 0 a) a :=
  ⟨NoStepIndex.Rank.max_zero_left a⟩

instance (priority := high) max_zero_right_ordinal (a : Ordinal.{u}) :
    RankEq (max a 0) a :=
  ⟨NoStepIndex.Rank.max_zero_right a⟩

instance (priority := high) max_add_one_left (a : Ordinal.{u}) :
    RankEq (max (a + 1) a) (a + 1) :=
  ⟨by
    rw [← Rank.succ_eq_add_one]
    exact (NoStepIndex.RankEq.max_succ_left a).eq⟩

instance (priority := high) max_add_one_right (a : Ordinal.{u}) :
    RankEq (max a (a + 1)) (a + 1) :=
  ⟨by
    rw [← Rank.succ_eq_add_one]
    exact (NoStepIndex.RankEq.max_succ_right a).eq⟩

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

/-! ## World signatures and their propositions

The floor `floor s P` is the package's; `FitsBelow` and the proof-mode instances of the floor
are in `Lantana/BaseLogic/Ranks/Floor.lean`. -/

namespace Lantana
open Iris NoStepIndex

universe u v

/-- A world signature: the cameras of the first-order ghost state, the ghost state at the ranks,
the labels, with a native label for every raw predicate, and the registry of invariants in the
ghost state. Its ranks are the ordinals `Ordinals.Ordinal.{u}` (`WorldSig.I`), and the rest is
one universe above them. -/
structure WorldSig where
  /-- The cameras of the first-order ghost state, in the base of the tower. -/
  G : Ghost.GSig.{u + 1}
  /-- The ghost state at each rank, over the propositions of lower rank. -/
  F : Type (u + 1) → Type (u + 1)
  [ucmra : ∀ X, UCMRA (F X)]
  /-- The labels, over the raw predicates of a rank. -/
  U : Type (u + 1) → Type (u + 1)
  /-- A native label for every raw predicate. -/
  [nativeLabel : NativeLabel U]
  /-- The registry of invariants, over the labels `U`, is a component of the ghost state. -/
  [invIn : InvIn F U]

attribute [instance] WorldSig.ucmra WorldSig.nativeLabel WorldSig.invIn

/-- The ranks of a world: the ordinals. -/
abbrev WorldSig.I (_GF : WorldSig.{u}) : Type (u + 1) := Ordinals.Ordinal.{u}

/-- The propositions at a world signature. -/
abbrev IProp (GF : WorldSig.{u}) : Type (u + 1) :=
  NoStepIndex.IProp GF.I (Ghost.GRes GF.G) GF.F

/-- The camera `A` is in the first-order ghost state of `GF`. -/
abbrev ElemG (GF : WorldSig.{u}) (A : Type v) [ORA A] :=
  Ghost.ElemG GF.G A

/-- The propositions that fit at the rank `r`. The world comes first, so that a numeral `r` is
elaborated at its rank order. -/
abbrev IPropAt (GF : WorldSig.{u}) (r : GF.I) : Type (u + 1) := {P : IProp GF // Fits r P}

/-! ### The vocabulary of ranks

The order lemmas of `Rank` that the package leaves to core are stated here. -/

export NoStepIndex (Rank HasRank Fits RankEq RankLe)

namespace ElemG

export Ghost.ElemG (ofEq ofLift ofEqLift)

end ElemG

namespace Rank

export NoStepIndex.Rank (lt_wf succ lt_succ succ_le_of_lt zero zero_le le_succ lt_succ_iff
  succ_le_iff succ_le_succ_iff max_zero_left max_zero_right)

export Std (le_refl)

variable {I : Type _} [NoStepIndex.Rank I] {a b c : I}

theorem le_rfl : a ≤ a := Std.le_refl a

theorem lt_or_eq_of_le (h : a ≤ b) : a < b ∨ a = b := Std.le_iff_lt_or_eq.mp h

theorem lt_of_le_of_lt (h₁ : a ≤ b) (h₂ : b < c) : a < c := Std.lt_of_le_of_lt h₁ h₂

theorem succ_lt_succ_iff : succ a < succ b ↔ a < b := lt_succ_iff.trans succ_le_iff

theorem max_of_lt (h : a < b) : max a b = b :=
  Std.LawfulOrderLeftLeaningMax.max_eq_right _ _ (Std.not_le.2 h)

theorem max_of_le (h : b ≤ a) : max a b = a := Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ h

theorem le_max_left (a b : I) : a ≤ max a b := Std.left_le_max

theorem le_max_right (a b : I) : b ≤ max a b := Std.right_le_max

theorem max_lt (ha : a < c) (hb : b < c) : max a b < c :=
  (Std.max_eq_or (a := a) (b := b)).elim (fun e => by rw [e]; exact ha)
    (fun e => by rw [e]; exact hb)

theorem max_succ_succ (a b : I) : max (succ a) (succ b) = succ (max a b) := by
  rcases Std.le_total (a := a) (b := b) with h | h
  · rcases lt_or_eq_of_le h with h | rfl
    · rw [max_of_lt h, max_of_lt (succ_lt_succ_iff.mpr h)]
    · rw [Std.max_self, Std.max_self]
  · rw [max_of_le h, max_of_le (succ_le_succ_iff.mpr h)]

end Rank

namespace HasRank

export NoStepIndex.HasRank (fits fits_of_le mono of_eq lift_repr_of_le fits_max)

end HasRank

namespace RankEq

/-- The maximum of two ranks in order is the greater one. -/
instance max_of_rankLe_right {I : Type _} [NoStepIndex.Rank I] {a b : I} [h : RankLe a b] :
    RankEq (max a b) b :=
  ⟨(Rank.lt_or_eq_of_le h.le).elim Rank.max_of_lt fun e => by rw [e, Std.max_self]⟩

/-- The maximum of two ranks in order is the greater one. -/
instance max_of_rankLe_left {I : Type _} [NoStepIndex.Rank I] {a b : I} [h : RankLe b a] :
    RankEq (max a b) a :=
  ⟨Rank.max_of_le h.le⟩

/-- A maximum of successors is the successor of the maximum: a proposition of rank one beside an
invariant has the invariant's rank. Below `RankEq.max_numeral`, which computes numerals. -/
instance max_succ_succ {I : Type _} [NoStepIndex.Rank I] {a b c : I} [h : RankEq (max a b) c] :
    RankEq (max (Rank.succ a) (Rank.succ b)) (Rank.succ c) :=
  ⟨by rw [Rank.max_succ_succ, h.eq]⟩

end RankEq

namespace RankLe

export NoStepIndex.RankLe (le)

end RankLe

end Lantana

/-! ## The labels of a world -/

namespace Lantana
open Iris NoStepIndex

universe u

namespace WorldSig

variable (GF : WorldSig.{u})

/-- The labels of rank `r`: the family of labels of the world over the raw predicates of rank
`r`. -/
abbrev LabelAt (r : GF.I) : Type (u + 1) := GF.U (Carrier (GRes GF.G) GF.F r)

/-- The labels of the world: a rank, and a label of that rank. -/
abbrev Labels : Type (u + 1) := Label GF.I (GRes GF.G) GF.F GF.U

/-- The label `u` of rank `r`. -/
abbrev label (r : GF.I) (u : GF.LabelAt r) : GF.Labels := ⟨r, u⟩

end WorldSig

end Lantana

/-! ## Ranks as levels

At the ordinals, `Level.ofRank` is the instance `Ordinal.instLevel` up to the unfolding of
instances. -/

namespace Lantana

open NoStepIndex

universe u

/-- The ranks of a tower, ordered as levels. -/
instance Level.ofRank {I : Type u} [Rank I] : Level I where
  lt_wf := Rank.lt_wf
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
