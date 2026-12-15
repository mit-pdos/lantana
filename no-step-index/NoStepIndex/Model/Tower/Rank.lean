module

public import Ordinals.Ordinal.Basic
public import Ordinals.Ordinal.Constructions

/-! # Rank orders

The ranks of the tower: a well-founded linear order with a maximum, a successor above every rank
and a least rank (`Rank`), on the order classes of core Lean, so that core's order lemmas apply
and `Nat` and the ordinals keep their own order. The laws of the successor and of the least rank,
and the instances for `Nat` and `Ordinals.Ordinal`. -/

@[expose] public noncomputable section

namespace NoStepIndex

universe u v

/-- A rank order: a well-founded linear order with a maximum, a successor above every rank and a
least rank. -/
class Rank (I : Type u) extends LT I, LE I, Max I, Std.IsLinearOrder I, Std.LawfulOrderLT I,
    Std.LawfulOrderMax I where
  /-- The strict order is well-founded: recursion and induction on ranks. -/
  lt_wf : WellFounded (α := I) (· < ·)
  /-- The least rank above the given one. -/
  succ : I → I
  lt_succ (a : I) : a < succ a
  succ_le_of_lt {a b : I} : a < b → succ a ≤ b
  /-- The least rank. -/
  zero : I
  zero_le (a : I) : zero ≤ a

namespace Rank

variable {I : Type u} [Rank I] {a b : I}

theorem le_succ (a : I) : a ≤ succ a := Std.le_of_lt (lt_succ a)

theorem lt_succ_iff : a < succ b ↔ a ≤ b :=
  ⟨fun h => Std.not_lt.mp fun h' => Std.lt_irrefl (Std.lt_of_lt_of_le h (succ_le_of_lt h')),
   fun h => Std.lt_of_le_of_lt h (lt_succ b)⟩

theorem succ_le_iff : succ a ≤ b ↔ a < b :=
  ⟨fun h => Std.lt_of_lt_of_le (lt_succ a) h, succ_le_of_lt⟩

theorem succ_le_succ_iff : succ a ≤ succ b ↔ a ≤ b := succ_le_iff.trans lt_succ_iff

theorem max_zero_left (a : I) : max zero a = a :=
  Std.le_antisymm (Std.max_le_iff.2 ⟨zero_le a, Std.le_refl a⟩) Std.right_le_max

theorem max_zero_right (a : I) : max a zero = a :=
  Std.le_antisymm (Std.max_le_iff.2 ⟨Std.le_refl a, zero_le a⟩) Std.left_le_max

end Rank

/-! ## Instances -/

instance : Rank Nat where
  lt_wf := Nat.lt_wfRel.wf
  succ := Nat.succ
  lt_succ := Nat.lt_succ_self
  succ_le_of_lt := Nat.succ_le_of_lt
  zero := 0
  zero_le := Nat.zero_le

instance : Rank Ordinals.Ordinal.{v} where
  lt_wf := Ordinals.Ordinal.lt_wf
  succ := Ordinals.Ordinal.succ
  lt_succ := Ordinals.Ordinal.lt_succ
  succ_le_of_lt := Ordinals.Ordinal.succ_le_of_lt
  zero := 0
  zero_le := Ordinals.Ordinal.zero_le

end NoStepIndex

end
