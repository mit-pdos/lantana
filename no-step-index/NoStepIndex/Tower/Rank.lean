/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ordinals.Ordinal.Basic
public import Ordinals.Ordinal.Constructions

/-! # Rank orders

The ranks of the tower of worlds: a well-founded strict linear order with successors (`Rank`).
The order `≤` is part of the structure, so that a type with its own `≤` (`Nat`, the ordinals)
keeps it, with the law `a ≤ b ↔ a < b ∨ a = b`.

This file derives the order lemmas the tower uses (irreflexivity, transitivity of the mixed
forms, totality), a classical binary maximum `Rank.max` with its laws (including those that
simplify a maximum, `Rank.max_zero_left`, `Rank.max_self`, and on `Nat` `Rank.max_eq_nat_max`),
and gives the instances for `Nat`, for `ULift Nat` (with numerals and decidable comparisons, for
closed worlds in a higher universe) and for the ordinals `Ordinals.Ordinal` of any universe. -/

@[expose] public section

namespace NoStepIndex

universe u v

/-- A rank order: a well-founded strict linear order with a successor above every rank. The
order `≤` is the reflexive closure of `<` (`le_iff_lt_or_eq`). -/
class Rank (I : Type u) extends LT I, LE I where
  /-- The strict order is well-founded: recursion and induction on ranks. -/
  lt_wf : WellFounded (α := I) (· < ·)
  lt_trans {a b c : I} : a < b → b < c → a < c
  lt_trichotomy (a b : I) : a < b ∨ a = b ∨ b < a
  le_iff_lt_or_eq {a b : I} : a ≤ b ↔ a < b ∨ a = b
  /-- The least rank above the given one. -/
  succ : I → I
  lt_succ (a : I) : a < succ a
  succ_le_of_lt {a b : I} : a < b → succ a ≤ b
  /-- The least rank. -/
  zero : I
  zero_le (a : I) : zero ≤ a

namespace Rank

variable {I : Type u} [Rank I] {a b c : I}

/-- No rank is below itself. -/
theorem lt_irrefl (a : I) : ¬a < a := fun h =>
  (lt_wf.apply a).rec (motive := fun x _ => ¬x < x) (fun x _ ih hx => ih x hx hx) h

theorem ne_of_lt (h : a < b) : a ≠ b := fun e => lt_irrefl a (e ▸ h)

theorem lt_asymm (h : a < b) : ¬b < a := fun h' => lt_irrefl a (lt_trans h h')

theorem le_of_lt (h : a < b) : a ≤ b := le_iff_lt_or_eq.mpr (.inl h)

theorem le_of_eq (h : a = b) : a ≤ b := le_iff_lt_or_eq.mpr (.inr h)

theorem le_refl (a : I) : a ≤ a := le_of_eq rfl

theorem le_rfl : a ≤ a := le_refl a

theorem lt_or_eq_of_le (h : a ≤ b) : a < b ∨ a = b := le_iff_lt_or_eq.mp h

theorem lt_of_lt_of_le (h₁ : a < b) (h₂ : b ≤ c) : a < c :=
  (lt_or_eq_of_le h₂).elim (lt_trans h₁) (· ▸ h₁)

theorem lt_of_le_of_lt (h₁ : a ≤ b) (h₂ : b < c) : a < c :=
  (lt_or_eq_of_le h₁).elim (lt_trans · h₂) (· ▸ h₂)

theorem le_trans (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  (lt_or_eq_of_le h₁).elim (fun h => le_of_lt (lt_of_lt_of_le h h₂)) (· ▸ h₂)

theorem le_antisymm (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b :=
  (lt_or_eq_of_le h₁).elim (fun h => absurd (lt_of_lt_of_le h h₂) (lt_irrefl a)) id

theorem not_lt_of_le (h : a ≤ b) : ¬b < a := fun h' => lt_irrefl a (lt_of_le_of_lt h h')

theorem not_le_of_lt (h : a < b) : ¬b ≤ a := fun h' => not_lt_of_le h' h

theorem le_or_lt (a b : I) : a ≤ b ∨ b < a :=
  (lt_trichotomy a b).elim (fun h => .inl (le_of_lt h)) fun h =>
    h.elim (fun h => .inl (le_of_eq h)) .inr

theorem lt_or_le (a b : I) : a < b ∨ b ≤ a := (le_or_lt b a).symm

theorem le_total (a b : I) : a ≤ b ∨ b ≤ a := (le_or_lt a b).imp_right le_of_lt

theorem not_lt : ¬a < b ↔ b ≤ a := ⟨fun h => (lt_or_le a b).resolve_left h, not_lt_of_le⟩

theorem not_le : ¬a ≤ b ↔ b < a := ⟨fun h => (le_or_lt a b).resolve_left h, not_le_of_lt⟩

theorem le_succ (a : I) : a ≤ succ a := le_of_lt (lt_succ a)

theorem lt_succ_iff : a < succ b ↔ a ≤ b :=
  ⟨fun h => not_lt.mp fun h' => lt_irrefl a (lt_of_lt_of_le h (succ_le_of_lt h')),
   fun h => lt_of_le_of_lt h (lt_succ b)⟩

theorem succ_le_iff : succ a ≤ b ↔ a < b :=
  ⟨fun h => lt_of_lt_of_le (lt_succ a) h, succ_le_of_lt⟩

theorem succ_lt_succ_iff : succ a < succ b ↔ a < b := lt_succ_iff.trans succ_le_iff

theorem succ_le_succ_iff : succ a ≤ succ b ↔ a ≤ b := succ_le_iff.trans lt_succ_iff

/-! ## The binary maximum -/

open Classical in
/-- The larger of two ranks (classical). -/
noncomputable def max (a b : I) : I := if a < b then b else a

theorem max_of_lt (h : a < b) : Rank.max a b = b := ite_eq_left h

theorem max_of_not_lt (h : ¬a < b) : Rank.max a b = a := ite_eq_right h

theorem max_of_le (h : b ≤ a) : Rank.max a b = a := max_of_not_lt (not_lt_of_le h)

theorem le_max_left (a b : I) : a ≤ Rank.max a b := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact le_of_lt h
  · rw [max_of_not_lt h]; exact le_refl a

theorem le_max_right (a b : I) : b ≤ Rank.max a b := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact le_refl b
  · rw [max_of_not_lt h]; exact not_lt.mp h

/-- The maximum is one of its arguments. -/
theorem max_eq_or (a b : I) : Rank.max a b = a ∨ Rank.max a b = b := by
  by_cases h : a < b
  · exact .inr (max_of_lt h)
  · exact .inl (max_of_not_lt h)

theorem max_lt (ha : a < c) (hb : b < c) : Rank.max a b < c := by
  rcases max_eq_or a b with e | e <;> rw [e] <;> assumption

theorem max_le (ha : a ≤ c) (hb : b ≤ c) : Rank.max a b ≤ c := by
  rcases max_eq_or a b with e | e <;> rw [e] <;> assumption

theorem max_lt_iff : Rank.max a b < c ↔ a < c ∧ b < c :=
  ⟨fun h => ⟨lt_of_le_of_lt (le_max_left a b) h, lt_of_le_of_lt (le_max_right a b) h⟩,
    fun h => max_lt h.1 h.2⟩

theorem max_le_iff : Rank.max a b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  ⟨fun h => ⟨le_trans (le_max_left a b) h, le_trans (le_max_right a b) h⟩,
    fun h => max_le h.1 h.2⟩

theorem lt_max_iff : c < Rank.max a b ↔ c < a ∨ c < b := by
  refine ⟨fun h => ?_, fun h => h.elim (lt_of_lt_of_le · (le_max_left a b))
    (lt_of_lt_of_le · (le_max_right a b))⟩
  rcases max_eq_or a b with e | e <;> rw [e] at h
  · exact .inl h
  · exact .inr h

/-- The least rank is neutral on the left of a maximum. -/
theorem max_zero_left (a : I) : Rank.max Rank.zero a = a := by
  rcases lt_or_eq_of_le (zero_le a) with h | h
  · exact max_of_lt h
  · rw [← h]; exact max_of_le le_rfl

/-- The least rank is neutral on the right of a maximum. -/
theorem max_zero_right (a : I) : Rank.max a Rank.zero = a := max_of_le (zero_le a)

/-- The maximum is idempotent. -/
theorem max_self (a : I) : Rank.max a a = a := max_of_le le_rfl

/-- The successor commutes with the maximum. -/
theorem max_succ_succ (a b : I) : Rank.max (succ a) (succ b) = succ (Rank.max a b) := by
  by_cases h : a < b
  · rw [max_of_lt h, max_of_lt (succ_lt_succ_iff.mpr h)]
  · rw [max_of_not_lt h, max_of_not_lt (fun h' => h (succ_lt_succ_iff.mp h'))]

end Rank

/-! ## Instances -/

instance : Rank Nat where
  lt_wf := Nat.lt_wfRel.wf
  lt_trans := Nat.lt_trans
  lt_trichotomy := Nat.lt_trichotomy
  le_iff_lt_or_eq := Nat.le_iff_lt_or_eq
  succ := Nat.succ
  lt_succ := Nat.lt_succ_self
  succ_le_of_lt := Nat.succ_le_of_lt
  zero := 0
  zero_le := Nat.zero_le

namespace Rank

/-- On `Nat`, the maximum of ranks is the maximum of numbers. -/
theorem max_eq_nat_max (a b : Nat) : Rank.max a b = Nat.max a b := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact (Nat.max_eq_right (Nat.le_of_lt h)).symm
  · rw [max_of_not_lt h]; exact (Nat.max_eq_left (Nat.not_lt.mp h)).symm

end Rank

/-! ### Natural numbers in any universe -/

/-- The order of `Nat`, in the universe `u`: the rank order of closed worlds whose base is in
`Type u`. -/
instance : Rank (ULift.{u} Nat) where
  lt a b := a.down < b.down
  le a b := a.down ≤ b.down
  lt_wf := InvImage.wf ULift.down Nat.lt_wfRel.wf
  lt_trans := Nat.lt_trans
  lt_trichotomy a b := (Nat.lt_trichotomy a.down b.down).imp_right
    (Or.imp_left fun h => congrArg ULift.up h)
  le_iff_lt_or_eq := Nat.le_iff_lt_or_eq.trans
    (or_congr_right ⟨fun h => congrArg ULift.up h, congrArg ULift.down⟩)
  succ a := ⟨a.down + 1⟩
  lt_succ a := Nat.lt_succ_self a.down
  succ_le_of_lt := Nat.succ_le_of_lt
  zero := ⟨0⟩
  zero_le a := Nat.zero_le a.down

instance instOfNatULiftNat (n : Nat) : OfNat (ULift.{u} Nat) n := ⟨⟨n⟩⟩

instance instDecidableLtULiftNat (a b : ULift.{u} Nat) : Decidable (a < b) :=
  Nat.decLt a.down b.down

instance instDecidableLeULiftNat (a b : ULift.{u} Nat) : Decidable (a ≤ b) :=
  Nat.decLe a.down b.down

namespace Rank

/-- On `ULift Nat`, the maximum of ranks is the maximum of numbers. -/
theorem max_eq_ulift_nat_max (a b : ULift.{u} Nat) :
    Rank.max a b = ⟨Nat.max a.down b.down⟩ := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact congrArg ULift.up (Nat.max_eq_right (Nat.le_of_lt h)).symm
  · rw [max_of_not_lt h]; exact congrArg ULift.up (Nat.max_eq_left (Nat.not_lt.mp h)).symm

end Rank

instance : Rank Ordinals.Ordinal.{v} where
  lt_wf := Ordinals.Ordinal.lt_wf
  lt_trans := Ordinals.Ordinal.lt_trans
  lt_trichotomy := Ordinals.Ordinal.lt_trichotomy
  le_iff_lt_or_eq := Ordinals.Ordinal.le_iff_lt_or_eq
  succ := Ordinals.Ordinal.succ
  lt_succ := Ordinals.Ordinal.lt_succ
  succ_le_of_lt := Ordinals.Ordinal.succ_le_of_lt
  zero := 0
  zero_le := Ordinals.Ordinal.zero_le

end NoStepIndex
