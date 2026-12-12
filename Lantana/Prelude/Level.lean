/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init

/-! # Levels

The order along which temporal evidence is certified (`Level`): a well-founded strict linear
order with a least element `Level.zero` and successors `Level.succ`, whose `≤` is part of the
structure (`le_iff_lt_or_eq`), with the order lemmas and a classical binary maximum `Level.max`.
A level restricts no resource; the ranks of a tower are one order of levels. -/

@[expose] public noncomputable section

namespace Lantana

universe u

/-- An order of levels: a well-founded strict linear order with a least element and a successor
above every level. The order `≤` is the reflexive closure of `<` (`le_iff_lt_or_eq`). -/
class Level (L : Type u) extends LT L, LE L where
  /-- The strict order is well-founded: recursion and induction on levels. -/
  lt_wf : WellFounded (α := L) (· < ·)
  lt_trans {a b c : L} : a < b → b < c → a < c
  lt_trichotomy (a b : L) : a < b ∨ a = b ∨ b < a
  le_iff_lt_or_eq {a b : L} : a ≤ b ↔ a < b ∨ a = b
  /-- The least level above the given one. -/
  succ : L → L
  lt_succ (a : L) : a < succ a
  succ_le_of_lt {a b : L} : a < b → succ a ≤ b
  /-- The least level. -/
  zero : L
  zero_le (a : L) : zero ≤ a

namespace Level

variable {L : Type u} [Level L] {a b c : L}

theorem lt_irrefl (a : L) : ¬a < a := fun h =>
  (lt_wf.apply a).rec (motive := fun x _ => ¬x < x) (fun x _ ih hx => ih x hx hx) h

theorem ne_of_lt (h : a < b) : a ≠ b := fun e => lt_irrefl a (e ▸ h)

theorem lt_asymm (h : a < b) : ¬b < a := fun h' => lt_irrefl a (lt_trans h h')

theorem le_of_lt (h : a < b) : a ≤ b := le_iff_lt_or_eq.mpr (.inl h)

theorem le_of_eq (h : a = b) : a ≤ b := le_iff_lt_or_eq.mpr (.inr h)

theorem le_refl (a : L) : a ≤ a := le_of_eq rfl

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

theorem le_or_lt (a b : L) : a ≤ b ∨ b < a :=
  (lt_trichotomy a b).elim (fun h => .inl (le_of_lt h)) fun h =>
    h.elim (fun h => .inl (le_of_eq h)) .inr

theorem lt_or_le (a b : L) : a < b ∨ b ≤ a := (le_or_lt b a).symm

theorem le_total (a b : L) : a ≤ b ∨ b ≤ a := (le_or_lt a b).imp_right le_of_lt

theorem not_lt : ¬a < b ↔ b ≤ a := ⟨fun h => (lt_or_le a b).resolve_left h, not_lt_of_le⟩

theorem not_le : ¬a ≤ b ↔ b < a := ⟨fun h => (le_or_lt a b).resolve_left h, not_le_of_lt⟩

theorem le_succ (a : L) : a ≤ succ a := le_of_lt (lt_succ a)

theorem lt_succ_iff : a < succ b ↔ a ≤ b :=
  ⟨fun h => not_lt.mp fun h' => lt_irrefl a (lt_of_lt_of_le h (succ_le_of_lt h')),
   fun h => lt_of_le_of_lt h (lt_succ b)⟩

theorem succ_le_iff : succ a ≤ b ↔ a < b :=
  ⟨fun h => lt_of_lt_of_le (lt_succ a) h, succ_le_of_lt⟩

theorem succ_lt_succ_iff : succ a < succ b ↔ a < b := lt_succ_iff.trans succ_le_iff

theorem succ_le_succ_iff : succ a ≤ succ b ↔ a ≤ b := succ_le_iff.trans lt_succ_iff

/-! ## The binary maximum -/

open Classical in
/-- The larger of two levels (classical). -/
noncomputable def max (a b : L) : L := if a < b then b else a

theorem max_of_lt (h : a < b) : Level.max a b = b := ite_eq_left h

theorem max_of_not_lt (h : ¬a < b) : Level.max a b = a := ite_eq_right h

theorem max_of_le (h : b ≤ a) : Level.max a b = a := max_of_not_lt (not_lt_of_le h)

theorem le_max_left (a b : L) : a ≤ Level.max a b := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact le_of_lt h
  · rw [max_of_not_lt h]; exact le_refl a

theorem le_max_right (a b : L) : b ≤ Level.max a b := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact le_refl b
  · rw [max_of_not_lt h]; exact not_lt.mp h

/-- The maximum is one of its arguments. -/
theorem max_eq_or (a b : L) : Level.max a b = a ∨ Level.max a b = b := by
  by_cases h : a < b
  · exact .inr (max_of_lt h)
  · exact .inl (max_of_not_lt h)

theorem max_lt (ha : a < c) (hb : b < c) : Level.max a b < c := by
  rcases max_eq_or a b with e | e <;> rw [e] <;> assumption

theorem max_le (ha : a ≤ c) (hb : b ≤ c) : Level.max a b ≤ c := by
  rcases max_eq_or a b with e | e <;> rw [e] <;> assumption

/-- The least level is neutral on the left of a maximum. -/
theorem max_zero_left (a : L) : Level.max Level.zero a = a := by
  rcases lt_or_eq_of_le (zero_le a) with h | h
  · exact max_of_lt h
  · rw [← h]; exact max_of_le le_rfl

/-- The least level is neutral on the right of a maximum. -/
theorem max_zero_right (a : L) : Level.max a Level.zero = a := max_of_le (zero_le a)

end Level

end Lantana

end
