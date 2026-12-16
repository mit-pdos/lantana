/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init

/-! # Levels

The order along which temporal evidence is certified (`Level`): a well-founded linear order
(`Std.IsLinearOrder`, whose lemmas `Std.le_refl`, `Std.lt_of_lt_of_le`, ... serve every level)
with a least element `Level.zero` and successors `Level.succ`, their lemmas, and a classical
binary maximum `Level.max`.
A level restricts no resource; the ranks of a tower are one order of levels. -/

@[expose] public noncomputable section

namespace Lantana

universe u

/-- An order of levels: a well-founded strict linear order with a least element and a successor
above every level. The order laws are those of `Std.IsLinearOrder`, with `<` the strict part of
`≤` (`Std.LawfulOrderLT`), as for the ranks of a tower. -/
class Level (L : Type u) extends LT L, LE L, Std.IsLinearOrder L, Std.LawfulOrderLT L where
  /-- The strict order is well-founded: recursion and induction on levels. -/
  lt_wf : WellFounded (α := L) (· < ·)
  /-- The least level above the given one. -/
  succ : L → L
  lt_succ (a : L) : a < succ a
  succ_le_of_lt {a b : L} : a < b → succ a ≤ b
  /-- The least level. -/
  zero : L
  zero_le (a : L) : zero ≤ a

namespace Level

variable {L : Type u} [Level L] {a b c : L}

theorem le_succ (a : L) : a ≤ succ a := Std.le_of_lt (lt_succ a)

theorem lt_succ_iff : a < succ b ↔ a ≤ b :=
  ⟨fun h => Std.not_lt.mp fun h' => Std.lt_irrefl (Std.lt_of_lt_of_le h (succ_le_of_lt h')),
   fun h => Std.lt_of_le_of_lt h (lt_succ b)⟩

theorem succ_le_iff : succ a ≤ b ↔ a < b :=
  ⟨fun h => Std.lt_of_lt_of_le (lt_succ a) h, succ_le_of_lt⟩

theorem succ_lt_succ_iff : succ a < succ b ↔ a < b := lt_succ_iff.trans succ_le_iff

theorem succ_le_succ_iff : succ a ≤ succ b ↔ a ≤ b := succ_le_iff.trans lt_succ_iff

/-! ## The binary maximum -/

open Classical in
/-- The larger of two levels (classical). -/
noncomputable def max (a b : L) : L := if a < b then b else a

theorem max_of_lt (h : a < b) : Level.max a b = b := ite_eq_left h

theorem max_of_not_lt (h : ¬a < b) : Level.max a b = a := ite_eq_right h

theorem max_of_le (h : b ≤ a) : Level.max a b = a := max_of_not_lt (Std.not_lt.mpr h)

theorem le_max_left (a b : L) : a ≤ Level.max a b := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact Std.le_of_lt h
  · rw [max_of_not_lt h]; exact Std.le_refl a

theorem le_max_right (a b : L) : b ≤ Level.max a b := by
  by_cases h : a < b
  · rw [max_of_lt h]; exact Std.le_refl b
  · rw [max_of_not_lt h]; exact Std.not_lt.mp h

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
  rcases Std.le_iff_lt_or_eq.mp (zero_le a) with h | h
  · exact max_of_lt h
  · rw [← h]; exact max_of_le (Std.le_refl _)

/-- The least level is neutral on the right of a maximum. -/
theorem max_zero_right (a : L) : Level.max a Level.zero = a := max_of_le (zero_le a)

end Level

end Lantana

end
