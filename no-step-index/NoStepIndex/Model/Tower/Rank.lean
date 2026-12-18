module

/-! # Rank orders

The ranks of the tower: a well-founded linear order with binary maxima, a successor above every rank
and a least rank (`Rank`), on the order classes of core Lean, so that core's order lemmas apply and
an instance keeps its own order. The laws of the successor and of the least rank, and the laws of
maxima that core lacks (`max_lt`, `max_succ_succ`). The model is stated at every rank order; the
ordinals are the instance at which the program logic is stated (`Model/Inv/Ordinals.lean`), and the
examples add the naturals (`Examples/Model/Ranks/Naturals.lean`). -/

@[expose] public section

namespace NoStepIndex

universe u

/-- A rank order: a well-founded linear order with binary maxima, a successor above every rank and
a least rank. -/
class Rank (I : Type u) extends LT I, LE I, Max I, Std.IsLinearOrder I, Std.LawfulOrderLT I,
    Std.LawfulOrderMax I where
  /-- The strict order is well-founded: recursion and induction on ranks. -/
  lt_wf : WellFounded (α := I) (· < ·)
  /-- The least rank above the given one. -/
  succ : I → I
  lt_succ (r : I) : r < succ r
  succ_le_of_lt {r s : I} : r < s → succ r ≤ s
  /-- The least rank. -/
  zero : I
  zero_le (r : I) : zero ≤ r

namespace Rank

variable {I : Type u} [Rank I] {r s t : I}

theorem le_succ (r : I) : r ≤ succ r := Std.le_of_lt (lt_succ r)

theorem lt_succ_iff : r < succ s ↔ r ≤ s :=
  ⟨fun h => Std.not_lt.mp fun h' => Std.lt_irrefl (Std.lt_of_lt_of_le h (succ_le_of_lt h')),
   fun h => Std.lt_of_le_of_lt h (lt_succ s)⟩

theorem succ_le_iff : succ r ≤ s ↔ r < s :=
  ⟨fun h => Std.lt_of_lt_of_le (lt_succ r) h, succ_le_of_lt⟩

theorem succ_le_succ_iff : succ r ≤ succ s ↔ r ≤ s := succ_le_iff.trans lt_succ_iff

theorem max_zero_left (r : I) : max zero r = r :=
  Std.le_antisymm (Std.max_le_iff.2 ⟨zero_le r, Std.le_refl r⟩) Std.right_le_max

theorem max_zero_right (r : I) : max r zero = r :=
  Std.le_antisymm (Std.max_le_iff.2 ⟨Std.le_refl r, zero_le r⟩) Std.left_le_max

theorem max_lt (hr : r < t) (hs : s < t) : max r s < t :=
  Std.max_eq_or.elim (fun e => by rwa [e]) (fun e => by rwa [e])

theorem max_succ_succ (r s : I) : max (succ r) (succ s) = succ (max r s) := by
  by_cases h : s ≤ r
  · rw [Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ h,
      Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ (succ_le_succ_iff.2 h)]
  · rw [Std.LawfulOrderLeftLeaningMax.max_eq_right _ _ h,
      Std.LawfulOrderLeftLeaningMax.max_eq_right _ _ (mt succ_le_succ_iff.1 h)]

end Rank

end NoStepIndex

end
