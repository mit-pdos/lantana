import NoStepIndex.Model.Knowledge.Cut

/-! # Knowledge for a measured validity

A well-founded order on the claims is the closing that the model has: it lets a proof of a
claim use the claims below it of the knowledge that it is proved against, with no step
(`docs/consistent-knowledge.md`, §1.6, Theorem 5).

* `guard φ x`, the element `x` under a hypothesis `φ` of the meta-logic: `x` if `φ` holds, and
  `⊤` otherwise (`guard_le`, `le_guard`). It fits where `x` fits (`fits_guard`,
  `ProgramLogic/Combined/AtLevel.lean`).
* The *measured* validity of a judgment `T` (`measured`) holds of a claim when its judgment
  holds under the guard that the claims below it entail theirs. A knowledge that is consistent
  for it entails the judgment (`le_of_le_measured`: induction on the order, no law of `T`), and
  so does what is known for it at any cut (`knownAt_measured_le`).

In the program logic it takes the place of the guard for a judgment that is a least fixed point:
the claims of total correctness use it (`ProgramLogic/Knowledge/ClaimsTotal.lean`). -/

namespace NoStepIndex
namespace Lattice

/-! ## A hypothesis of the meta-logic -/

section Guard
variable {M : Type _} [CompleteLattice M]

/-- `x` under the hypothesis `φ`: `x` if `φ` holds, and `⊤` otherwise. -/
def guard (φ : Prop) (x : M) : M := sInf fun z => φ ∧ z = x

theorem guard_le {φ : Prop} (h : φ) (x : M) : guard φ x ≤ x := sInf_le ⟨h, rfl⟩

theorem le_guard {φ : Prop} {x z : M} (h : φ → z ≤ x) : z ≤ guard φ x :=
  le_sInf fun _ ⟨hφ, e⟩ => e ▸ h hφ

end Guard

/-! ## The measured validity -/

section Measure
variable {C M : Type _} [CompleteLattice M]

/-- The *measured* validity for a judgment `T` (the judgment `T y c` of the claim `c` in the
world of the knowledge `y`) and an order on the claims: the claim `c` is valid at `y` when its
judgment holds under the hypothesis that the claims of `y` below `c` entail theirs. -/
def measured (lt : C → C → Prop) (T : (C → M) → C → M) (y : C → M) (c : C) : M :=
  guard (∀ c', lt c' c → y c' ≤ T y c') (T y c)

/-- Inductive closing: along a well-founded order, a knowledge that is consistent for the
measured validity entails the judgment. No law of `T` is used. -/
theorem le_of_le_measured {lt : C → C → Prop} (hwf : WellFounded lt) {T : (C → M) → C → M}
    {y : C → M} (h : Consistent (measured lt T) y) : y ≤ T y := fun c => by
  induction c using hwf.induction with
  | _ c ih => exact le_trans (h c) (guard_le ih _)

variable {lt : C → C → Prop} {T : (C → M) → C → M} {u : C → M}

/-- What is known for the measured validity, at any cut, entails the judgment itself: a claim
may use the claims below it. -/
theorem knownAt_measured_le (hwf : WellFounded lt) :
    knownAt u (measured lt T) ≤ T (knownAt u (measured lt T)) :=
  le_of_le_measured hwf knownAt_consistent

end Measure

end Lattice
end NoStepIndex
