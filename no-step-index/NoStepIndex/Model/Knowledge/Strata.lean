module

public import NoStepIndex.Model.Knowledge.Robust

/-! # Knowledge along a well-founded order

The meaning of a specification in levels along a well-founded order, each level with its own
lattice of knowledges, whose validity and admissible knowledges read the knowledge of the levels
below. `knownStrat` takes, level by level, what is known among the admissible knowledges of the
level (`Model/Knowledge/Robust.lean`) at the knowledge already taken below: a level mentions the
levels below exactly and itself robustly. It is consistent at every level where it is admissible,
so always with the generated knowledges, and if no level mentions itself it is the only solution
of the recursion on the level. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

variable {I : Type _} {lt : I → I → Prop} {C : I → Type _} [∀ r, CompleteLattice (C r)]

/-- The knowledge along the well-founded order `lt`: at the level `r`, what is known among the
admissible knowledges `A r` for the validity `V r`, both read at the knowledge of the levels
below `r`. -/
noncomputable def knownStrat (hwf : WellFounded lt)
    (A : ∀ r, (∀ s, lt s r → C s) → C r → Prop)
    (V : ∀ r, (∀ s, lt s r → C s) → C r → C r) : ∀ r, C r :=
  hwf.fix fun r below => knownAmong (A r below) (V r below)

variable {hwf : WellFounded lt} {A : ∀ r, (∀ s, lt s r → C s) → C r → Prop}
  {V : ∀ r, (∀ s, lt s r → C s) → C r → C r}

theorem knownStrat_eq (r : I) :
    knownStrat hwf A V r =
      knownAmong (A r fun s _ => knownStrat hwf A V s) (V r fun s _ => knownStrat hwf A V s) :=
  hwf.fix_eq _ r

/-- The knowledge along a well-founded order is consistent at every level at which it is
admissible. -/
theorem knownStrat_consistent (r : I)
    (h : A r (fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r)) :
    Consistent (V r fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r) := by
  rw [knownStrat_eq r] at h ⊢
  exact knownAmong_consistent h

/-- With the generated knowledges admissible at every level, it is consistent at every level. -/
theorem knownStrat_generated_consistent (r : I) :
    Consistent (V r fun s _ => knownStrat hwf (fun r below => Generated (V r below)) V s)
      (knownStrat hwf (fun r below => Generated (V r below)) V r) :=
  knownStrat_consistent r (by rw [knownStrat_eq, knownAmong_generated]; exact generated_known)

/-- If no level reads its own knowledge, the knowledge along the order solves the recursion on
the level. -/
theorem knownStrat_eq_of_const {V₀ : ∀ r, (∀ s, lt s r → C s) → C r} (r : I) :
    knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r =
      V₀ r fun s _ => knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) s := by
  rw [knownStrat_eq, knownAmong_const]

/-- If no level reads its own knowledge, the knowledge along the order is the only solution of
the recursion on the level. -/
theorem eq_knownStrat_of_const {V₀ : ∀ r, (∀ s, lt s r → C s) → C r} {K : ∀ r, C r}
    (h : ∀ r, K r = V₀ r fun s _ => K s) (r : I) :
    K r = knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r := by
  induction r using hwf.induction with
  | _ r ih =>
    rw [h r, knownStrat_eq_of_const]
    exact congrArg (V₀ r) (funext fun s => funext fun hs => ih s hs)

end Lattice
end NoStepIndex

end
