module

public import NoStepIndex.Model.Knowledge.Robust

/-! # Knowledge along a well-founded order

The meaning of a specification in strata along a well-founded order, each stratum with its own
lattice of knowledges, whose validity and admissible knowledges read the knowledge of the strata
below. `knownStrat` takes, stratum by stratum, what is known among the admissible knowledges of
the stratum (`Model/Knowledge/Robust.lean`) at the knowledge already taken below: a stratum
mentions the strata below exactly and itself robustly. It is consistent at every stratum where it
is admissible, so always with the generated knowledges, and if no stratum mentions itself it is
the only solution of the recursion on the strata. No theorem of the core rests on it; the example
`Examples/Model/Knowledge/Strata.lean` instantiates it. -/

@[expose] public section

namespace NoStepIndex
namespace Lattice

variable {I : Type _} {lt : I → I → Prop} {L : I → Type _} [∀ r, CompleteLattice (L r)]

/-- The knowledge along the well-founded order `lt`: at the stratum `r`, what is known among the
admissible knowledges `A r` for the validity `V r`, both read at the knowledge of the strata
below `r`. -/
noncomputable def knownStrat (hwf : WellFounded lt)
    (A : ∀ r, (∀ s, lt s r → L s) → L r → Prop)
    (V : ∀ r, (∀ s, lt s r → L s) → L r → L r) : ∀ r, L r :=
  hwf.fix fun r below => knownAmong (A r below) (V r below)

variable {hwf : WellFounded lt} {A : ∀ r, (∀ s, lt s r → L s) → L r → Prop}
  {V : ∀ r, (∀ s, lt s r → L s) → L r → L r}

theorem knownStrat_eq (r : I) :
    knownStrat hwf A V r =
      knownAmong (A r fun s _ => knownStrat hwf A V s) (V r fun s _ => knownStrat hwf A V s) :=
  hwf.fix_eq _ r

/-- The knowledge along a well-founded order is consistent at every stratum at which it is
admissible. -/
theorem knownStrat_consistent (r : I)
    (h : A r (fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r)) :
    Consistent (V r fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r) := by
  rw [knownStrat_eq r] at h ⊢
  exact knownAmong_consistent h

/-- With the generated knowledges admissible at every stratum, it is consistent at every
stratum. -/
theorem knownStrat_generated_consistent (r : I) :
    Consistent (V r fun s _ => knownStrat hwf (fun r below => Generated (V r below)) V s)
      (knownStrat hwf (fun r below => Generated (V r below)) V r) :=
  knownStrat_consistent r (by rw [knownStrat_eq, knownAmong_generated]; exact generated_known)

/-- If no stratum reads its own knowledge, the knowledge along the order solves the recursion
on the strata. -/
theorem knownStrat_eq_of_const {V₀ : ∀ r, (∀ s, lt s r → L s) → L r} (r : I) :
    knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r =
      V₀ r fun s _ => knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) s := by
  rw [knownStrat_eq, knownAmong_const]

/-- If no stratum reads its own knowledge, the knowledge along the order is the only solution of
the recursion on the strata. -/
theorem eq_knownStrat_of_const {V₀ : ∀ r, (∀ s, lt s r → L s) → L r} {G : ∀ r, L r}
    (h : ∀ r, G r = V₀ r fun s _ => G s) (r : I) :
    G r = knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r := by
  induction r using hwf.induction with
  | _ r ih =>
    rw [h r, knownStrat_eq_of_const]
    exact congrArg (V₀ r) (funext fun s => funext fun hs => ih s hs)

end Lattice
end NoStepIndex

end
