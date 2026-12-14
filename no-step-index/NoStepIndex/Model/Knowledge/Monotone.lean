import NoStepIndex.Model.Knowledge.Cut

/-! # Knowledge for a monotone validity

Consistent knowledge when the validity `V` is monotone, the case of an ordinary coinductive
definition (`docs/consistent-knowledge.md`, §1.2, Theorem 1(7), and §1.5, Proposition 5(1)).
What is known is the greatest fixed point (`known_generated_eq_gfp`). At a cut `u`, every
consistent knowledge below `u` is known (`le_knownAt_of_monotone`). At a closed cut (`V u ≤ u`)
what is known is an exact solution (`knownAt_eq_apply_of_monotone`) above the least fixed point
(`lfp_le_knownAt`), and at the least closed cut it is the least fixed point (`knownAt_lfp`). -/

namespace NoStepIndex
namespace Lattice

variable {L : Type _} [CompleteLattice L] {V : L → L} {u x : L}

/-- For a monotone validity, what is known is the greatest fixed point: it is consistent, and the
greatest fixed point is valid at every generated knowledge that contains it. -/
theorem known_generated_eq_gfp (hV : Monotone V) : known V = gfp V :=
  le_antisymm (gfp_coind known_consistent)
    (known_coind fun _ _ h => le_trans (gfp_unfold_le hV) (hV h))

/-- Coinduction below a cut: a consistent knowledge below the cut is known. -/
theorem le_knownAt_of_monotone (hV : Monotone V) (hx : Consistent V x) (hxu : x ≤ u) :
    x ≤ knownAt u V :=
  le_knownAt hxu fun _ _ hxy => le_trans hx (hV (le_inf hxy hxu))

/-- **A closed cut gives an exact solution.** -/
theorem knownAt_eq_apply_of_monotone (hV : Monotone V) (hu : V u ≤ u) :
    knownAt u V = V (knownAt u V) :=
  knownAt_eq_apply <| le_knownAt_of_monotone hV (hV knownAt_consistent)
    (le_trans (hV knownAt_le) hu)

/-- The least closed cut: the least fixed point. -/
theorem knownAt_lfp (hV : Monotone V) : knownAt (lfp V) V = lfp V :=
  knownAt_self (le_of_eq (lfp_unfold hV))

/-- The least fixed point is below what is known in every closed world. -/
theorem lfp_le_knownAt (hV : Monotone V) (hu : V u ≤ u) : lfp V ≤ knownAt u V :=
  lfp_ind (ge_of_eq (knownAt_eq_apply_of_monotone hV hu))

end Lattice
end NoStepIndex
