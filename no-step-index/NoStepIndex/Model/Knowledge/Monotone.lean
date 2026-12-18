module

public import NoStepIndex.Model.Knowledge.Cut

/-! # Knowledge for a monotone validity

Consistent knowledge when the validity `V` is monotone, the case of an ordinary coinductive
definition (`docs/consistent-knowledge.md` §1.2 and §1.5): what is known is the greatest fixed
point (`known_generated_eq_gfp`), and at the least closed cut it is the least fixed point
(`knownAt_lfp`). No theorem of the core rests on it. -/

@[expose] public section

namespace NoStepIndex
namespace Lattice
open Std (le_trans le_antisymm le_of_eq)

variable {L : Type _} [CompleteLattice L] {V : L → L} {u x : L}

theorem known_generated_eq_gfp (hV : Monotone V) : known V = gfp V :=
  le_antisymm (gfp_coind known_consistent)
    (known_coind fun _ _ h => le_trans (gfp_unfold_le hV) (hV h))

theorem le_knownAt_of_monotone (hV : Monotone V) (hx : Consistent V x) (hxu : x ≤ u) :
    x ≤ knownAt u V :=
  le_knownAt hxu fun _ _ hxy => le_trans hx (hV (le_inf hxy hxu))

theorem knownAt_eq_apply_of_monotone (hV : Monotone V) (hu : V u ≤ u) :
    knownAt u V = V (knownAt u V) :=
  knownAt_eq_apply <| le_knownAt_of_monotone hV (hV knownAt_consistent)
    (le_trans (hV knownAt_le) hu)

theorem knownAt_lfp (hV : Monotone V) : knownAt (lfp V) V = lfp V :=
  knownAt_self (le_of_eq (lfp_unfold hV))

theorem lfp_le_knownAt (hV : Monotone V) (hu : V u ≤ u) : lfp V ≤ knownAt u V :=
  lfp_ind (le_of_eq (knownAt_eq_apply_of_monotone hV hu).symm)

end Lattice
end NoStepIndex

end
