module

public import NoStepIndex.Model.Knowledge.Knowledge

/-! # Knowledge at a cut

What is known at a cut, a knowledge `u` (`docs/consistent-knowledge.md` §1.3): `knownAt u V` is
what is known for the validity `cutAt u V`, where knowledge is read below `u` and only what is
below `u` is valid. The cut accounts for every consistent knowledge: what is known at a cut is
consistent for `V` itself (`knownAt_consistent`), every consistent knowledge is known at itself,
so the consistent knowledges are exactly the values of `knownAt · V`
(`consistent_iff_exists_knownAt`), and at the cut `⊤` it is `known V` (`knownAt_top`).

## Main statements

`knownAt_consistent` -/

@[expose] public section

namespace NoStepIndex
namespace Lattice
open Std (le_refl le_trans le_antisymm)

variable {L : Type _} [CompleteLattice L]

/-- The validity `V` at the cut `u`. -/
def cutAt (u : L) (V : L → L) (y : L) : L := V (y ⊓ u) ⊓ u

/-- What is known for `V` at the cut `u`. -/
def knownAt (u : L) (V : L → L) : L := known (cutAt u V)

variable {V : L → L} {u x : L}

theorem knownAt_le : knownAt u V ≤ u := by
  have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_consistent
  exact le_trans h inf_le_right

/-- For any validity and any cut, what is known at the cut is consistent for the validity
itself. -/
theorem knownAt_consistent : Consistent V (knownAt u V) := by
  have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_consistent
  have h' : knownAt u V ≤ V (knownAt u V ⊓ u) := le_trans h inf_le_left
  rw [inf_of_le_left knownAt_le] at h'
  exact h'

theorem le_knownAt (hu : x ≤ u)
    (h : ∀ y, Generated (cutAt u V) y → x ≤ y → x ≤ V (y ⊓ u)) : x ≤ knownAt u V :=
  known_coind fun y hy hxy => le_inf (h y hy hxy) hu

theorem knownAt_self (h : Consistent V x) : knownAt x V = x := by
  apply le_antisymm knownAt_le
  refine le_knownAt (le_refl x) fun y _ hxy => ?_
  rw [inf_of_le_right hxy]
  exact h

theorem consistent_iff_exists_knownAt : Consistent V x ↔ ∃ u, knownAt u V = x :=
  ⟨fun h => ⟨x, knownAt_self h⟩, fun ⟨_, e⟩ => e ▸ knownAt_consistent⟩

theorem cutAt_top : cutAt (⊤ : L) V = V := by
  funext y
  change V (y ⊓ ⊤) ⊓ ⊤ = V y
  rw [inf_of_le_left (le_top y), inf_of_le_left (le_top (V y))]

theorem knownAt_top : knownAt (⊤ : L) V = known V := by
  unfold knownAt; rw [cutAt_top]

theorem knownAt_eq_apply (h : V (knownAt u V) ≤ knownAt u V) :
    knownAt u V = V (knownAt u V) :=
  le_antisymm knownAt_consistent h

end Lattice
end NoStepIndex

end
