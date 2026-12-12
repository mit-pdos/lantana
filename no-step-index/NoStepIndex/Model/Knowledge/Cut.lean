module

public import NoStepIndex.Model.Knowledge.Knowledge

/-! # Knowledge at a cut

The one construction of the theory of self-reference (`docs/consistent-knowledge.md`, §1.3). For
a validity `V` with no law and a knowledge `u`, the *cut*, `knownAt u V` is what is known
(`known`, `NoStepIndex/Model/Knowledge/Knowledge.lean`) for the validity `cutAt u V` of the world
closed at `u`: knowledge is read below `u`, and only what is below `u` is valid. It is below the
cut (`knownAt_le`) and consistent for `V` itself (`knownAt_consistent`); a knowledge below the cut
is known there if it is valid at every generated knowledge of the closed world that contains it,
read below the cut (`le_knownAt`, by `known_coind`); every consistent knowledge is what is known
in the world closed at itself (`knownAt_self`, `consistent_iff_exists_knownAt`); the open world
is `known V` (`knownAt_top`); and what is known at a cut solves `x = V x` as soon as its validity
is below it (`knownAt_eq_apply`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

variable {L : Type _} [CompleteLattice L]

/-- The validity `V` in the world closed at `u`. -/
def cutAt (u : L) (V : L → L) (y : L) : L := V (y ⊓ u) ⊓ u

/-- What is known for `V` in the world closed at `u`. -/
def knownAt (u : L) (V : L → L) : L := known (cutAt u V)

variable {V : L → L} {u x : L}

theorem inf_eq_left' {a b : L} (h : a ≤ b) : a ⊓ b = a :=
  le_antisymm inf_le_left (le_inf (le_refl a) h)

theorem inf_eq_right' {a b : L} (h : b ≤ a) : a ⊓ b = b :=
  le_antisymm inf_le_right (le_inf h (le_refl b))

/-- What is known in the world closed at `u` is below `u`. -/
theorem knownAt_le : knownAt u V ≤ u := by
  have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_consistent
  exact le_trans h inf_le_right

/-- **Existence.** For any validity and any cut, what is known in the closed world is
consistent for the validity itself. -/
theorem knownAt_consistent : Consistent V (knownAt u V) := by
  have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_consistent
  have h' : knownAt u V ≤ V (knownAt u V ⊓ u) := le_trans h inf_le_left
  rw [inf_eq_left' knownAt_le] at h'
  exact h'

/-- **Introduction.** A knowledge below the cut is known in the closed world if it is valid,
read below the cut, at every generated knowledge of the closed world that contains it. -/
theorem le_knownAt (hu : x ≤ u)
    (h : ∀ y, Generated (cutAt u V) y → x ≤ y → x ≤ V (y ⊓ u)) : x ≤ knownAt u V :=
  known_coind fun y hy hxy => le_inf (h y hy hxy) hu

/-- **Completeness.** Every consistent knowledge is what is known in the world closed at
itself. -/
theorem knownAt_self (h : Consistent V x) : knownAt x V = x := by
  apply le_antisymm knownAt_le
  refine le_knownAt (le_refl x) fun y _ hxy => ?_
  rw [inf_eq_right' hxy]
  exact h

/-- The consistent knowledges are exactly the values of `knownAt · V`. -/
theorem consistent_iff_exists_knownAt : Consistent V x ↔ ∃ u, knownAt u V = x :=
  ⟨fun h => ⟨x, knownAt_self h⟩, fun ⟨_, e⟩ => e ▸ knownAt_consistent⟩

/-- The open world: the cut at `⊤` changes nothing. -/
theorem cutAt_top : cutAt (⊤ : L) V = V := by
  funext y
  change V (y ⊓ ⊤) ⊓ ⊤ = V y
  rw [inf_eq_left' (le_top y), inf_eq_left' (le_top (V y))]

/-- What is known is what is known in the open world. -/
theorem knownAt_top : knownAt (⊤ : L) V = known V := by
  unfold knownAt; rw [cutAt_top]

/-- **Exactness.** What is known in a closed world solves `x = V x` as soon as its validity
is below it. -/
theorem knownAt_eq_apply (h : V (knownAt u V) ≤ knownAt u V) :
    knownAt u V = V (knownAt u V) :=
  le_antisymm knownAt_consistent h

end Lattice
end NoStepIndex

end
