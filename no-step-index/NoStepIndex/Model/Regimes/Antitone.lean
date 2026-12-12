module

public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.Robust

/-! # Knowledge for an antitone validity

Consistent knowledge, robust knowledge (`NoStepIndex/Model/Knowledge/Robust.lean`) and knowledge
at a cut (`NoStepIndex/Model/Knowledge/Cut.lean`) when the validity `V` is antitone: negative
self-reference. In the open world what is known is only what is valid at every knowledge, `V ⊤`
(`known_generated_of_antitone`); with every knowledge admissible the robust form is constant
(`robust_of_antitone`), and what is known among all knowledges is `V ⊤` too
(`knownAmong_of_antitone`). At a cut `u` what is known is what passes the cut, within the cut
(`knownAt_of_antitone`). At the cut of what passes a set of tests it is what passes the tests
when that is consistent (`knownAt_tests`), and an exact solution when the tests pass themselves
(`knownAt_tests_eq_apply`). An anchored fixed point of
`NoStepIndex/Model/Contracts/Antitone.lean` is what is known at the cut of what passes its tests
(`Lattice.anchored_iff_knownAt`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

section
variable {L : Type _} [CompleteLattice L] {A A' : L → Prop} {V V' : L → L} {x y z : L}

/-- For an antitone validity the robust form is constant. -/
theorem robust_of_antitone (hV : Antitone V) (x : L) : robust (fun _ => True) V x = V ⊤ :=
  le_antisymm (robust_le_apply trivial (le_top x)) (le_robust fun y _ _ => hV (le_top y))

/-- Negative self-reference: for an antitone validity what is known among all knowledges is
what is valid at every knowledge. -/
theorem knownAmong_of_antitone (hV : Antitone V) : knownAmong (fun _ => True) V = V ⊤ := by
  rw [knownAmong,
    show robust (fun _ => True) V = fun _ => V ⊤ from funext (robust_of_antitone hV)]
  exact gfp_const _

end

end Lattice
end NoStepIndex

namespace NoStepIndex
namespace Lattice

variable {L : Type _} [CompleteLattice L] {V C : L → L} {u x t : L}

/-- What is known in the open world, for an antitone validity: what is valid at every
knowledge. -/
theorem known_generated_of_antitone (hV : Antitone V) : known V = V ⊤ :=
  le_antisymm (Generated.known_le_apply generated_top) (le_known fun y _ => hV (le_top y))

theorem cutAt_antitone (hV : Antitone V) : Antitone (cutAt u V) := fun _ _ h =>
  le_inf (le_trans inf_le_left (hV (le_inf (le_trans inf_le_left h) inf_le_right)))
    inf_le_right

/-- What is known in the world closed at `u` is what passes `u`, within `u`. -/
theorem knownAt_of_antitone (hV : Antitone V) : knownAt u V = V u ⊓ u := by
  unfold knownAt
  rw [known_generated_of_antitone (cutAt_antitone hV)]
  change V (⊤ ⊓ u) ⊓ u = V u ⊓ u
  rw [inf_eq_right' (le_top u)]

/-- A consistent knowledge that contains the tests passes the tests. -/
theorem Consistent.le_apply_of_antitone (hV : Antitone V) (hx : Consistent V x) (ht : t ≤ x) :
    x ≤ V t :=
  le_trans hx (hV ht)

/-- The cut at what passes the tests: if that is consistent, it is what is known there. -/
theorem knownAt_tests (hC : Antitone C) (hc : Consistent C (C t)) : knownAt (C t) C = C t := by
  rw [knownAt_of_antitone hC]
  exact inf_eq_right' hc

/-- **Tests that pass themselves give an exact solution.** -/
theorem knownAt_tests_eq_apply (hC : Antitone C) (ht : t ≤ C t) (hc : Consistent C (C t)) :
    knownAt (C t) C = C (knownAt (C t) C) :=
  knownAt_eq_apply (by rw [knownAt_tests hC hc]; exact hC ht)

end Lattice
end NoStepIndex

end
