module

public import NoStepIndex.ProgramLogic.Coinduction.Simulation
public import NoStepIndex.Model.Knowledge.Knowledge

/-! # The closing theorem for a consistent knowledge

The closing theorem of the program logic (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`,
`NoStepIndex/ProgramLogic/Coinduction/Simulation.lean`: simulation at the identity) in the form it
has for a knowledge with a validity (`Lattice.Consistent.sound`): the judgment relative to a
consistent knowledge whose licence law holds is a plain judgment
(`docs/consistent-knowledge.md`, §1.7, Theorem 8). Consistent knowledge
(`NoStepIndex/Model/Knowledge/Knowledge.lean`) is in the model, which has no step; this is the one
thing that a step adds to it, the guard, and it is in the core of the program logic. The model's
own closing is a measure (`Lattice.le_of_le_measured`, `NoStepIndex/Model/Regimes/Measure.lean`).
The claims of `NoStepIndex/ProgramLogic/Knowledge/Claims.lean` are closed by it
(`Claims.Consistent.pwp_close`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

section
variable {L P : Type _} [CompleteLattice L] [CompleteLattice P]

/-- **A consistent knowledge is sound.** For a knowledge `x` let `St x` be the step of the
judgment relative to `x` (the plain step and the moves that `x` licenses), `St₀ x` the plain
step, `clo x` their closure, and `val x w` the knowledge of the claims whose bodies take a plain
step into the family `w`; the validity is `val y` at the judgment relative to `y`. The *licence
law* says that if every claim of `x` takes a plain step into the relative judgment, then one
step of the relative judgment from itself is a plain judgment under every guarded hypothesis
that contains the relative judgment. Then the relative judgment of a consistent `x` is a plain
judgment, and every claim of `x` takes a plain step into the plain judgment. (In the program
logic the licence law of a knowledge of claims is `Claims.Consistent.wpStep_iface`, and the
conclusion is `Claims.Consistent.pwp_close`, an instance of this theorem.) -/
theorem Consistent.sound {St St₀ clo : L → P → P} {val : L → P → L} {x : L}
    (hSt : Monotone (St x)) (hSt₀ : Monotone (St₀ x)) (hclo : Monotone (clo x))
    (hval : Monotone (val x))
    (hlic : x ≤ val x (gpaco (St x) (clo x) ⊥ ⊥) → ∀ g, gpaco (St x) (clo x) ⊥ ⊥ ≤ g →
      St x (gpaco (St x) (clo x) ⊥ ⊥) ≤ gpaco (St₀ x) (clo x) ⊥ g)
    (hx : Consistent (fun y => val y (gpaco (St y) (clo y) ⊥ ⊥)) x) :
    gpaco (St x) (clo x) ⊥ ⊥ ≤ gpaco (St₀ x) (clo x) ⊥ ⊥ ∧
      x ≤ val x (gpaco (St₀ x) (clo x) ⊥ ⊥) :=
  have h := gpaco_bot_le_gpaco_bot_of_apply_le hSt hSt₀ hclo (hlic hx)
  ⟨h, le_trans hx (hval h)⟩

end

end Lattice
end NoStepIndex

end
