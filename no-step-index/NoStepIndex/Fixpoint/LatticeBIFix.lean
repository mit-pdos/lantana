import NoStepIndex.Fixpoint.Lattice
import NoStepIndex.Fixpoint.BIFix

/-! # The lattice fixed points of families are those of the logic

On families of propositions `A → PROP`, the order of the complete lattice of
`NoStepIndex/Fixpoint/Lattice.lean` is pointwise entailment, external monotonicity (`Mono`) is
lattice monotonicity, and the lattice fixed points of a monotone operator are the fixed points of
`NoStepIndex/Fixpoint/BIFix.lean`. The two files are kept apart (and this one imports both) so
that a file that opens `Lattice` does not see two `gfp`s. -/

namespace NoStepIndex

/-! ## The lattice fixed points of families are those of the logic -/

section BIFix
variable {PROP : Type _} [Iris.BI PROP] {A : Type _} {F : (A → PROP) → (A → PROP)}

/-- External monotonicity of an operator on families is monotonicity for the lattice order. -/
theorem mono_iff_monotone : Mono F ↔ Lattice.Monotone F := .rfl

/-- The lattice greatest fixed point of an operator on families is the greatest fixed point of
the logic. -/
theorem lattice_gfp_eq_gfp (hF : Mono F) : Lattice.gfp F = gfp F :=
  Lattice.le_antisymm (fun a => gfp_coind (X := Lattice.gfp F) (Lattice.gfp_unfold_le hF) a)
    (Lattice.gfp_coind fun a => gfp_unfold_1 hF a)

/-- The lattice least fixed point of an operator on families is the least fixed point of the
logic. -/
theorem lattice_lfp_eq_lfp (hF : Mono F) : Lattice.lfp F = lfp F :=
  Lattice.le_antisymm (Lattice.lfp_ind fun a => lfp_fold hF a)
    (fun a => lfp_ind (X := Lattice.lfp F) (Lattice.lfp_fold hF) a)

end BIFix

end NoStepIndex
