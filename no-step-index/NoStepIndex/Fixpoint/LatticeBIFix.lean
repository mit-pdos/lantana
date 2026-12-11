import NoStepIndex.Fixpoint.BIFix

/-! # The lattice fixed points of families, with the monotonicity hypothesis

The fixed points of `NoStepIndex/Fixpoint/BIFix.lean` are the lattice fixed points of the
families of propositions for every operator (`lfp_eq_lattice_lfp`, `gfp_eq_lattice_gfp`, in
`BIFix.lean`). The forms below, with a monotonicity hypothesis they do not use, are kept for
their callers. -/

namespace NoStepIndex

section BIFix
variable {PROP : Type _} [Iris.BI PROP] {A : Type _} {F : (A → PROP) → (A → PROP)}

/-- The lattice greatest fixed point of an operator on families is the greatest fixed point of
the logic (`gfp_eq_lattice_gfp`; the hypothesis is not used). -/
theorem lattice_gfp_eq_gfp (_hF : Mono F) : Lattice.gfp F = gfp F := (gfp_eq_lattice_gfp F).symm

/-- The lattice least fixed point of an operator on families is the least fixed point of the
logic (`lfp_eq_lattice_lfp`; the hypothesis is not used). -/
theorem lattice_lfp_eq_lfp (_hF : Mono F) : Lattice.lfp F = lfp F := (lfp_eq_lattice_lfp F).symm

end BIFix

end NoStepIndex
