module

public import NoStepIndex.ProgramLogic.Judgment.Judgment
public import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
public import NoStepIndex.Model.Regimes.BIMonotone

/-! # Stored judgments

A judgment that is kept in the state is a claim of a knowledge
(`NoStepIndex/Model/Knowledge/BIKnowledge.lean`). The claims are the configurations (a mask, an
expression, a postcondition), and a claim is valid at a knowledge `G` when its configuration
takes a step of the program into configurations that are claims of `G`: the validity is the step
of the judgment, `wpStep S d J`. The *stored judgment* is what is known for it,

    stored S d J  :=  known (wpStep S d J).

The step is monotone in the knowledge, so this is the regime in which what is known is exact
(`known_eq_gfp`): the stored judgment is the greatest fixed point of the step (`stored_eq_gfp`),
which is the judgment at the empty hypotheses (`stored_eq_pwp`, `stored_pwp`). So nothing is
proved twice: a stored judgment is used and established as a judgment is, and the statements
below are about `pwp` wherever that reads better.

In terms of knowledge at a cut (`docs/consistent-knowledge.md`, §1.3 and §2.2), the stored
judgment is what is known for the step in the open world (`stored_eq_knownAt`), and the total
judgment, a least fixed point of its step (`twp`,
`NoStepIndex/ProgramLogic/Judgment/Total/Judgment.lean`), is what is known for its step at the
least closed cut (`twp_eq_knownAt`): the two judgments are the two extreme cuts of their steps,
as the two interpretations of a block are (`NoStepIndex/Model/Combined/Block.lean`). The judgments
are defined in the core of the program logic, which does not import the regimes, and these are
theorems about them (the last section).

In the tower, a stored judgment over the cut at a rank fits at that rank, so an invariant of that
rank can hold it (`fits_storedAt`, `NoStepIndex/ProgramLogic/Combined/Stored.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

/-! ## The stored judgment is what is known for the step -/

section program

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _} [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}
  {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- **The stored judgment**: what is known for the step of the program. A claim is a
configuration; it is valid at a knowledge when it takes a step into claims of that knowledge. -/
def stored (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) :
    NSet Nm × Expr × (Val → PROP) → PROP :=
  known (wpStep S d J)

/-- The step is monotone, so what is known for it is exact: the greatest fixed point. -/
theorem stored_eq_gfp : stored (Expr := Expr) S d J = gfp (wpStep S d J) :=
  known_eq_gfp wpStep_mono

/-- A stored judgment is one step into stored judgments. -/
theorem stored_unfold (a : NSet Nm × Expr × (Val → PROP)) :
    stored S d J a ⊣⊢ wpStep S d J (stored S d J) a := by
  rw [stored_eq_gfp]
  exact gfp_unfold wpStep_mono a

/-- **Coinduction.** A family of configurations that steps into itself is stored. -/
theorem stored_coind {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, X a ⊢ wpStep S d J X a) (a : NSet Nm × Expr × (Val → PROP)) :
    X a ⊢ stored S d J a := by
  rw [stored_eq_gfp]
  exact gfp_coind h a

/-- **The stored judgment is the judgment.** Against a composable interface, it is the weakest
precondition at the empty hypotheses. -/
theorem stored_eq_pwp [BIAffine PROP] [J.Composable (State := State) (Obs := Obs)] :
    stored S d J (E, e, Φ) = pwp S d J ⊥ E e Φ :=
  congrFun (stored_eq_gfp.trans pwp_eq_gfp.symm) (E, e, Φ)

/-- A stored judgment is run as a judgment, against any interface. -/
theorem stored_pwp : stored S d J (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ := by
  rw [stored_eq_gfp, gfp_eq_lattice_gfp]
  exact Lattice.pi_le_iff_entails.1 (Lattice.gfp_le_gpaco wpStep_monotone) (E, e, Φ)

end program

end NoStepIndex

end

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _} [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

/-! ## The two judgments as knowledge at a cut -/

/-- The stored judgment is what is known for the step in the open world. -/
theorem stored_eq_knownAt : stored (Expr := Expr) S d J = knownAt ⊤ (wpStep S d J) :=
  knownAt_top.symm

/-- The total judgment is what is known for the step at the least closed cut. -/
theorem twp_eq_knownAt :
    (fun a : NSet Nm × Expr × (Val → PROP) => twp S d a.1 a.2.1 a.2.2) =
      knownAt (lfp (wpPre (Expr := Expr) S d)) (wpPre S d) :=
  (knownAt_lfp wpPre_mono).symm

end NoStepIndex

end
