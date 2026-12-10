import NoStepIndex.Tower.Heap

/-! # A tactic for the storage test

`fits_tac` proves a goal `Fits r P` for a proposition `P` built from atoms by the connectives of
the logic: it splits `∗`, `-∗`, `∧`, `∨`, `→`, `∃`, `∀`, `□` and `<pers>` by their closure lemmas
(`Fits.sep`, `Fits.wand`, ...) and closes the atoms with `fits_atom`. Goals it cannot split or
close are left to the caller, typically `Fits r (X a)` for a family `X` given by a hypothesis.

`fits_atom` knows the atoms that fit at every rank: pure facts and `emp` (`fits_pure`,
`fits_emp`), and the heap's points-to assertions (whole or fractional), interpretation and
further ghost state (`fits_pointsTo`, `fits_pointsToFrac`, `fits_heapInterp`, `fits_ownG`). It is
extensible: a file that defines a new kind of atom adds a case for it with a `macro_rules` for
`fits_atom`, and every later use of `fits_tac` tries it (the cases are tried in turn until one
succeeds). -/

namespace NoStepIndex

/-- Close a goal `Fits r P` for an atom `P` that fits at every rank. Extended by `macro_rules`. -/
syntax "fits_atom" : tactic

macro_rules | `(tactic| fits_atom) => `(tactic| exact fits_pure _ _)
macro_rules | `(tactic| fits_atom) => `(tactic| exact fits_emp _)
macro_rules | `(tactic| fits_atom) => `(tactic| exact fits_pointsTo _ _ _)
macro_rules | `(tactic| fits_atom) => `(tactic| exact fits_pointsToFrac _ _ _ _)
macro_rules | `(tactic| fits_atom) => `(tactic| exact fits_heapInterp _ _)
macro_rules | `(tactic| fits_atom) => `(tactic| exact fits_ownG _ _)

/-- Prove `Fits r P` for a proposition `P` built from atoms (`fits_atom`) by the connectives,
splitting the connectives by their closure lemmas. The goals it cannot split or close remain. -/
macro "fits_tac" : tactic => `(tactic| repeat' first
  | fits_atom
  | refine Fits.exists fun _ => ?_
  | refine Fits.forall fun _ => ?_
  | refine Fits.sep ?_ ?_
  | refine Fits.wand ?_ ?_
  | refine Fits.and ?_ ?_
  | refine Fits.or ?_ ?_
  | refine Fits.imp ?_ ?_
  | refine Fits.intuitionistically ?_
  | refine Fits.persistently ?_)

end NoStepIndex
