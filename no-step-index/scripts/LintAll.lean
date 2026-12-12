/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoStepIndex
import Batteries.Tactic.Lint

/-!
Batteries' linters over the package. Usage, from the package directory, on a built tree:
`lake env lean scripts/LintAll.lean`.

It reports five definitions, on purpose, all to the `unusedArguments` linter. Each takes an
instance of `HasRank` that its body does not use; the instance is how the rank `r` of the stored
proposition is found:
* `invP` (`Model/InvTower/Invariants.lean`), an instance `HasRank P r`;
* `NodeInvariants.isNode` (`Examples/ProgramLogic/Labels/NodeInvariants.lean`), an instance
  `∀ v, HasRank (Φ v) r`;
* `SavedExamples.ExclPtr.mprop`, `SavedExamples.AuthPtr.mpropAuth` and
  `SavedExamples.AuthPtr.mprop` (`Examples/Model/Ghost/Saved.lean`), an instance `HasRank P r`.
-/

#lint only unusedArguments docBlame checkType synTaut unusedHavesSuffices impossibleInstance
  nonClassInstance in NoStepIndex
