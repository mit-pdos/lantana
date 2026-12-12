/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoStepIndex
import Batteries.Tactic.Lint

/-!
Batteries' linters over the package. Usage, from the package directory, on a built tree:
`lake env lean scripts/LintAll.lean`.

It reports two definitions, on purpose, both to the `unusedArguments` linter: `invP`
(`Model/InvTower/Invariants.lean`) takes an instance `HasRank P r`, and
`NodeInvariants.isNode` (`Examples/ProgramLogic/Labels/NodeInvariants.lean`) an instance
`∀ v, HasRank (Φ v) r`, that their body does not use; the instance is how the rank `r` of the
stored proposition is found.
-/

#lint only unusedArguments docBlame checkType synTaut unusedHavesSuffices impossibleInstance
  nonClassInstance in NoStepIndex
