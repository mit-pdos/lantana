/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoStepIndex
import Batteries.Tactic.Lint

/-!
Batteries' linters over the package. Usage, from the package directory, on a built tree:
`lake env lean scripts/LintAll.lean`.

It reports four definitions, on purpose: `invP`, `savedProp`, `savedPred` and
`NodeInvariants.isNode` take an instance `HasRank P r` that their body does not use; the
instance is how the rank `r` of the stored proposition is found.
-/

#lint only unusedArguments docBlame checkType synTaut unusedHavesSuffices impossibleInstance
  nonClassInstance in NoStepIndex
