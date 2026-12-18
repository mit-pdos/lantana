/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoStepIndex
import Batteries.Tactic.Lint

/-!
Batteries' linters over the package. Usage, from the package directory, on a built tree:
`lake env lean scripts/LintAll.lean`.

It runs the linters of `linters` on every declaration of the package, prints what they report,
and fails (an error, so a nonzero exit status) on a finding that is not in `expected`, and on an
entry of `expected` that they do not report. The file is not a module, so it imports each module
of the package whole, with the bodies of its theorems and its private declarations.
-/

open Lean Elab Command Batteries.Tactic.Lint

/-- The linters that run. -/
def linters : List Name :=
  [`unusedArguments, `docBlame, `checkType, `synTaut, `unusedHavesSuffices, `impossibleInstance,
    `nonClassInstance]

/-- The findings that stay, as (linter, declaration). Each of these definitions takes an instance
that its body does not use: an instance of `HasRank`, which is how the rank `r` of the stored
proposition is found, or an installation of the calls or of the stored updates (`Formula.Calls`,
`Formula.Updates`), which is how the mask map and the ambient call specification are found. -/
def expected : List (Name × Name) :=
  [(`unusedArguments, ``NoStepIndex.invP),
    (`unusedArguments, ``NoStepIndex.Ghost.Saved.AuthPtr.mutablePropAuth),
    (`unusedArguments, ``NoStepIndex.Ghost.Saved.AuthPtr.mutableProp),
    (`unusedArguments, ``NoStepIndex.Formula.Theory.wpAt),
    (`unusedArguments, ``NoStepIndex.Formula.Theory.fupdAt),
    (`unusedArguments, ``NoStepIndex.Formula.Theory.knownRuns)]

run_cmd do
  let env ← getEnv
  let decls := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i => if env.header.moduleNames[i.toNat]!.getRoot == `NoStepIndex then acc.push n
                else acc
    | none => acc
  let checks ← liftCoreM <| getChecks (slow := true) (runOnly := some linters) none
  let results ← liftCoreM <| lintCore decls checks
  logInfo (← liftCoreM <| formatLinterResults results decls (groupByFilename := true)
    "in NoStepIndex" (runSlowLinters := true) .medium checks.size)
  let found := results.toList.flatMap fun (l, m) => m.toList.map fun (d, _) => (l.name, d)
  for (l, d) in found do
    unless expected.contains (l, d) do logError m!"a finding not in `expected`: {l} at {d}"
  for (l, d) in expected do
    unless found.contains (l, d) do logError m!"an entry of `expected` not reported: {l} at {d}"
  logInfo m!"lint: {found.length} findings, {expected.length} expected"
