/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
# The names of the environment of `NoStepIndex`

`lake env lean --run scripts/AllNames.lean` (from the package directory, on a built tree) prints
the name of every constant of `import NoStepIndex` (the package and the modules of its
dependencies that it imports), one per line, followed by a tab and the module that declares it.
`scripts/check-citations.py` reads this list.
-/

open Lean

/-- Print every constant of `import NoStepIndex` with its module. -/
def main (_ : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `NoStepIndex }] {} (trustLevel := 1024)
  let out ← IO.getStdout
  for (n, _) in env.constants.toList do
    let mod := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!.toString
      | none => "-"
    out.putStrLn s!"{n}\t{mod}"
