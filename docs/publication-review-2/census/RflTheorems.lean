import NoStepIndex
import Lean
open Lean Meta Elab Command

/-!
Part of the reference census (review tool; not part of the package).

`simp` and `dsimp` use a theorem that is proved by `rfl` without leaving its name in the proof
term, so the kernel census does not see such a use. This file lists the theorems of the package
that `simp` treats so (`Lean.Meta.isRflTheorem`); `rfl-edges.py` then looks for their names in the
sources. Usage, from a built copy of `no-step-index/`:
`CENSUS_OUT=<directory> lake env lean <this file>`; writes `rfl-theorems.txt` there.
-/

run_cmd liftTermElabM do
  let env ← getEnv
  let outDir := (← IO.getEnv "CENSUS_OUT").getD "."
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    if n.getRoot != `NoStepIndex || (privateToUserName n).isInternalDetail then continue
    if let .thmInfo _ := ci then
      if ← isRflTheorem n then out := out.push n.toString
  IO.FS.writeFile (outDir ++ "/rfl-theorems.txt")
    ("\n".intercalate (out.qsort (· < ·)).toList ++ "\n")
  logInfo m!"theorems that simp uses as rfl lemmas: {out.size}"
