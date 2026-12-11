/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoStepIndex
open Lean

/-!
The axioms of the package. Usage, from the package directory, on a built tree:
`lake env lean scripts/Axioms.lean`.

It prints the axioms declared in a module of the package (none), and the axioms that the closed
theorems of the package depend on (`propext`, `Classical.choice`, `Quot.sound`). A closed theorem
is one whose name has a component containing `safe`, `adequacy` or `soundness`: the statements
about executions, which use the rules of the logic.
-/

/-- The constant `n` is declared in a module of the package. -/
def isPkg (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `NoStepIndex
  | none => false

/-- The name of a closed theorem: a statement about executions. -/
def closedName (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "safe").length > 1 || (s.splitOn "adequacy").length > 1
    || (s.splitOn "soundness").length > 1

run_cmd do
  let env ← getEnv
  let mut declared : Array Name := #[]
  let mut closed : Array Name := #[]
  let mut total : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    if isPkg env n then
      total := total + 1
      match ci with
      | .axiomInfo _ => declared := declared.push n
      | .thmInfo _ => if closedName n && !n.isInternal then closed := closed.push n
      | _ => pure ()
  logInfo m!"constants of the package: {total}"
  logInfo m!"axioms declared in the package: {declared}"
  let mut used : NameSet := {}
  let mut bad : Array (Name × Name) := #[]
  for n in closed do
    let axs ← Lean.collectAxioms n
    for a in axs do
      used := used.insert a
      if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
        bad := bad.push (n, a)
  logInfo m!"closed theorems checked: {closed.size}"
  logInfo m!"axioms they depend on: {used.toList}"
  logInfo m!"dependencies outside propext, Classical.choice, Quot.sound: {bad}"
