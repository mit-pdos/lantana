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
theorems and the main theorems of the model depend on (`propext`, `Classical.choice`,
`Quot.sound`), with any other one and the theorem that uses it. A closed theorem is one whose
name has a component containing `safe`, `adequacy` or `soundness`: the statements about
executions, which use the rules of the logic. The main theorems of the model are the ones of
`mainTheorems`, by their full names: ghost state and what a rank stores, what is known and its
characterization by robust knowledge, saved propositions, invariants as an instance of ghost
state in the tower and on a flat world, and the heap and tokens as components of the base, which
the pattern does not find (`fupd_soundness` is in both). A name of that list that is not a
constant is an error of this file.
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

/-- The main theorems of the model, by their full names (a name literal that is not a constant
does not elaborate). -/
def mainTheorems : Array Name := #[
  -- ghost state: ownership, components, names, labels (`Model/Ghost/`)
  ``NoStepIndex.own_alloc, ``NoStepIndex.ownIn_updV, ``NoStepIndex.not_fits_ownIn,
  ``NoStepIndex.ownBaseNamed_alloc, ``NoStepIndex.dec_native, ``NoStepIndex.storable_iff,
  -- what is known, at a cut, and its characterization by robust knowledge (`Model/Knowledge/`)
  ``NoStepIndex.Lattice.known_consistent, ``NoStepIndex.Lattice.known_coind,
  ``NoStepIndex.Lattice.same_known, ``NoStepIndex.Lattice.knownAt_consistent,
  ``NoStepIndex.Lattice.knownAmong_generated, ``NoStepIndex.Lattice.knownAmong_le_known,
  ``NoStepIndex.known_elim, ``NoStepIndex.known_coind,
  -- saved propositions and predicates (`Model/Saved/`)
  ``NoStepIndex.savedProp_alloc, ``NoStepIndex.savedProp_agree, ``NoStepIndex.savedPred_agree,
  -- invariants, an instance of ghost state in the tower (`Model/InvTower/`)
  ``NoStepIndex.instRegistry, ``NoStepIndex.fupd_soundness, ``NoStepIndex.fits_fupd,
  -- invariants on a flat world (`Model/Inv/Flat.lean`)
  ``NoStepIndex.Flat.instRegistry,
  -- where the two foundations meet (`Model/Combined/`)
  ``NoStepIndex.fits_known, ``NoStepIndex.fits_knownAt, ``NoStepIndex.same_on_support,
  ``NoStepIndex.two_routes,
  -- the heap and tokens, components of the base (`Model/Heap/`, `Model/Tokens/`)
  ``NoStepIndex.instHeapG, ``NoStepIndex.instTokenG]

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
  for n in closed ++ mainTheorems do
    let axs ← Lean.collectAxioms n
    for a in axs do
      used := used.insert a
      if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
        bad := bad.push (n, a)
  logInfo m!"closed theorems checked: {closed.size}"
  logInfo m!"main theorems checked: {mainTheorems.size}"
  logInfo m!"axioms they depend on: {used.toList}"
  logInfo m!"dependencies outside propext, Classical.choice, Quot.sound: {bad}"
