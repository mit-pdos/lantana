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
executions, which use the rules of the logic. The main theorems are the ones of `mainTheorems`,
by their full names, which the pattern does not find (`fupd_soundness` is in both). Of the model:
ghost state and what a rank stores, what is known and its characterization by robust knowledge,
saved propositions, invariants as an instance of ghost state in the tower and on a flat world,
where the two foundations meet, and the heap and tokens as components of the base. Of the program
logic: the rules of a claim in a position and the replacement of the knowledge in a predicate,
and the formula language above the combination (the reading of a formula, the local reduction
law, a call leaf at a global knowledge, a known claim runs, codes, replacement for codes, the
level above). And its limits, which are examples: the plain weakest precondition at what is known
does not give the known claim, there is no import within one rank, and two formulas that read
alike have distinct tags. A name of that list that is not a constant is an error of this file.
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

/-- The main theorems, by their full names (a name literal that is not a constant does not
elaborate). -/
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
  ``NoStepIndex.instHeapG, ``NoStepIndex.instTokenG,
  -- the rules of a claim in a position (`ProgramLogic/Knowledge/Positions.lean`)
  ``NoStepIndex.Claims.known_of_plain, ``NoStepIndex.Claims.known_of_subWorld,
  ``NoStepIndex.Claims.stable_call, ``NoStepIndex.Claims.mixed_intro,
  -- the replacement of the knowledge in a predicate (`ProgramLogic/Knowledge/Replacement.lean`)
  ``NoStepIndex.Moves.wand, ``NoStepIndex.Moves.comp, ``NoStepIndex.Claims.withdraw,
  ``NoStepIndex.Claims.deposit, ``NoStepIndex.Claims.Global.positive,
  -- the formula language above the combination (`ProgramLogic/Formula/`)
  ``NoStepIndex.Formula.Level.fits_eval, ``NoStepIndex.Formula.Level.reduce,
  ``NoStepIndex.Formula.Level.read_call, ``NoStepIndex.Formula.Level.run,
  ``NoStepIndex.Formula.Level.subWorld, ``NoStepIndex.Formula.Encoded.execute,
  ``NoStepIndex.Formula.Encoded.inv_acc, ``NoStepIndex.Formula.Encoded.moves_inv,
  ``NoStepIndex.Formula.Encoded.move_read, ``NoStepIndex.Formula.Level.withdraw,
  ``NoStepIndex.Formula.Level.deposit, ``NoStepIndex.Formula.Level.Above.import_plain,
  -- its limits (`Examples/ProgramLogic/Formula/`): the plain weakest precondition at what is
  -- known does not give the known claim, nor the rules of the negative and mixed positions; no
  -- import within one rank; two formulas that read alike have distinct tags
  ``NoStepIndex.FormulaWorld.NoRewriteUnderHandle.equal_reading_distinct_tags,
  ``NoStepIndex.FormulaWorld.PlainNotKnown.not_known_of_plain,
  ``NoStepIndex.FormulaWorld.PlainNotKnown.not_negative_elim_plain,
  ``NoStepIndex.FormulaWorld.PlainNotKnown.not_mixed_intro_plain,
  ``NoStepIndex.FormulaWorld.PlainNotKnownCall.not_known_of_plain_call,
  ``NoStepIndex.FormulaWorld.NoSameRankImport.not_subWorld_top]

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
