/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoStepIndex
open Lean

/-!
The axioms of the package. Usage, from the package directory, on a built tree:
`lake env lean scripts/Axioms.lean`.

It fails (an error, so a nonzero exit status) when an axiom is declared in a module of the package,
when a declaration of the package uses `sorryAx` (a `sorry`), and when a closed theorem or a main
theorem depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A closed
theorem is one whose name has a component containing `safe`, `adequacy` or `soundness`: the
statements about executions, which use the rules of the logic. The main theorems are those of
`mainTheorems`, by their full names, which the pattern does not find (`fupd_soundness` is in both):
the list of the section "Main theorems" of the package's `README.md`, which `scripts/check-all.sh`
compares with this one. A name of the list that is not a constant is an error of this file.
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
  -- ownership through a component and under a name (`Model/Logic/Own.lean`)
  ``NoStepIndex.ownNamed_alloc, ``NoStepIndex.ownOf_updV,
  -- ghost state, labels and saved propositions (`Model/Ghost/`)
  ``NoStepIndex.not_fits_ownIn, ``NoStepIndex.dec_native, ``NoStepIndex.storable_iff,
  ``NoStepIndex.savedProp_alloc, ``NoStepIndex.savedProp_agree, ``NoStepIndex.savedPred_agree,
  -- invariants: in the tower and on a flat world (`Model/InvTower/`, `Model/Inv/Flat.lean`)
  ``NoStepIndex.instRegistry, ``NoStepIndex.fupd_soundness, ``NoStepIndex.fits_fupd,
  ``NoStepIndex.Flat.instRegistry,
  -- the heap, a component of the base (`Model/Heap/HeapTower.lean`)
  ``NoStepIndex.instHeapG,
  -- what is known, at a cut, its characterization, and in the logic (`Model/Knowledge/`)
  ``NoStepIndex.Lattice.known_consistent, ``NoStepIndex.Lattice.known_coind,
  ``NoStepIndex.Lattice.same_known, ``NoStepIndex.Lattice.knownAt_consistent,
  ``NoStepIndex.Lattice.knownAmong_generated, ``NoStepIndex.Lattice.knownAmong_le_known,
  -- where the two foundations meet (`Model/Combined/Support.lean`)
  ``NoStepIndex.fits_known, ``NoStepIndex.fits_knownAt, ``NoStepIndex.same_on_support,
  ``NoStepIndex.two_routes,
  -- the closing of a call specification, and of two that call each other
  -- (`ProgramLogic/Judgment/Call.lean`)
  ``NoStepIndex.CallSpec.pwp_close, ``NoStepIndex.CallSpec.pwp_close_union,
  -- monotonicity in the interface under a persistent proposition
  -- (`ProgramLogic/Judgment/World.lean`)
  ``NoStepIndex.gwp_mono_iface_persistent,
  -- the link with a hidden library (`ProgramLogic/Judgment/Link.lean`)
  ``NoStepIndex.CallSpec.pwp_close_frame, ``NoStepIndex.CallSpec.pwp_link,
  -- the rule of consequence of a known claim, coinduction for a family, validity from a guarded
  -- step over a smaller world (`ProgramLogic/Knowledge/Claims.lean`)
  ``NoStepIndex.Claims.known_consequence, ``NoStepIndex.Claims.known_coind_map,
  ``NoStepIndex.Claims.valid_of_subWorld,
  -- the rules of a claim in a position (`ProgramLogic/Knowledge/Positions.lean`)
  ``NoStepIndex.Claims.known_of_plain, ``NoStepIndex.Claims.known_of_subWorld,
  ``NoStepIndex.Claims.stable_call, ``NoStepIndex.Claims.mixed_intro,
  -- the replacement of the knowledge in a predicate (`ProgramLogic/Knowledge/Replacement.lean`)
  ``NoStepIndex.Moves.wand, ``NoStepIndex.Moves.comp, ``NoStepIndex.Claims.withdraw,
  ``NoStepIndex.Claims.deposit, ``NoStepIndex.Claims.Global.positive,
  -- the formula language (`ProgramLogic/Formula/`)
  ``NoStepIndex.Formula.Level.fits_eval, ``NoStepIndex.Formula.Level.reduce,
  ``NoStepIndex.Formula.Level.read_call, ``NoStepIndex.Formula.Level.run,
  ``NoStepIndex.Formula.Level.subWorld, ``NoStepIndex.Formula.Encoded.execute,
  ``NoStepIndex.Formula.Encoded.inv_acc, ``NoStepIndex.Formula.Level.withdraw,
  ``NoStepIndex.Formula.Level.deposit, ``NoStepIndex.Formula.Level.Above.import_plain,
  -- its limits (`Examples/ProgramLogic/Formula/`)
  ``NoStepIndex.Formula.PlainNotKnown.not_known_of_plain,
  ``NoStepIndex.Formula.PlainNotKnown.not_negative_elim_plain,
  ``NoStepIndex.Formula.PlainNotKnown.not_known_wand_of_plain_wand,
  ``NoStepIndex.Formula.PlainNotKnownCall.not_known_of_plain_call,
  ``NoStepIndex.Formula.NoSameRankImport.not_subWorld_top,
  ``NoStepIndex.Formula.NoRewriteUnderHandle.equal_reading_distinct_tags,
  -- the import without the guard (`Examples/ProgramLogic/Knowledge/UnguardedImport.lean`)
  ``NoStepIndex.Knowledge.UnguardedImport.not_unguarded]

run_cmd do
  let env ← getEnv
  let mut declared : Array Name := #[]
  let mut sorried : Array Name := #[]
  let mut closed : Array Name := #[]
  let mut total : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    if isPkg env n then
      total := total + 1
      if ci.getUsedConstantsAsSet.contains ``sorryAx then sorried := sorried.push n
      match ci with
      | .axiomInfo _ => declared := declared.push n
      | .thmInfo _ => if closedName n && !n.isInternal then closed := closed.push n
      | _ => pure ()
  logInfo m!"constants of the package: {total}"
  logInfo m!"axioms declared in the package: {declared}"
  logInfo m!"declarations that use sorryAx: {sorried}"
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
  unless declared.isEmpty do logError m!"axioms declared in the package: {declared}"
  unless sorried.isEmpty do logError m!"declarations that use sorryAx: {sorried}"
  unless bad.isEmpty do logError m!"axioms outside propext, Classical.choice, Quot.sound: {bad}"
