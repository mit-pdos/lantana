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
when a declaration of the package uses `sorryAx` (a `sorry`), and when any declaration of the
package depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`: every
constant declared in a module of the package is a root of the search, so no theorem is left out
by its name. The file is not a module, so it imports each module of the package whole, with the
bodies of its theorems and its private declarations.

Two lists are printed for the reader, and both are part of that search. A closed theorem is one
whose name has a component containing `safe`, `adequacy` or `soundness`: statements about
executions. The main theorems are those of `mainTheorems`, by their full names: the list of the
section "Main theorems" of the package's `README.md`, which `scripts/check-all.sh` compares with
this one. A name of the list that is not a constant is an error of this file.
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
  ``NoStepIndex.ownNamed_alloc, ``NoStepIndex.ownOf_updateV,
  -- ghost state, labels and saved propositions (`Model/Ghost/`)
  ``NoStepIndex.not_fits_ownIn, ``NoStepIndex.ReadsNative.read_repr,
  ``NoStepIndex.storable_nativeOnlyInterp_iff, ``NoStepIndex.WithNative.storable_extend_iff,
  ``NoStepIndex.savedProp_alloc, ``NoStepIndex.savedProp_agree, ``NoStepIndex.savedPred_agree,
  -- invariants and masked updates under a bound: a pure update keeps its resource, allocation
  -- open, soundness, what fits under a rank and what fits at none (`Model/Inv/`)
  ``NoStepIndex.fupd_pure_keep, ``NoStepIndex.invAt_alloc_open, ``NoStepIndex.fupd_soundness,
  ``NoStepIndex.fits_fupd, ``NoStepIndex.not_fits_fupd_top,
  -- the heap in the base: a write and an allocation (`Lib/Heap/Heap.lean`)
  ``NoStepIndex.heap_update, ``NoStepIndex.heap_alloc,
  -- what is known, at a cut, its characterization, along a well-founded order, and in the logic
  -- (`Model/Knowledge/`)
  ``NoStepIndex.Lattice.known_consistent, ``NoStepIndex.Lattice.known_coind,
  ``NoStepIndex.Lattice.same_known, ``NoStepIndex.Lattice.knownAt_consistent,
  ``NoStepIndex.Lattice.knownAmong_generated, ``NoStepIndex.Lattice.knownAmong_le_known,
  ``NoStepIndex.Lattice.knownStrat_consistent,
  -- where the two foundations meet (`Model/Combined/KnownFits.lean`)
  ``NoStepIndex.fits_known, ``NoStepIndex.fits_knownAt, ``NoStepIndex.same_known_of_fitsAll,
  ``NoStepIndex.storable_and_fits_known,
  -- the closing of a call specification, and of two that call each other
  -- (`ProgramLogic/WeakestPre/Call.lean`)
  ``NoStepIndex.CallSpec.pwp_close, ``NoStepIndex.CallSpec.pwp_close_union,
  -- monotonicity in the call specification under a persistent proposition
  -- (`ProgramLogic/WeakestPre/Simulation.lean`)
  ``NoStepIndex.gwp_mono_callSpec_persistent,
  -- the link with a hidden library (`ProgramLogic/WeakestPre/Link.lean`)
  ``NoStepIndex.CallSpec.pwp_close_frame, ``NoStepIndex.CallSpec.pwp_link,
  -- the rule of consequence of a known claim, coinduction for a family, validity from a guarded
  -- step under a bound and decoder that those of the knowledge extend
  -- (`ProgramLogic/Knowledge/Claims.lean`)
  ``NoStepIndex.Claims.known_consequence, ``NoStepIndex.Claims.known_cofix_map,
  ``NoStepIndex.Claims.valid_of_fupdLe,
  -- the rules of a claim in a position (`ProgramLogic/Knowledge/Positions.lean`)
  ``NoStepIndex.Claims.known_of_plain, ``NoStepIndex.Claims.known_of_fupdLe,
  ``NoStepIndex.Claims.plain_known_of_fupdLe, ``NoStepIndex.Claims.mixed_intro,
  -- predicates that move along a polarity (`Model/Knowledge/Polarity.lean`), and the replacement
  -- of the knowledge in them (`ProgramLogic/Knowledge/Replacement.lean`)
  ``NoStepIndex.Moves.wand, ``NoStepIndex.Moves.comp, ``NoStepIndex.Claims.withdraw,
  ``NoStepIndex.Claims.deposit, ``NoStepIndex.Claims.Generated.positive,
  -- the formula layer: formulas and their reading at a level, one knowledge for the validities of
  -- a theory, one fragment alone, codes, invariants, the level above (`Model/Formula/`)
  ``NoStepIndex.Formula.Level.eval_ofClaim, ``NoStepIndex.Formula.Level.fits_eval,
  ``NoStepIndex.Formula.Level.reduce, ``NoStepIndex.Formula.Level.interp_native,
  ``NoStepIndex.Formula.Theory.valid_inject, ``NoStepIndex.Formula.Theory.known_consistent,
  ``NoStepIndex.Formula.Theory.fits_known, ``NoStepIndex.Formula.Theory.restrictLocal_known,
  ``NoStepIndex.Formula.Level.Above.fupdLe,
  ``NoStepIndex.Formula.Code.handle_acc, ``NoStepIndex.Formula.Code.native_handle,
  -- the stored updates (`Model/Formula/Updates.lean`)
  ``NoStepIndex.Formula.Theory.storedUpdate_elim,
  -- the calls: run, validity from a guarded step, replacement, import; the total calls: run
  -- (`ProgramLogic/Formula/`)
  ``NoStepIndex.Formula.Theory.known_plain, ``NoStepIndex.Formula.Theory.known_wp,
  ``NoStepIndex.Formula.Theory.Generated.valid_of_fupdLe,
  ``NoStepIndex.Formula.Theory.withdraw, ``NoStepIndex.Formula.Theory.deposit,
  ``NoStepIndex.Formula.Level.Above.import_plain, ``NoStepIndex.Formula.Level.Above.import_known,
  ``NoStepIndex.Formula.Theory.known_total,
  -- the calls and the stored updates in one world
  -- (`Tests/ProgramLogic/Formula/Integration.lean`)
  ``NoStepIndex.Tests.ProgramLogic.Formula.Integration.client_safe,
  -- the limits of the formula layer (`Limits/Model/`, `Limits/ProgramLogic/`)
  ``NoStepIndex.Limits.Model.UpdateLimit.not_storedUpdate_elim_generated,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnown.not_known_of_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnown.not_negative_elim_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnown.not_known_wand_of_plain_wand,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.ne_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.ne_valid,
  ``NoStepIndex.Limits.ProgramLogic.NoSameRankImport.not_fupdLe_top,
  ``NoStepIndex.Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags,
  -- the import without the guard (`Limits/ProgramLogic/UnguardedImport.lean`)
  ``NoStepIndex.Limits.ProgramLogic.UnguardedImport.not_unguarded,
  -- closing a licence asks less than including it above
  -- (`Limits/ProgramLogic/LinkingLimit.lean`)
  ``NoStepIndex.Limits.ProgramLogic.LinkingLimit.not_licence_le]

/-- The axioms that the constants `roots` depend on, in one traversal of what they use. -/
def axiomsOf (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      if ci matches .axiomInfo _ then axioms := axioms.insert n
      for m in ci.getUsedConstantsAsSet.toList do
        unless seen.contains m do todo := todo.push m
  return axioms

run_cmd do
  let env ← getEnv
  let mut declared : Array Name := #[]
  let mut sorried : Array Name := #[]
  let mut closed : Array Name := #[]
  let mut roots : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if isPkg env n then
      roots := roots.push n
      if ci.getUsedConstantsAsSet.contains ``sorryAx then sorried := sorried.push n
      match ci with
      | .axiomInfo _ => declared := declared.push n
      | .thmInfo _ => if closedName n && !n.isInternal then closed := closed.push n
      | _ => pure ()
  logInfo m!"axioms declared in the package: {declared}"
  logInfo m!"declarations that use sorryAx: {sorried}"
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let used := axiomsOf env roots
  let mut bad : Array (Name × Name) := #[]
  unless used.toList.all std.contains do
    -- name the declarations: one search for each root, only when the check fails
    for n in roots do
      for a in ← Lean.collectAxioms n do
        unless std.contains a do bad := bad.push (n, a)
  for n in mainTheorems do
    unless roots.contains n do logError m!"a main theorem that is not of the package: {n}"
  logInfo m!"declarations checked: {roots.size}, of them {closed.size} closed theorems and \
    {mainTheorems.size} main theorems"
  logInfo m!"axioms they depend on: {used.toList}"
  logInfo m!"dependencies outside propext, Classical.choice, Quot.sound: {bad}"
  unless declared.isEmpty do logError m!"axioms declared in the package: {declared}"
  unless sorried.isEmpty do logError m!"declarations that use sorryAx: {sorried}"
  unless bad.isEmpty do logError m!"axioms outside propext, Classical.choice, Quot.sound: {bad}"
