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
  -- what is known, at a cut, its characterization, along a well-founded order, and in the logic
  -- (`Model/Knowledge/`)
  ``NoStepIndex.Lattice.known_consistent, ``NoStepIndex.Lattice.known_coind,
  ``NoStepIndex.Lattice.same_known, ``NoStepIndex.Lattice.knownAt_consistent,
  ``NoStepIndex.Lattice.knownAmong_generated, ``NoStepIndex.Lattice.knownAmong_le_known,
  ``NoStepIndex.Lattice.knownStrat_consistent,
  -- where the two foundations meet (`Model/Combined/KnownFits.lean`)
  ``NoStepIndex.fits_known, ``NoStepIndex.fits_knownAt, ``NoStepIndex.same_known_of_fitsAll,
  ``NoStepIndex.storable_and_fits_known,
  -- coinduction, adequacy and total adequacy of the weakest preconditions
  -- (`ProgramLogic/WeakestPre/`)
  ``NoStepIndex.gwp_cofix, ``NoStepIndex.pwp_adequacy, ``NoStepIndex.twp_total,
  -- the closing of a call specification, and of two that call each other
  -- (`ProgramLogic/WeakestPre/Call.lean`)
  ``NoStepIndex.CallSpec.pwp_close, ``NoStepIndex.CallSpec.pwp_close_union,
  -- monotonicity in the call specification under a persistent proposition
  -- (`ProgramLogic/WeakestPre/Simulation.lean`)
  ``NoStepIndex.gwp_mono_callSpec_persistent,
  -- the link with a hidden library (`Extensions/ProgramLogic/WeakestPre/Link.lean`)
  ``NoStepIndex.CallSpec.pwp_close_frame, ``NoStepIndex.CallSpec.pwp_link,
  -- the rule of consequence of a known claim, coinduction for a family, validity from a guarded
  -- step under a bound and decoder that those of the knowledge extend
  -- (`ProgramLogic/Knowledge/Claims.lean`)
  ``NoStepIndex.Claims.known_consequence, ``NoStepIndex.Claims.known_cofix_map,
  ``NoStepIndex.Claims.valid_of_fupdLe,
  -- the rules of a claim in a position (`ProgramLogic/Knowledge/Positions.lean`)
  ``NoStepIndex.Claims.known_of_plain, ``NoStepIndex.Claims.known_of_fupdLe,
  ``NoStepIndex.Claims.plain_known_of_fupdLe, ``NoStepIndex.Claims.mixed_intro,
  -- predicates that move along a polarity (`Extensions/Model/Knowledge/Polarity.lean`), and the
  -- replacement of the knowledge in them (`Extensions/ProgramLogic/Knowledge/Replacement.lean`)
  ``NoStepIndex.Moves.wand, ``NoStepIndex.Moves.comp, ``NoStepIndex.Claims.withdraw,
  ``NoStepIndex.Claims.deposit, ``NoStepIndex.Claims.Generated.positive,
  -- the formula layer: formulas and their reading at a level, one knowledge for the validities of
  -- a theory, one fragment alone, codes, invariants, the level above (`Model/Formula/`)
  ``NoStepIndex.Formula.Level.eval_ofClaim, ``NoStepIndex.Formula.Level.fits_eval,
  ``NoStepIndex.Formula.Level.reduce, ``NoStepIndex.Formula.Level.interp_native,
  ``NoStepIndex.Formula.Theory.valid_inject, ``NoStepIndex.Formula.Theory.known_consistent,
  ``NoStepIndex.Formula.Theory.fits_known, ``NoStepIndex.Formula.Theory.restrictLocal_known,
  ``NoStepIndex.Formula.Level.Above.fupdLe, ``NoStepIndex.Formula.Code.handle_acc,
  ``NoStepIndex.Formula.Code.native_handle,
  -- the stored updates (`Model/Formula/Updates.lean`)
  ``NoStepIndex.Formula.Theory.storedUpdate_elim,
  -- the calls: run, validity from a guarded step, replacement, import; the total calls: run
  -- (`ProgramLogic/Formula/`)
  ``NoStepIndex.Formula.Theory.known_plain, ``NoStepIndex.Formula.Theory.known_wp,
  ``NoStepIndex.Formula.Theory.Generated.valid_of_fupdLe, ``NoStepIndex.Formula.Theory.withdraw,
  ``NoStepIndex.Formula.Theory.deposit, ``NoStepIndex.Formula.Level.Above.import_plain,
  ``NoStepIndex.Formula.Level.Above.import_known, ``NoStepIndex.Formula.Theory.known_total,
  -- the interface: adequacy, invariants, the stored updates, the rules of claims (`HeapLang/Sig/`)
  ``NoStepIndex.Sig.triple_adequacy, ``NoStepIndex.Sig.wp_adequacy, ``NoStepIndex.Sig.twp_total,
  ``NoStepIndex.Sig.total_triple_adequacy,
  ``NoStepIndex.Sig.inv_alloc, ``NoStepIndex.Sig.inv_alloc_self, ``NoStepIndex.Sig.inv_acc,
  ``NoStepIndex.Sig.storedUpdate_elim, ``NoStepIndex.Sig.known_le, ``NoStepIndex.Sig.known_wp,
  ``NoStepIndex.Sig.known_wp_triple, ``NoStepIndex.Sig.known_intro_pure_step_triple,
  ``NoStepIndex.Sig.known_cofix_pure_step, ``NoStepIndex.Sig.known_cofix_map_pure_step_triple,
  ``NoStepIndex.Sig.known_consequence_triple, ``NoStepIndex.Sig.known_of_twp_triple,
  ``NoStepIndex.Sig.known_twp_triple,
  -- the libraries (`HeapLang/Lib/`)
  ``NoStepIndex.HeapLang.SpinLock.acquire_spec,
  ``NoStepIndex.HeapLang.LandinsKnot.landinsKnot_spec,
  ``NoStepIndex.HeapLang.LandinsKnot.landinsKnot_total_spec,
  ``NoStepIndex.HeapLang.Quicksort.sortAndCheck_adequate,
  -- the case studies, closed from every state (`Examples/`)
  ``NoStepIndex.Examples.LockClient.counterClient_adequate,
  ``NoStepIndex.Examples.TwoLocks.twoLockClient_adequate,
  ``NoStepIndex.Examples.ArrayClient.arrayClient_adequate,
  ``NoStepIndex.Examples.Callback.demo_adequate,
  ``NoStepIndex.Examples.StoredTask.mainPar_adequate,
  ``NoStepIndex.Examples.EvenOdd.parity_adequate, ``NoStepIndex.Examples.EvenOdd.parity_terminates,
  ``NoStepIndex.Examples.Reentrant.step_adequate, ``NoStepIndex.Examples.LandinsKnot.main_adequate,
  ``NoStepIndex.Examples.LandinsKnot.main_terminates,
  ``NoStepIndex.Examples.Twice.storedClient_adequate,
  ``NoStepIndex.Examples.TaskQueue.Closed.application_adequate_mailbox,
  ``NoStepIndex.Examples.RecursiveMailbox.mailClient_adequate,
  ``NoStepIndex.Examples.NestedLocks.nestedLocks_adequate,
  ``NoStepIndex.Examples.SentHandles.sendLock_adequate,
  ``NoStepIndex.Examples.LockedCallback.ticks_adequate,
  -- the limits (`Limits/Model/`, `Limits/ProgramLogic/`)
  ``NoStepIndex.Limits.Model.Diagonal.not_fits_diagonal,
  ``NoStepIndex.Limits.Model.FloorHandle.floor_invAt,
  ``NoStepIndex.Limits.Model.NegativeFixpoint.no_negative_fixpoint,
  ``NoStepIndex.Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags,
  ``NoStepIndex.Limits.Model.UpdateLimit.not_storedUpdate_elim_generated,
  ``NoStepIndex.Limits.Model.WorldUpdate.not_monotone_worldUpd,
  ``NoStepIndex.Limits.ProgramLogic.LinkingLimit.not_licence_le,
  ``NoStepIndex.Limits.ProgramLogic.NoSameRankImport.not_fupdLe_top,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnown.not_known_of_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnown.not_negative_elim_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnown.not_known_wand_of_plain_wand,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.ne_plain,
  ``NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask.ne_valid,
  ``NoStepIndex.Limits.ProgramLogic.UnguardedImport.not_unguarded]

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
