/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
open Lean

/-!
The axioms of Lantana. Usage, from the repository root, on a built tree:
`lake env lean --run scripts/Axioms.lean`.

It imports `Lantana` and every module of `LantanaTest/` and takes every constant declared in a
module of the two libraries as a root of one search through the bodies, so no theorem is left
out by its name. It fails (exit status 1, with the names) when an axiom is declared there, when a
declaration uses `sorryAx` (a `sorry`), when a declaration depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`, and when a module of `Lantana/` is not imported by
`Lantana`. It prints the counts, and the axioms of each main theorem (`mainTheorems`) as
`#print axioms` gives them. The package has its own script, `no-step-index/scripts/Axioms.lean`.
-/

/-- The constant `n` is declared in a module of `Lantana` or `LantanaTest`. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => let r := (env.header.moduleNames[i.toNat]!).getRoot
    r == `Lantana || r == `LantanaTest
  | none => false

/-- The main theorems, by their full names: the adequacy theorems over the interface and at a
world, the toy machine's theorem, the end-to-end theorem of each case study, and those of the
examples of `Lantana/Examples/`. A name that is not a constant of the two libraries is an error.

The section "Main theorems" of `README.md` lists these names, those of the case studies relative
to `Lantana.HeapLang.Examples` and the others relative to `Lantana`, and `scripts/check-all.sh`
compares the two lists. -/
def mainTheorems : Array Name := #[
  -- adequacy over the interface (`Lantana/Trace/Adequacy/`)
  `Lantana.lwp_adequacy_temporal_gen, `Lantana.lwp_adequacy_safety_gen,
  -- adequacy at a world (`Lantana/Trace/Ranks/Adequacy.lean`), and with a decoder chosen late
  `Lantana.lwp_adequacy_temporal, `Lantana.lwp_adequacy_safety,
  `Lantana.lwp_adequacy_temporal_dec_late, `Lantana.lwp_adequacy_safety_dec_late,
  -- the toy machine (`Lantana/ToyMach/System/Liveness.lean`)
  `Lantana.ToyMach.toy_theorem,
  -- the case studies (`Lantana/HeapLang/Examples/`)
  `Lantana.HeapLang.Examples.FlagFork.main_liveness_safety,
  `Lantana.HeapLang.Examples.FlagClient.liveness_safety,
  `Lantana.HeapLang.Examples.FlagStableClient.flagClient_flag_stays,
  `Lantana.HeapLang.Examples.HandoffClient.liveness_safety,
  `Lantana.HeapLang.Examples.HandoffFlagStableClient.handoffClient_flag_stays,
  `Lantana.HeapLang.Examples.Coin.adequacy,
  `Lantana.HeapLang.Examples.CertDischarge.liveness_safety,
  `Lantana.HeapLang.Examples.NonstrictMove.unsound,
  `Lantana.HeapLang.Examples.TicketLock2Client.ticketLockClient_liveness_safety,
  `Lantana.HeapLang.Examples.TicketLock2IfaceClient.ticketLockClient_liveness_safety,
  `Lantana.HeapLang.Examples.TicketLock2IfaceContended.contendedClient_liveness_safety,
  `Lantana.HeapLang.Examples.Queue.release_progress,
  `Lantana.HeapLang.Examples.TaskQueue.release_progress,
  `Lantana.HeapLang.Examples.TaskQueueClient.liveness_safety,
  `Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_flag_stays,
  `Lantana.HeapLang.Examples.QueueProviders.liveness_safety,
  `Lantana.HeapLang.Examples.QueueClaimsClient.liveness_safety,
  -- the examples of the foundations and of the languages (`Lantana/Examples/`)
  `Lantana.Foundations.CallbackFlat.liveness_safety,
  `Lantana.Foundations.CallbackTower.liveness_safety,
  `Lantana.Foundations.FormulaCallback.liveness_safety,
  `Lantana.Events.adequacy,
  `Lantana.CrashWorker.adequacy, `Lantana.CrashWorker.revive_adequacy,
  `Lantana.CrashGroup.adequacy]

/-- The axioms that the constants `roots` depend on, in one traversal of what they use, each
with the constants that use it directly. -/
def axiomsOf (env : Environment) (roots : Array Name) : NameMap (Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut axioms : NameMap (Array Name) := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        if let some (.axiomInfo _) := env.find? m then
          axioms := axioms.insert m ((axioms.getD m #[]).push n)
        unless seen.contains m do todo := todo.push m
  return axioms

/-- The modules of the files under the directory `dir`. -/
def modulesIn (dir : System.FilePath) : IO (Array Name) := do
  let files := (← dir.walkDir).filter (·.extension == some "lean")
  return files.map fun p => (p.withExtension "").components.foldl .str .anonymous

/-- An environment as the state of `collectAxioms`, the search of `#print axioms`. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := #[`Lantana] ++ (← modulesIn "LantanaTest")
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  let mut errors : Array String := #[]
  for m in ← modulesIn "Lantana" do
    unless env.header.moduleNames.contains m do
      errors := errors.push s!"a module that `Lantana` does not import: {m}"
  let mut roots : Array Name := #[]
  let mut theorems := 0
  for (n, ci) in env.constants.map₁.toList do
    if isOurs env n then
      roots := roots.push n
      if ci.getUsedConstantsAsSet.contains ``sorryAx then
        errors := errors.push s!"a declaration that uses sorryAx: {n}"
      match ci with
      | .axiomInfo _ => errors := errors.push s!"an axiom declared in the libraries: {n}"
      | .thmInfo _ => unless ((privateToUserName? n).getD n).isInternal do theorems := theorems + 1
      | _ => pure ()
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let used := axiomsOf env roots
  for (a, users) in used do
    unless std.contains a do
      errors := errors.push s!"the axiom {a} outside propext, Classical.choice, Quot.sound, \
        used directly by {users}"
  IO.println s!"declarations checked: {roots.size}, of them {theorems} theorems and \
    {mainTheorems.size} main theorems"
  IO.println s!"axioms they depend on: {(used.toArray.map (·.1)).qsort Name.lt}"
  for n in mainTheorems do
    if isOurs env n then
      IO.println s!"{n}: {(collectAxioms n : StateM Environment _).run' env}"
    else errors := errors.push s!"a main theorem that is not a constant of the libraries: {n}"
  for e in errors do IO.eprintln s!"error: {e}"
  return if errors.isEmpty then 0 else 1
