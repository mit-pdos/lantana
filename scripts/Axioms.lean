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
`#print axioms` gives them. It fails when a main theorem does not exist, when the budgeted twin of
a main theorem has another statement than its original, and when the section "Main theorems" of
`README.md` does not list the main theorems in their order (`readmeName`). The package has its
own script, `no-step-index/scripts/Axioms.lean`.
-/

/-- The constant `n` is declared in a module of `Lantana` or `LantanaTest`. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => let r := (env.header.moduleNames[i.toNat]!).getRoot
    r == `Lantana || r == `LantanaTest
  | none => false

/-- The main theorems, by their full names, in the order of the layers: the adequacy theorems
that the closed theorems apply, at a theory (the language-free layer) and at a signature of
HeapLang; the toy machine's theorem; the run properties of the libraries of HeapLang that are end
results; the strongest closed theorem of each example of HeapLang; the limit of the non-strict
move; and the examples of `Lantana/Examples/`. A name that is not a constant of the two libraries
is an error. -/
def mainTheorems : Array Name := #[
  -- adequacy at a theory (`Lantana/ProgramLogic/Formula/Adequacy.lean`)
  `NoStepIndex.Formula.Theory.plwp_adequacy_temporal,
  `NoStepIndex.Formula.Theory.plwp_adequacy_temporal_notStuck,
  -- adequacy at a signature of HeapLang (`Lantana/HeapLang/Sig/Adequacy.lean`)
  `Lantana.HeapLang.Sig.plwp_adequacy_temporal,
  `Lantana.HeapLang.Sig.plwp_adequacy_temporal_safety,
  `Lantana.HeapLang.Sig.plwp_adequacy_temporal_main,
  `Lantana.HeapLang.Sig.plwp_adequacy_temporal_safety_main,
  -- the toy machine (`Lantana/ToyMach/System/Liveness.lean`)
  `Lantana.ToyMach.toy_theorem,
  -- the run properties of the libraries (`Lantana/HeapLang/Lib/`)
  `Lantana.HeapLang.TicketLockMono.aliveFairLock_starvationFree,
  `Lantana.HeapLang.TicketLock2.fairLock_starvationFree,
  `Lantana.HeapLang.Queue.release_progress,
  -- the examples of HeapLang (`Lantana/HeapLang/Examples/`)
  `Lantana.HeapLang.Examples.FlagFork.main_liveness_safety,
  `Lantana.HeapLang.Examples.FlagClient.liveness_safety,
  `Lantana.HeapLang.Examples.FlagStableClient.flagClient_liveness_safety,
  `Lantana.HeapLang.Examples.Coin.adequacy,
  `Lantana.HeapLang.Examples.Nondet.adequacy,
  `Lantana.HeapLang.Examples.CertDischarge.liveness_safety,
  `Lantana.HeapLang.Examples.HandoffClient.liveness_safety,
  `Lantana.HeapLang.Examples.HandoffFlagStableClient.handoffClient_liveness_safety,
  `Lantana.HeapLang.Examples.TaskQueueClient.liveness_safety,
  `Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_liveness_safety,
  `Lantana.HeapLang.Examples.TicketLock2Client.ticketLockClient_liveness_safety,
  `Lantana.HeapLang.Examples.TicketLock2Contended.contendedClient_liveness_safety,
  `Lantana.HeapLang.Examples.Callback.liveness_safety,
  -- the limit (`LantanaTest/Limits/ProgramLogic/NonstrictMove.lean`)
  `LantanaTest.Limits.NonstrictMove.unsound,
  -- the examples of the languages (`Lantana/Examples/`)
  `Lantana.Events.adequacy,
  `Lantana.CrashWorker.adequacy, `Lantana.CrashWorker.revive_adequacy,
  `Lantana.CrashGroup.adequacy]

/-- The budgeted twin of a theorem: the same last component in the namespace `Budgeted` of its
namespace (`docs/naming.md`, §2). -/
def budgetedTwin : Name → Name
  | .str p s => .str (.str p "Budgeted") s
  | n => n

/-- The prefixes that the section "Main theorems" of `README.md` leaves out of the names of
`mainTheorems`, the first that applies; the names of `LantanaTest` are written in full. -/
def readmePrefixes : List Name := [`Lantana.HeapLang.Examples, `NoStepIndex.Formula, `Lantana]

/-- The name of a main theorem as the section "Main theorems" of `README.md` writes it. -/
def readmeName (n : Name) : Name :=
  match readmePrefixes.find? (·.isPrefixOf n) with
  | some p => n.replacePrefix p .anonymous
  | none => n

/-- The names of the items of the section "Main theorems" of `README.md`, from the heading to the
next heading of its level: the first name in backquotes of each line that starts with `- `. -/
def readmeMainTheorems : IO (Array String) := do
  let lines := (← IO.FS.readFile "README.md").splitOn "\n"
  let items := (lines.dropWhile (· != "## Main theorems")).drop 1
    |>.takeWhile (!·.startsWith "## ")
  return (items.filterMap fun l =>
    if l.startsWith "- `" then (l.splitOn "`")[1]? else none).toArray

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
  let mut declared := 0
  for (n, ci) in env.constants.map₁.toList do
    if isOurs env n then
      roots := roots.push n
      if ci.getUsedConstantsAsSet.contains ``sorryAx then
        errors := errors.push s!"a declaration that uses sorryAx: {n}"
      match ci with
      | .axiomInfo _ =>
        declared := declared + 1
        errors := errors.push s!"an axiom declared in the libraries: {n}"
      | .thmInfo _ => unless ((privateToUserName? n).getD n).isInternal do theorems := theorems + 1
      | _ => pure ()
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let used := axiomsOf env roots
  for (a, users) in used do
    unless std.contains a do
      errors := errors.push s!"the axiom {a} outside propext, Classical.choice, Quot.sound, \
        used directly by {users}"
  let axiomsOfOne (n : Name) := (collectAxioms n : StateM Environment _).run' env
  IO.println s!"declarations checked: {roots.size}, of them {theorems} theorems and \
    {mainTheorems.size} main theorems"
  IO.println s!"axioms declared in the libraries: {declared}; axioms they depend on: \
    {(used.toArray.map (·.1)).qsort Name.lt}"
  let mut twins : Array Name := #[]
  for n in mainTheorems do
    if isOurs env n then
      IO.println s!"{n}: {axiomsOfOne n}"
      let t := budgetedTwin n
      if let (some ci, some ti) := (env.find? n, env.find? t) then
        twins := twins.push t
        unless ci.type == ti.type do
          errors := errors.push s!"a budgeted twin whose statement is not its original's: {t}"
    else errors := errors.push s!"a main theorem that is not a constant of the libraries: {n}"
  let twinAxioms := twins.foldl (init := (#[] : Array Name)) fun acc t =>
    (axiomsOfOne t).foldl (fun acc a => if acc.contains a then acc else acc.push a) acc
  IO.println s!"budgeted twins of the main theorems, each with its original's statement: \
    {twins.size}, depending on {twinAxioms.qsort Name.lt}"
  let readme ← readmeMainTheorems
  let listed := mainTheorems.map (toString ∘ readmeName)
  if readme == listed then
    IO.println s!"the section \"Main theorems\" of README.md lists the main theorems"
  else
    let missing := listed.filter (!readme.contains ·)
    let extra := readme.filter (!listed.contains ·)
    let first := ((readme.zip listed).findIdx? fun (a, b) => a != b).getD
      (min readme.size listed.size) + 1
    errors := errors.push s!"the section \"Main theorems\" of README.md does not list the main \
      theorems in their order: not listed {missing}, not main theorems {extra}, first \
      difference at item {first}"
  for e in errors do IO.eprintln s!"error: {e}"
  return if errors.isEmpty then 0 else 1
