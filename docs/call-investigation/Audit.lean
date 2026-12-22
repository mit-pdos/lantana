import CallStudy.Limits
import CallStudy.Separation
import CallStudy.Stored
import CallStudy.Mixed
import CallStudy.Boundary
import CallStudy.Contrast
import CallStudy.Interaction
import CallStudy.Obstructions
import CallStudy.Repack
import CallStudy.Roles
import CallStudy.TwoSlots
import CallStudy.ReceiverLimits
import CallStudy.Active
import CallStudy.Nesting
import CallStudy.Revival
import CallStudy.Selected
import CallStudy.Demand
import CallStudy.ParkMigrate
import CallStudy.HeapReturns
import CallStudy.ParkKnown
import CallStudy.ParkKnot
import CallStudy.ParkPersistHeap
import CallStudy.ParkContext
import CallStudy.ParkStore

/-! Walk all declarations of the experiments, including private helpers.
The traversal follows no-step-index/scripts/Axioms.lean. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut todo := #[]
  let mut modules : NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless mod.getRoot == `CallStudy do continue
    modules := modules.insert mod
    if ci matches .axiomInfo _ then throwError "Declared axiom {n}"
    todo := todo.push n
  let count := todo.size
  unless modules.toList.length == 57 do throwError "Unexpected module set {modules.toList}"
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci matches .axiomInfo _ then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError "Unexpected axiom dependency {n}"
      used := used.insert n
    for m in ci.getUsedConstantsAsSet.toList do
      unless seen.contains m do todo := todo.push m
  logInfo m!"Checked {count} declarations from {modules.toList.length} study modules."
  logInfo m!"Axiom dependencies {used.toList}"
