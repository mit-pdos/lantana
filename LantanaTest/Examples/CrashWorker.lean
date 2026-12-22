/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashWorker

/-! # Tests of the language whose threads crash

At the closed world the parts of the standard core and the ghost state of the language are found
by instance search; a crashed worker is not stuck; the end-to-end theorems hold with the standard
axioms only. See `Lantana/Examples/CrashWorker/`. -/

@[expose] public noncomputable section

namespace LantanaTest.Examples.CrashWorker

open NoStepIndex NoStepIndex.Formula Lantana Lantana.CrashWorker
open Iris.ProgramLogic (PrimStep)

example : Handles level := inferInstance

example : Connectives level Standard.El := inferInstance

example : theory.PreservesFits := inferInstance

example : StVarIn (Standard.BaseOf Core (ULift Unit)) := inferInstance

/-- A crashed worker steps (to itself), so it is not stuck. -/
example (n : Nat) : PrimStep.Reducible (Exp.work n, false) :=
  ⟨[], .work n, false, [], .idle n, rfl⟩

/--
info: 'Lantana.CrashWorker.adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.CrashWorker.revive_adequacy' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revive_adequacy

end LantanaTest.Examples.CrashWorker
