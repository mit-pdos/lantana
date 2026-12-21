/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples

/-! # Tests of the examples of small languages

The ghost state of each world is found by instance search, and a crashed worker is not stuck.
See `Lantana/Examples/`.

The section waits for the port of its example, `CrashGroup/`; the tests of the event language and
of the crash worker are in `LantanaTest/Examples/{Events,CrashWorker}.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Examples

open Lantana
open Iris.ProgramLogic (PrimStep)

section CrashGroup
open Lantana.CrashGroup

example : TemporalGpreS Empty Exp St Empty GroupGF := inferInstance

example : CrashRegistryG GroupGF Tag := inferInstance

/-- A crashed worker steps (to itself), so it is not stuck. -/
example (n : Nat) : PrimStep.Reducible (Exp.work n, false) :=
  ⟨[], .work n, false, [], .idle n, rfl⟩

end CrashGroup

end LantanaTest.Examples
