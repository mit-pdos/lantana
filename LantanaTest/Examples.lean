/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples

/-! # Tests of the examples of small languages

The ghost state of each world is found by instance search, the events of the counter and of its
run compute, the counter's theorem applies to its run, and a crashed worker is not stuck. The
examples are in `Lantana/Examples/`. -/

@[expose] public noncomputable section

namespace LantanaTest.Examples

open Lantana
open Iris.ProgramLogic (PrimStep)

section Events
open Lantana.Events

example : TemporalGpreS Empty Exp St Nat EventsGF := inferInstance

example : stepEvents 2 = [] := rfl

example : eventsUpTo 7 = [0, 1, 3, 4, 6] := by decide

/-- The events so far along the run: the events of position `0` are not read. -/
example : Trace.events ⟨5, run [9]⟩ = [0, 1, 3, 4] := by decide

example : Trace.events ⟨0, run [9]⟩ = [] := by decide

/-- The theorem applies to the run of the counter. -/
example (es₀ : List Nat) (k : Nat) :
    Trace.events ⟨k, run es₀⟩ = (List.range k).filter fun m => m % 3 ≠ 2 := by
  have h := adequacy ⟨0, run es₀⟩ (isBehavior_run es₀) (fairScheduling_run es₀) rfl
    (run_cfg es₀ 0) k
  rwa [run_cfg] at h

end Events

section CrashWorker
open Lantana.CrashWorker

example : TemporalGpreS Empty Exp St Empty CrashGF := inferInstance

/-- A crashed worker steps (to itself), so it is not stuck. -/
example (n : Nat) : PrimStep.Reducible (Exp.work n, false) :=
  ⟨[], .work n, false, [], .idle n, rfl⟩

end CrashWorker

section CrashGroup
open Lantana.CrashGroup

example : TemporalGpreS Empty Exp St Empty GroupGF := inferInstance

example : CrashRegistryG GroupGF Tag := inferInstance

/-- A crashed worker steps (to itself), so it is not stuck. -/
example (n : Nat) : PrimStep.Reducible (Exp.work n, false) :=
  ⟨[], .work n, false, [], .idle n, rfl⟩

end CrashGroup

end LantanaTest.Examples
