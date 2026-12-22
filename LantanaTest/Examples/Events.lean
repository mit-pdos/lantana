/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.Events

/-! # Tests of the language whose steps emit events

At the closed world the parts of the standard core are found by instance search; the events of
the counter and of its run compute; the end-to-end theorem applies to the run of the counter,
with the standard axioms only. See `Lantana/Examples/Events/`. -/

@[expose] public noncomputable section

namespace LantanaTest.Examples.Events

open NoStepIndex NoStepIndex.Formula Lantana Lantana.Events

example : Handles level := inferInstance

example : Connectives level Standard.El := inferInstance

example : theory.PreservesFits := inferInstance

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

/--
info: 'Lantana.Events.adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

end LantanaTest.Examples.Events
