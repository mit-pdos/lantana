/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueFlagStableClient

/-! # Tests of the client of the task queue over the stable flag

The program of `Lantana.HeapLang.Examples.TaskQueueFlagStableClient` is the one of the client of
the task queue, and the closed theorems depend on the standard axioms only. -/

namespace LantanaTest.HeapLang.Examples.TaskQueueFlagStableClient
open Lantana Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.TaskQueueFlagStableClient

/-- The initial pool is the task-queue client's: its main thread. -/
example : Examples.TaskQueueClient.tp0 = [hl(v(&Examples.TaskQueueClient.main) #())] := rfl

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_adequacy' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_flag_stays' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_flag_stays

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_safety_adequacy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_liveness_safety'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_liveness_safety

end LantanaTest.HeapLang.Examples.TaskQueueFlagStableClient
