/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TaskQueueFlagStableClient

/-! # Tests of the client of the task queue over the stable flag, paid by units

The closed theorems of `Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted` depend on
the standard axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.TaskQueueFlagStableClient
open Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted.taskQueueClient_adequacy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted.taskQueueClient_flag_stays'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_flag_stays

/--
info:
'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted.taskQueueClient_safety_adequacy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_safety_adequacy

/--
info:
'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted.taskQueueClient_liveness_safety'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taskQueueClient_liveness_safety

end LantanaTest.Budget.HeapLang.Examples.TaskQueueFlagStableClient
