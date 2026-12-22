/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.FlagClient

/-! # Tests of the client of the flag, paid by units

The closed theorems of `Lantana.HeapLang.Examples.FlagClient.Budgeted` depend on the standard
axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.FlagClient
open Lantana.HeapLang.Examples.FlagClient.Budgeted

/--
info: 'Lantana.HeapLang.Examples.FlagClient.Budgeted.gClient_of_isBehavior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gClient_of_isBehavior

/--
info: 'Lantana.HeapLang.Examples.FlagClient.Budgeted.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagClient.Budgeted.safety_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_of

/--
info: 'Lantana.HeapLang.Examples.FlagClient.Budgeted.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagClient.Budgeted.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.Budget.HeapLang.Examples.FlagClient
