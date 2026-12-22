/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.FlagStableClient

/-! # Tests of the client of the stable flag, paid by units

The closed theorems of `Lantana.HeapLang.Examples.FlagStableClient.Budgeted` depend on the
standard axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.FlagStableClient
open Lantana.HeapLang.Examples.FlagStableClient.Budgeted

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.Budgeted.flagClient_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.Budgeted.flagClient_flag_stays' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_flag_stays

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.Budgeted.flagClient_safety_of' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_safety_of

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.Budgeted.flagClient_safety_adequacy' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.Budgeted.flagClient_liveness_safety' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_liveness_safety

end LantanaTest.Budget.HeapLang.Examples.FlagStableClient
