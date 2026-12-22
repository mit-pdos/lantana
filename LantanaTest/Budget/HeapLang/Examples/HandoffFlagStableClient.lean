/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.HandoffFlagStableClient

/-! # Tests of the client of the hand-off over the stable flag, paid by units

The closed theorems of `Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted` depend on the
standard axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.HandoffFlagStableClient
open Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted.handoffClient_adequacy' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted.handoffClient_flag_stays' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_flag_stays

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted.handoffClient_safety_adequacy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted.handoffClient_liveness_safety'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_liveness_safety

end LantanaTest.Budget.HeapLang.Examples.HandoffFlagStableClient
