/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TicketLock2Contended

/-! # Tests of the contended client of the starvation-free ticket lock, paid by units

The closed theorems of `Lantana.HeapLang.Examples.TicketLock2Contended.Budgeted` depend on the
standard axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.TicketLock2Contended
open Lantana.HeapLang.Examples.TicketLock2Contended.Budgeted

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Contended.Budgeted.contendedClient_adequacy' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contendedClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Contended.Budgeted.contendedClient_safety_adequacy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contendedClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Contended.Budgeted.contendedClient_liveness_safety'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contendedClient_liveness_safety

end LantanaTest.Budget.HeapLang.Examples.TicketLock2Contended
