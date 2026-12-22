/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TicketLock2Client

/-! # Tests of the client of the starvation-free ticket lock, paid by units

The closed theorems of `Lantana.HeapLang.Examples.TicketLock2Client.Budgeted` depend on the
standard axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.TicketLock2Client
open Lantana.HeapLang.Examples.TicketLock2Client.Budgeted

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.Budgeted.ticketLockClient_adequacy' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ticketLockClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.Budgeted.ticketLockClient_safety_adequacy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ticketLockClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.Budgeted.ticketLockClient_liveness_safety'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ticketLockClient_liveness_safety

end LantanaTest.Budget.HeapLang.Examples.TicketLock2Client
