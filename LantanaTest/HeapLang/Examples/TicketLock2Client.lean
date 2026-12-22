/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2Client

/-! # Tests of the client of the starvation-free ticket lock

The program, and the closed theorems of `Lantana.HeapLang.Examples.TicketLock2Client`, which
depend on the standard axioms only. -/

namespace LantanaTest.HeapLang.Examples.TicketLock2Client
open Lantana.HeapLang Lantana.HeapLang.Examples.TicketLock2Client

/-- The client takes and releases a new lock, and returns `42`. -/
example : main = hl_val(λ _,
    let l := v(&TicketLock2.init) #();
    v(&TicketLock2.acquire) l;
    v(&TicketLock2.release) l;
    #42) := rfl

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.ticketLockClient_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ticketLockClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.ticketLockClient_safety_adequacy' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ticketLockClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.ticketLockClient_liveness_safety' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ticketLockClient_liveness_safety

end LantanaTest.HeapLang.Examples.TicketLock2Client
