/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2Contended

/-! # Tests of the contended client of the starvation-free ticket lock

The program, and the closed theorems of `Lantana.HeapLang.Examples.TicketLock2Contended`, which
depend on the standard axioms only. -/

namespace LantanaTest.HeapLang.Examples.TicketLock2Contended
open Lantana.HeapLang Lantana.HeapLang.Examples.TicketLock2Contended

/-- The client forks a worker that takes and releases the lock, takes and releases it itself, and
returns `42`. -/
example : main = hl_val(λ _,
    let l := v(&TicketLock2.init) #();
    fork(v(&TicketLock2.acquire) l; v(&TicketLock2.release) l);
    v(&TicketLock2.acquire) l;
    v(&TicketLock2.release) l;
    #42) := rfl

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Contended.contendedClient_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contendedClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Contended.contendedClient_safety_adequacy' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contendedClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Contended.contendedClient_liveness_safety' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contendedClient_liveness_safety

end LantanaTest.HeapLang.Examples.TicketLock2Contended
