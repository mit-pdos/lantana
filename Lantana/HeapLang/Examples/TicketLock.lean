/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock.Invariant
public import Lantana.HeapLang.Examples.TicketLock.Specs
public import Lantana.HeapLang.Examples.TicketLock.Acquire
public import Lantana.HeapLang.Examples.TicketLock.Guarantee

/-! # A ticket lock that can be deleted

The ticket lock of §7.1 of the paper. The lock is the pair `(next, curr)` of the next ticket and the
ticket served; `acquire` takes a ticket with `faa` and waits until `curr` reaches it, `release`
increments `curr`, and `delete` increments `curr` and frees both cells. The releasing thread
allocates the unlock obligation of the next ticket. `init_spec`, `acquire_spec`, `release_spec`
and `delete_spec` hold for a resource `R` of any rank `r`, the lock having rank `succ (succ r)`;
a lock that cannot be deleted (`isFairLockAlive`) makes release progress at the level of traces.
The parts are in `TicketLock/`: `Invariant` (program, ghost state, invariants), `Specs`,
`Acquire`, and `Guarantee` (guarantees and traces).

See `docs/paper-correspondence.md`, §6.
-/
