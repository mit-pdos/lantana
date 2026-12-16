/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TicketLock.Invariant
public import Lantana.Budget.HeapLang.Examples.TicketLock.Specs
public import Lantana.Budget.HeapLang.Examples.TicketLock.Acquire
public import Lantana.Budget.HeapLang.Examples.TicketLock.Guarantee

/-! # A ticket lock that can be deleted, with units

The specifications `init_spec`, `release_spec`, `delete_spec` and `acquire_spec` of
`Lantana.HeapLang.Examples.TicketLock` with `Budget.unit` in place of a measure. The next owner's
unlock obligation holds one unit of fuel (`nextOwner`), so the lock invariant and `isFairLock` are
restated, and `acquire` returns one unit at the lock's layer. The loop of `acquire` is a clock on
the tickets ahead whose passes are waits for the holder; the waiting container has its own gas.
The parts are in `TicketLock/`: `Invariant`, `Specs`, `Acquire` and `Guarantee`.

See `docs/budget.md`, §8.
-/
