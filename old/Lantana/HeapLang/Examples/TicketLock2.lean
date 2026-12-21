/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2.Invariant
public import Lantana.HeapLang.Examples.TicketLock2.Specs
public import Lantana.HeapLang.Examples.TicketLock2.Guarantee

/-! # A starvation-free ticket lock

Each ticket comes with an unlock obligation, allocated by its acquiring thread, so that every
pending ticket is eventually served (`fairLock_starvationFree`). The lock cannot be deleted; it is
independent of the ticket lock of `Examples.TicketLock`. The acquiring fuel is at the layer
`aleph := succ ω`, as the proof only needs a layer above `ω`. The resource `R` has any rank `r`;
the invariant and the lock token have rank `succ r`, `isFairLock` has rank `succ (succ r)`. The
parts are in `TicketLock2/`: `Invariant` (program, ghost state, invariant), `Specs`, and
`Guarantee` (guarantees and traces).

See `docs/paper-correspondence.md`, §6.
-/
