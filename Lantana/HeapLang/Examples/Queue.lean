/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Queue.Defs
public import Lantana.HeapLang.Examples.Queue.Specs
public import Lantana.HeapLang.Examples.Queue.Guarantee

/-! # A queue protected by a ticket lock, whose elements carry obligations

The queue of §7.2 of the paper, after Iron's queue and Transfinite Iris's `eventloop.v`, protected
by the ticket lock of `Lantana.HeapLang.Examples.TicketLock` (which cannot be deleted:
`isFairLockAlive`). `enqueue q x` appends `x`, `dequeue q` removes the head (`none` when empty).
Each element `x` comes with a set `B` of obligations and the client's resource `φ x B`, of one
rank `s` for all elements. While the element is in the queue its obligations are children of the
inbox of the worker, an obligation the worker owns (`worker γ g`). The parts are in `Queue/`:
`Defs` (program, ghost state, invariants), `Specs`, and `Guarantee` (guarantees and traces).

See `docs/paper-correspondence.md`, §6.
-/
