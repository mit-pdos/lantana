/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Acquire
public import Lantana.HeapLang.Lib.TicketLock.Guarantee
public import Lantana.HeapLang.Lib.TicketLock.Specs

/-! # The ticket lock

A fair lock: a thread takes a ticket and waits until it is served. The program, the ghost state
and the invariant are in `Lantana/HeapLang/Lib/TicketLock/Invariant.lean`, the guarantees and the
properties of the runs in `Guarantee.lean`, the specifications of `init`, `release` and `delete`
in `Specs.lean`, the specification of `acquire` in `Acquire.lean`. -/
