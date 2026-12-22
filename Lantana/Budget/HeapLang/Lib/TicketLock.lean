/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock
public import Lantana.Budget.HeapLang.Lib.TicketLock.Acquire
public import Lantana.Budget.HeapLang.Lib.TicketLock.Specs

/-! # The ticket lock, paid by units

The specifications of `Lantana.HeapLang.TicketLock` with a unit of a depth in place of fuel of a
measure: those of `init`, `release` and `delete` in
`Lantana/Budget/HeapLang/Lib/TicketLock/Specs.lean`, that of `acquire` in `Acquire.lean`. The
program, the ghost state, the invariant, the handles, the token, the guarantees and the properties
of the runs are the ticket lock's: the invariant gives the next owner the fuel that its ticket
records, and `acquire` records a unit of the depth its caller chooses. -/
