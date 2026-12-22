/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock2
public import Lantana.Budget.HeapLang.Lib.TicketLock2.Acquire
public import Lantana.Budget.HeapLang.Lib.TicketLock2.Specs

/-! # The starvation-free ticket lock, paid by units

The specifications of `Lantana.HeapLang.TicketLock2` with a unit of a depth in place of fuel of a
measure: those of `init` and `release` in `Lantana/Budget/HeapLang/Lib/TicketLock2/Specs.lean`,
that of `acquire` with its spin in `Acquire.lean`. The program, the ghost state, the invariant,
the handles, the token, the guarantees and the properties of the runs are the lock's: the unlock
obligation of a ticket carries the cost of `acquire` and the unit it returns. -/
