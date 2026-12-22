/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock2.Acquire
public import Lantana.HeapLang.Lib.TicketLock2.Guarantee
public import Lantana.HeapLang.Lib.TicketLock2.Specs

/-! # A starvation-free ticket lock

Each ticket comes with an unlock obligation, allocated by its acquiring thread, so that every
pending ticket is eventually served (`fairLock_starvationFree`). The lock cannot be deleted. The
acquiring fuel is at the layer `ℓ + aleph`, `aleph := succ ω`, as the proof only needs a layer
above `ℓ + ω`. The program, the ghost state and the invariant are in
`Lantana/HeapLang/Lib/TicketLock2/Invariant.lean`, the guarantees and the properties of the runs
in `Guarantee.lean`, the specifications of `init` and `release` in `Specs.lean`, the
specification of `acquire` in `Acquire.lean`. -/
