/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Queue.Guarantee
public import Lantana.HeapLang.Lib.Queue.Specs

/-! # The queue

A queue protected by the ticket lock, which cannot be deleted, whose elements carry obligations:
while an element is in the queue its obligations are children of the worker's inbox. The program,
the ghost state, the invariant and its changes are in `Lantana/HeapLang/Lib/Queue/Invariant.lean`,
the guarantees and the properties of the runs in `Guarantee.lean`, the specifications of `init`,
`enqueue` and `dequeue` in `Specs.lean`. -/
