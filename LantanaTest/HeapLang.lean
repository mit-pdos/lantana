/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.HeapLang.Instances
public import LantanaTest.HeapLang.Laws
public import LantanaTest.HeapLang.Examples.TaskQueue
public import LantanaTest.HeapLang.Loops
public import LantanaTest.HeapLang.SpecRules
public import LantanaTest.HeapLang.Fairness
public import LantanaTest.HeapLang.Examples
public import LantanaTest.HeapLang.Examples.TicketLock
public import LantanaTest.HeapLang.Examples.Queue
public import LantanaTest.HeapLang.Examples.Flag

/-! The tests of HeapLang: its instances (`Instances`), its program logic (`Laws`, `Loops`, and
at a call specification `SpecRules`), its declared fairness assumptions (`Fairness`), and its
examples (`Examples`, with the ticket locks, the queues, a client against the specification of
`Flag.set` and a client of the task queue under `Examples/`). -/
