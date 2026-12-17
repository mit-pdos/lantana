/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.HeapLang.Language
public import LantanaTest.HeapLang.Laws
public import LantanaTest.HeapLang.TaskQueueUse
public import LantanaTest.HeapLang.Loops
public import LantanaTest.HeapLang.SpecRules
public import LantanaTest.HeapLang.FairnessDecl
public import LantanaTest.HeapLang.Examples
public import LantanaTest.HeapLang.Examples.TicketLock
public import LantanaTest.HeapLang.Examples.Queue
public import LantanaTest.HeapLang.FlagInterface

/-! The tests of HeapLang: the language (`Language`), its program logic (`Laws`, `Loops`, and at a
call specification `SpecRules`), its declared fairness assumptions (`FairnessDecl`), its
examples (`Examples`, `Examples.TicketLock`, `Examples.Queue`), a client against the
specification of `Flag.set` (`FlagInterface`) and a client of the task queue
(`TaskQueueUse`). -/
