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
public import LantanaTest.HeapLang.ExamplesAdequacy
public import LantanaTest.HeapLang.ExamplesCoin
public import LantanaTest.HeapLang.ExamplesQueue
public import LantanaTest.HeapLang.ExamplesTicketLock
public import LantanaTest.HeapLang.ExamplesTicketLock2
public import LantanaTest.HeapLang.ExamplesTicketLockMono
public import LantanaTest.HeapLang.FlagInterface
public import LantanaTest.HeapLang.QueueClaims
public import LantanaTest.HeapLang.QueueClient
public import LantanaTest.HeapLang.QueueClaimsClient
public import LantanaTest.HeapLang.QueueProviders

/-! The tests of HeapLang: the language (`Language`), its program logic (`Laws`, `Coind`, and at
a call specification `SpecRules`), its declared fairness assumptions (`FairnessDecl`) and its
examples (`Examples`, `ExamplesAdequacy`, `ExamplesCoin`, `ExamplesQueue`, `ExamplesTicketLock`,
`ExamplesTicketLock2`, `ExamplesTicketLockMono`), a client against the specification of `Flag.set`
(`FlagInterface`), and the task queue with stored claims, its reentrant client at a knowledge
(`QueueClaims`, `QueueClient`), at what is known (`QueueClaimsClient`) and with providers that
only submit (`QueueProviders`). -/
