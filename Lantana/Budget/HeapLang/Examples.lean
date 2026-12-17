/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.Flag
public import Lantana.Budget.HeapLang.Examples.FlagClient
public import Lantana.Budget.HeapLang.Examples.FlagFork
public import Lantana.Budget.HeapLang.Examples.Coin
public import Lantana.Budget.HeapLang.Examples.CertDischarge
public import Lantana.Budget.HeapLang.Examples.FlagStable
public import Lantana.Budget.HeapLang.Examples.FlagSpec
public import Lantana.Budget.HeapLang.Examples.FlagStableClient
public import Lantana.Budget.HeapLang.Examples.ExtendedInt
public import Lantana.Budget.HeapLang.Examples.Handoff
public import Lantana.Budget.HeapLang.Examples.Nondet
public import Lantana.Budget.HeapLang.Examples.HandoffClient
public import Lantana.Budget.HeapLang.Examples.HandoffFlagStableClient
public import Lantana.Budget.HeapLang.Examples.TicketLock
public import Lantana.Budget.HeapLang.Examples.TicketLockMono
public import Lantana.Budget.HeapLang.Examples.TicketLock2
public import Lantana.Budget.HeapLang.Examples.TicketLock2Client
public import Lantana.Budget.HeapLang.Examples.TicketLock2Iface
public import Lantana.Budget.HeapLang.Examples.TicketLock2IfaceClient
public import Lantana.Budget.HeapLang.Examples.TicketLock2IfaceContended
public import Lantana.Budget.HeapLang.Examples.Queue
public import Lantana.Budget.HeapLang.Examples.Task
public import Lantana.Budget.HeapLang.Examples.TaskClaims
public import Lantana.Budget.HeapLang.Examples.TaskQueue
public import Lantana.Budget.HeapLang.Examples.TaskQueueClient
public import Lantana.Budget.HeapLang.Examples.TaskQueueFlagStableClient

/-! # The examples of HeapLang with units in place of measures

The ported examples: each restates, in the namespace `Budgeted` of the plain example, the
declarations that name a measure, with a unit of a depth or a paid cost in its place, and reuses
the others.  See `docs/budget.md`, §8. -/
