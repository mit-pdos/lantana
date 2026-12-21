/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.FlagFork
public import Lantana.Budget.HeapLang.Examples.FlagClient
public import Lantana.Budget.HeapLang.Examples.Coin
public import Lantana.Budget.HeapLang.Examples.CertDischarge
public import Lantana.Budget.HeapLang.Examples.FlagStableClient
public import Lantana.Budget.HeapLang.Examples.HandoffClient
public import Lantana.Budget.HeapLang.Examples.HandoffFlagStableClient
public import Lantana.Budget.HeapLang.Examples.TicketLock2Client
public import Lantana.Budget.HeapLang.Examples.TicketLock2IfaceContended
public import Lantana.Budget.HeapLang.Examples.Nondet
public import Lantana.Budget.HeapLang.Examples.ExtendedInt
public import Lantana.Budget.HeapLang.Examples.TicketLock
public import Lantana.Budget.HeapLang.Examples.TicketLockMono
public import Lantana.Budget.HeapLang.Examples.TaskQueueClient
public import Lantana.Budget.HeapLang.Examples.TaskQueueFlagStableClient

/-! # The budgeted HeapLang examples

The file builds every budgeted HeapLang example. The tests of the gas tactics are
`LantanaTest/Budget/HeapLang/Tactics.lean`. -/
