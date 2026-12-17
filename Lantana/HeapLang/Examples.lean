/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Lib
public import Lantana.HeapLang.Examples.World
public import Lantana.HeapLang.Examples.Flag
public import Lantana.HeapLang.Examples.FlagStable
public import Lantana.HeapLang.Examples.FlagSpec
public import Lantana.HeapLang.Examples.Nondet
public import Lantana.HeapLang.Examples.FlagFork
public import Lantana.HeapLang.Examples.FlagClient
public import Lantana.HeapLang.Examples.Coin
public import Lantana.HeapLang.Examples.Handoff
public import Lantana.HeapLang.Examples.HandoffClient
public import Lantana.HeapLang.Examples.CertDischarge
public import Lantana.HeapLang.Examples.NonstrictMove
public import Lantana.HeapLang.Examples.Paradox
public import Lantana.HeapLang.Examples.FlagStableClient
public import Lantana.HeapLang.Examples.HandoffFlagStableClient
public import Lantana.HeapLang.Examples.ExtendedInt
public import Lantana.HeapLang.Examples.TicketLock
public import Lantana.HeapLang.Examples.TicketLock2
public import Lantana.HeapLang.Examples.TicketLock2Client
public import Lantana.HeapLang.Examples.TicketLock2Iface
public import Lantana.HeapLang.Examples.TicketLock2IfaceClient
public import Lantana.HeapLang.Examples.TicketLock2IfaceContended
public import Lantana.HeapLang.Examples.TicketLockMono
public import Lantana.HeapLang.Examples.Queue
public import Lantana.HeapLang.Examples.Task
public import Lantana.HeapLang.Examples.TaskClaims
public import Lantana.HeapLang.Examples.TaskQueue
public import Lantana.HeapLang.Examples.TaskQueueClient
public import Lantana.HeapLang.Examples.TaskQueueFlagStableClient
public import Lantana.HeapLang.Examples.QueueEnvelope
public import Lantana.HeapLang.Examples.QueueClient
public import Lantana.HeapLang.Examples.QueueProviders
public import Lantana.HeapLang.Examples.QueueClaims
public import Lantana.HeapLang.Examples.QueueClaimsClient

/-! # The examples of HeapLang: the case studies of the paper, their clients and their libraries

The flags (`Flag`, `FlagStable`, the interface `FlagSpec`) and their clients (`FlagClient`, `Coin`,
`FlagFork`, `Nondet`, `CertDischarge`, and the `…FlagStableClient` routes); the handoff cell and
the task queue with their clients (`Handoff`, `Queue`, `TaskQueue`, `QueueEnvelope` and the queue
routes); the ticket locks (`TicketLock`, `TicketLock2`, `TicketLockMono`, `TicketLock2Iface`) and
their clients; the witnesses of limits (`NonstrictMove`, `Paradox`, `Flag.flagRun`). `World` and
`Cameras` give the closed world. See `docs/paper-correspondence.md`, §6. -/
