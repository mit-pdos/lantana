# Declarations: `Examples/`

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `Examples/ArrayClient.lean` — 133 lines, 7 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Examples.ArrayClient.double` | def | 3 (examples 3) |  | keep· |  |
| 31 | `Examples.ArrayClient.arrayClient` | def | 2 (examples 2) |  | keep· |  |
| 41 | `Examples.ArrayClient.doubles` | abbrev | 1 (examples 1) |  | keep· |  |
| 48 | `Examples.ArrayClient.double_wp` | theorem | 1 (examples 1) |  | keep· |  |
| 60 | `Examples.ArrayClient.arrayClient_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 124 | `Examples.ArrayClient.arraySig` | abbrev | 1 (examples 1) | D | keep· |  |
| 127 | `Examples.ArrayClient.arrayClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/Callback.lean` — 128 lines, 13 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Examples.Callback.exchange` | abbrev | 2 (examples 2) | D | keep· |  |
| 33 | `Examples.Callback.skip` | def | 5 (examples 5) |  | keep· |  |
| 36 | `Examples.Callback.demo` | def | 2 (examples 2) |  | keep· |  |
| 45 | `Examples.Callback.taskN` | abbrev | 6 (examples 6) |  | keep· |  |
| 48 | `Examples.Callback.runs` | abbrev | 10 (examples 10) | D | keep· |  |
| 52 | `Examples.Callback.taskCell` | abbrev | 6 (examples 6) |  | keep· |  |
| 56 | `Examples.Callback.exchange_known` | theorem | 1 (examples 1) | D | keep· |  |
| 71 | `Examples.Callback.skip_known` | theorem | 2 (examples 2) |  | keep· |  |
| 77 | `Examples.Callback.demo_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 101 | `Examples.Callback.demo_adequate` | theorem | 0 | D | keep· |  |
| 106 | `Examples.Callback.keepN` | abbrev | 2 (examples 2) |  | keep· |  |
| 109 | `Examples.Callback.keep_known` | theorem | 1 (examples 1) |  | keep· |  |
| 118 | `Examples.Callback.keep_run` | theorem | 0 | D | keep· |  |

## `Examples/CounterClient.lean` — 71 lines, 5 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Examples.CounterClient.counterN` | abbrev | 1 (examples 1) |  | keep· |  |
| 29 | `Examples.CounterClient.counterClient` | def | 3 (examples 2, tests 1) |  | keep· |  |
| 39 | `Examples.CounterClient.counterClient_spec` | theorem | 2 (examples 1, tests 1) | D | keep· |  |
| 61 | `Examples.CounterClient.counterSig` | abbrev | 1 (examples 1) | D | keep· |  |
| 64 | `Examples.CounterClient.counterClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/EvenOdd.lean` — 234 lines, 16 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 31 | `Examples.EvenOdd.even` | abbrev | 7 (examples 7) |  | keep· |  |
| 35 | `Examples.EvenOdd.odd` | abbrev | 7 (examples 7) |  | keep· |  |
| 39 | `Examples.EvenOdd.parity` | def | 4 (examples 4) |  | keep· |  |
| 48 | `Examples.EvenOdd.parityN` | abbrev | 6 (examples 6) |  | keep· |  |
| 51 | `Examples.EvenOdd.cells` | abbrev | 14 (examples 14) | D | keep· |  |
| 56 | `Examples.EvenOdd.parityCall` | abbrev | 5 (examples 5) |  | keep· |  |
| 61 | `Examples.EvenOdd.parityAnswer` | abbrev | 1 (examples 1) |  | keep· |  |
| 66 | `Examples.EvenOdd.parityBody` | abbrev | 1 (examples 1) |  | keep· |  |
| 71 | `Examples.EvenOdd.parity_known` | theorem | 2 (examples 2) | D | keep· |  |
| 113 | `Examples.EvenOdd.even_known` | theorem | 1 (examples 1) | D | keep· |  |
| 118 | `Examples.EvenOdd.odd_known` | theorem | 0 |  | keep· |  |
| 123 | `Examples.EvenOdd.parity_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 145 | `Examples.EvenOdd.parity_adequate` | theorem | 0 | D | keep· |  |
| 150 | `Examples.EvenOdd.parity_total_known` | theorem | 1 (examples 1) | D | keep· |  |
| 205 | `Examples.EvenOdd.parity_total_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 228 | `Examples.EvenOdd.parity_terminates` | theorem | 0 | D | keep· |  |

## `Examples/LandinsKnot.lean` — 155 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Examples.LandinsKnot.factorial` | def | 8 (examples 8) | D | keep· |  |
| 31 | `Examples.LandinsKnot.factF` | def | 5 (examples 5) |  | keep· |  |
| 37 | `Examples.LandinsKnot.natPre` | abbrev | 3 (examples 3) |  | keep· |  |
| 41 | `Examples.LandinsKnot.factPost` | abbrev | 3 (examples 3) |  | keep· |  |
| 45 | `Examples.LandinsKnot.factF_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 78 | `Examples.LandinsKnot.main` | def | 4 (examples 4) |  | keep· |  |
| 81 | `Examples.LandinsKnot.main_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 93 | `Examples.LandinsKnot.main_adequate` | theorem | 0 | D | keep· |  |
| 98 | `Examples.LandinsKnot.natOf` | def | 4 (examples 4) |  | keep· |  |
| 103 | `Examples.LandinsKnot.factF_total_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 137 | `Examples.LandinsKnot.main_total_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 149 | `Examples.LandinsKnot.main_terminates` | theorem | 0 | D | keep· |  |

## `Examples/LockClient.lean` — 168 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 30 | `Examples.LockClient.cellBody` | abbrev | 4 (examples 4) |  | keep· |  |
| 34 | `Examples.LockClient.counterClient` | def | 3 (examples 3) |  | keep· |  |
| 44 | `Examples.LockClient.counterClient_spec` | theorem | 2 (examples 2) | D | keep· |  |
| 80 | `Examples.LockClient.runs` | abbrev | 4 (examples 4) | D | keep· |  |
| 84 | `Examples.LockClient.callbackCode` | abbrev | 1 (examples 1) |  | keep· |  |
| 88 | `Examples.LockClient.idle` | def | 3 (examples 3) |  | keep· |  |
| 91 | `Examples.LockClient.alloc` | def | 3 (examples 3) | D | keep· |  |
| 94 | `Examples.LockClient.callbackClient` | def | 3 (examples 3) |  | keep· |  |
| 104 | `Examples.LockClient.known_idle` | theorem | 1 (examples 1) |  | keep· |  |
| 110 | `Examples.LockClient.known_alloc` | theorem | 1 (examples 1) |  | keep· |  |
| 116 | `Examples.LockClient.callbackClient_spec` | theorem | 2 (examples 2) | D | keep· |  |
| 152 | `Examples.LockClient.lockSig` | abbrev | 5 (examples 5) | D | keep· |  |
| 155 | `Examples.LockClient.instLockLockSig` | instance | 3 (examples 3) |  | keep· |  |
| 157 | `Examples.LockClient.counterClient_adequate` | theorem | 0 | D | keep· |  |
| 161 | `Examples.LockClient.callbackClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/LockedCallback.lean` — 164 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 32 | `Examples.LockedCallback.tick` | abbrev | 2 (examples 2) |  | keep· |  |
| 38 | `Examples.LockedCallback.skip` | def | 3 (examples 3) |  | keep· |  |
| 41 | `Examples.LockedCallback.call` | def | 3 (examples 3) | D | keep· |  |
| 45 | `Examples.LockedCallback.ticks` | def | 2 (examples 2) |  | keep· |  |
| 65 | `Examples.LockedCallback.runs` | abbrev | 5 (examples 5) | D | keep· |  |
| 69 | `Examples.LockedCallback.counterCode` | abbrev | 4 (examples 4) | D | keep· |  |
| 73 | `Examples.LockedCallback.cellCode` | abbrev | 3 (examples 3) |  | keep· |  |
| 80 | `Examples.LockedCallback.skip_known` | theorem | 1 (examples 1) |  | keep· |  |
| 86 | `Examples.LockedCallback.tick_known` | theorem | 1 (examples 1) | D | keep· |  |
| 105 | `Examples.LockedCallback.call_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 118 | `Examples.LockedCallback.ticks_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 156 | `Examples.LockedCallback.ticks_adequate` | theorem | 0 | D | keep· |  |

## `Examples/NestedLocks.lean` — 154 lines, 9 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 31 | `Examples.NestedLocks.work` | def | 3 (examples 3) |  | keep· |  |
| 43 | `Examples.NestedLocks.replace` | def | 3 (examples 3) |  | keep· |  |
| 52 | `Examples.NestedLocks.nestedLocks` | def | 2 (examples 2) |  | keep· |  |
| 65 | `Examples.NestedLocks.counterCode` | abbrev | 4 (examples 4) | D | keep· |  |
| 69 | `Examples.NestedLocks.cellCode` | abbrev | 3 (examples 3) |  | keep· |  |
| 77 | `Examples.NestedLocks.work_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 99 | `Examples.NestedLocks.replace_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 117 | `Examples.NestedLocks.nestedLocks_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 146 | `Examples.NestedLocks.nestedLocks_adequate` | theorem | 0 | D | keep· |  |

## `Examples/ParClient.lean` — 83 lines, 7 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Examples.ParClient.contribN` | abbrev | 1 (examples 1) |  | keep· |  |
| 31 | `Examples.ParClient.parClient` | def | 2 (examples 2) |  | keep· |  |
| 41 | `Examples.ParClient.ccounter_split` | theorem | 1 (examples 1) |  | keep· |  |
| 46 | `Examples.ParClient.ccounter_join` | theorem | 1 (examples 1) |  | keep· |  |
| 53 | `Examples.ParClient.parClient_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 74 | `Examples.ParClient.parSig` | abbrev | 1 (examples 1) | D | keep· |  |
| 77 | `Examples.ParClient.parClient_adequate` | theorem | 0 |  | keep· |  |

## `Examples/ReadOnlyCell.lean` — 60 lines, 3 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Examples.ReadOnlyCell.readOnlyCell` | def | 2 (examples 2) |  | keep· |  |
| 33 | `Examples.ReadOnlyCell.readOnlyCell_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 54 | `Examples.ReadOnlyCell.readOnlyCell_adequate` | theorem | 0 |  | keep· |  |

## `Examples/RecursiveMailbox.lean` — 185 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Examples.RecursiveMailbox.mailN` | abbrev | 7 (examples 7) |  | keep· |  |
| 34 | `Examples.RecursiveMailbox.mailboxes` | abbrev | 16 (examples 13, tests 3) | D | keep· |  |
| 42 | `Examples.RecursiveMailbox.mailboxForm` | abbrev | 4 (examples 4) |  | keep· |  |
| 46 | `Examples.RecursiveMailbox.mailboxAlgebra` | def | 10 (examples 8, tests 2) | D | keep· |  |
| 54 | `Examples.RecursiveMailbox.mailboxes_algebraFor` | instance | 2 (examples 1, tests 1) | D | keep· |  |
| 65 | `Examples.RecursiveMailbox.mailboxCode` | abbrev | 6 (examples 6) | D | keep· |  |
| 69 | `Examples.RecursiveMailbox.isMailbox` | abbrev | 5 (examples 5) |  | keep· |  |
| 73 | `Examples.RecursiveMailbox.mailboxCode_means` | instance | 3 (examples 3) | D | keep· |  |
| 87 | `Examples.RecursiveMailbox.newMailbox_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 99 | `Examples.RecursiveMailbox.send_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 115 | `Examples.RecursiveMailbox.take_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 142 | `Examples.RecursiveMailbox.mailClient` | def | 2 (examples 2) |  | keep· |  |
| 154 | `Examples.RecursiveMailbox.mailClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 175 | `Examples.RecursiveMailbox.mailboxSig` | abbrev | 1 (examples 1) | D | keep· |  |
| 178 | `Examples.RecursiveMailbox.mailClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/Reentrant.lean` — 82 lines, 6 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Examples.Reentrant.count` | def | 3 (examples 3) |  | keep· |  |
| 30 | `Examples.Reentrant.step` | def | 3 (examples 3) | D | keep· |  |
| 35 | `Examples.Reentrant.count_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 53 | `Examples.Reentrant.step_known` | theorem | 1 (examples 1) | D | keep· |  |
| 65 | `Examples.Reentrant.step_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 75 | `Examples.Reentrant.step_adequate` | theorem | 0 | D | keep· |  |

## `Examples/RwLockClient.lean` — 152 lines, 11 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 30 | `Examples.RwLockClient.evenCell` | abbrev | 3 (examples 3) |  | keep· |  |
| 34 | `Examples.RwLockClient.evenCell_fractional` | instance | 1 (examples 1) |  | keep· |  |
| 53 | `Examples.RwLockClient.reader` | def | 3 (examples 3) |  | keep· |  |
| 58 | `Examples.RwLockClient.writer` | def | 3 (examples 3) |  | keep· |  |
| 62 | `Examples.RwLockClient.rwClient` | def | 2 (examples 2) |  | keep· |  |
| 74 | `Examples.RwLockClient.reader_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 89 | `Examples.RwLockClient.writer_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 106 | `Examples.RwLockClient.rwClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 138 | `Examples.RwLockClient.rwLockSig` | abbrev | 2 (examples 2) | D | keep· |  |
| 142 | `Examples.RwLockClient.instRwLockRwLockSig` | instance | 1 (examples 1) |  | keep· |  |
| 144 | `Examples.RwLockClient.rwClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/SentHandles.lean` — 158 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 35 | `Examples.SentHandles.sendLock` | def | 3 (examples 3) |  | keep· |  |
| 45 | `Examples.SentHandles.bitCode` | abbrev | 2 (examples 2) |  | keep· |  |
| 49 | `Examples.SentHandles.lockedCell` | abbrev | 1 (examples 1) |  | keep· |  |
| 53 | `Examples.SentHandles.sendLock_spec` | theorem | 2 (examples 2) |  | keep· |  |
| 95 | `Examples.SentHandles.sendLock_adequate` | theorem | 0 | D | keep· |  |
| 99 | `Examples.SentHandles.sendLock_ticket_adequate` | theorem | 0 |  | keep· |  |
| 105 | `Examples.SentHandles.answer` | def | 2 (examples 2) |  | keep· |  |
| 108 | `Examples.SentHandles.sendJoin` | def | 2 (examples 2) |  | keep· |  |
| 117 | `Examples.SentHandles.spawnN` | abbrev | 2 (examples 2) |  | keep· |  |
| 120 | `Examples.SentHandles.joinCode` | abbrev | 1 (examples 1) |  | keep· |  |
| 124 | `Examples.SentHandles.sendJoin_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 151 | `Examples.SentHandles.sendJoin_adequate` | theorem | 0 | D | keep· |  |

## `Examples/StoredTask.lean` — 174 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Examples.StoredTask.storeSelf` | abbrev | 2 (examples 2) |  | keep· |  |
| 33 | `Examples.StoredTask.callCell` | abbrev | 2 (examples 2) |  | keep· |  |
| 37 | `Examples.StoredTask.storer` | def | 3 (examples 3) |  | keep· |  |
| 41 | `Examples.StoredTask.mainPar` | def | 2 (examples 2) |  | keep· |  |
| 48 | `Examples.StoredTask.storeSelf_known` | theorem | 1 (examples 1) |  | keep· |  |
| 62 | `Examples.StoredTask.callCell_known` | theorem | 1 (examples 1) |  | keep· |  |
| 78 | `Examples.StoredTask.storer_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 107 | `Examples.StoredTask.mainPar_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 134 | `Examples.StoredTask.mainPar_adequate` | theorem | 0 | D | keep· |  |
| 139 | `Examples.StoredTask.loopF` | def | 3 (examples 3) |  | keep· |  |
| 142 | `Examples.StoredTask.loop` | def | 2 (examples 2) |  | keep· |  |
| 145 | `Examples.StoredTask.trueCode` | abbrev | 2 (examples 2) |  | keep· |  |
| 148 | `Examples.StoredTask.loopF_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 160 | `Examples.StoredTask.loop_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 168 | `Examples.StoredTask.loop_adequate` | theorem | 0 |  | keep· |  |

## `Examples/TaskQueue/Clients.lean` — 181 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 34 | `Examples.TaskQueue.Clients.twice` | def | 3 (examples 3) | D | keep· |  |
| 38 | `Examples.TaskQueue.Clients.repeatInc` | def | 3 (examples 3) |  | keep· |  |
| 42 | `Examples.TaskQueue.Clients.through` | def | 3 (examples 3) |  | keep· |  |
| 45 | `Examples.TaskQueue.Clients.through_known` | theorem | 1 (examples 1) |  | keep· |  |
| 56 | `Examples.TaskQueue.Clients.twice_known` | theorem | 1 (examples 1) | D | keep· |  |
| 63 | `Examples.TaskQueue.Clients.repeatInc_known` | theorem | 1 (examples 1) | D | keep· |  |
| 78 | `Examples.TaskQueue.Clients.application` | def | 3 (examples 3) |  | keep· |  |
| 86 | `Examples.TaskQueue.Clients.application_spec` | theorem | 2 (examples 2) | D | keep· |  |
| 113 | `Examples.TaskQueue.Clients.member` | def | 6 (examples 6) |  | keep· |  |
| 120 | `Examples.TaskQueue.Clients.memberBody` | abbrev | 2 (examples 2) |  | keep· |  |
| 128 | `Examples.TaskQueue.Clients.member_beta` | theorem | 1 (examples 1) |  | keep· |  |
| 133 | `Examples.TaskQueue.Clients.pairArg` | abbrev | 2 (examples 2) |  | keep· |  |
| 137 | `Examples.TaskQueue.Clients.member_known` | theorem | 1 (examples 1) | D | keep· |  |
| 153 | `Examples.TaskQueue.Clients.pairMain` | def | 3 (examples 3) |  | keep· |  |
| 160 | `Examples.TaskQueue.Clients.pairMain_spec` | theorem | 2 (examples 2) | D | keep· |  |

## `Examples/TaskQueue/Closed.lean` — 54 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Examples.TaskQueue.Closed.queueSig` | abbrev | 5 (examples 5) | D | keep· |  |
| 29 | `Examples.TaskQueue.Closed.instLockQueueSig` | instance | 1 (examples 1) |  | keep· |  |
| 31 | `Examples.TaskQueue.Closed.instTaskQueueQueueSig` | instance | 2 (examples 2) |  | keep· |  |
| 33 | `Examples.TaskQueue.Closed.application_adequate_queue` | theorem | 0 | D | keep· |  |
| 37 | `Examples.TaskQueue.Closed.pairMain_adequate_queue` | theorem | 0 |  | keep· |  |
| 42 | `Examples.TaskQueue.Closed.instTaskQueueHeapSigUnitULiftNoneOmega` | instance | 2 (examples 2) |  | keep· |  |
| 44 | `Examples.TaskQueue.Closed.application_adequate_mailbox` | theorem | 0 | D | keep· |  |
| 48 | `Examples.TaskQueue.Closed.pairMain_adequate_mailbox` | theorem | 0 |  | keep· |  |

## `Examples/Twice.lean` — 263 lines, 26 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Examples.Twice.twice` | def | 13 (examples 13) | D | keep· |  |
| 34 | `Examples.Twice.twice_spec` | theorem | 3 (examples 3) | D | keep· |  |
| 49 | `Examples.Twice.incr` | def | 9 (examples 9) |  | keep· |  |
| 52 | `Examples.Twice.addTwo` | def | 3 (examples 3) |  | keep· |  |
| 55 | `Examples.Twice.incr_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 65 | `Examples.Twice.addTwo_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 77 | `Examples.Twice.twiceClient` | def | 2 (examples 2) |  | keep· |  |
| 80 | `Examples.Twice.twiceClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 95 | `Examples.Twice.twiceClient_adequate` | theorem | 0 | D | keep· |  |
| 101 | `Examples.Twice.tick` | abbrev | 0 |  | keep· |  |
| 105 | `Examples.Twice.tickClient` | def | 2 (examples 2) |  | keep· |  |
| 108 | `Examples.Twice.tickClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 124 | `Examples.Twice.tickClient_adequate` | theorem | 0 |  | keep· |  |
| 133 | `Examples.Twice.twiceClaim` | abbrev | 5 (examples 5) |  | keep· |  |
| 141 | `Examples.Twice.twice_known` | theorem | 2 (examples 2) | D | keep· |  |
| 152 | `Examples.Twice.twiceN` | abbrev | 1 (examples 1) |  | keep· |  |
| 155 | `Examples.Twice.twiceCell` | abbrev | 1 (examples 1) |  | keep· |  |
| 162 | `Examples.Twice.intStage` | abbrev | 4 (examples 4) |  | keep· |  |
| 165 | `Examples.Twice.incr_known` | theorem | 2 (examples 2) |  | keep· |  |
| 173 | `Examples.Twice.twice_known_above` | theorem | 1 (examples 1) | D | keep· |  |
| 190 | `Examples.Twice.aboveClient` | def | 2 (examples 2) |  | keep· |  |
| 193 | `Examples.Twice.aboveClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 205 | `Examples.Twice.aboveClient_adequate` | theorem | 0 | D | keep· |  |
| 209 | `Examples.Twice.storedClient` | def | 2 (examples 2) |  | keep· |  |
| 213 | `Examples.Twice.storedClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 257 | `Examples.Twice.storedClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/TwoLocks.lean` — 129 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Examples.TwoLocks.ticketSig` | abbrev | 5 (examples 5) | D | keep· |  |
| 31 | `Examples.TwoLocks.instLockTicketSig` | instance | 3 (examples 3) |  | keep· |  |
| 33 | `Examples.TwoLocks.counterClient_ticket_adequate` | theorem | 0 |  | keep· |  |
| 37 | `Examples.TwoLocks.callbackClient_ticket_adequate` | theorem | 0 |  | keep· |  |
| 45 | `Examples.TwoLocks.twoLockClient` | def | 2 (examples 2) |  | keep· |  |
| 62 | `Examples.TwoLocks.twoLockClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 115 | `Examples.TwoLocks.twoLockSig` | abbrev | 3 (examples 3) | D | keep· |  |
| 120 | `Examples.TwoLocks.twoLockClient_adequate` | theorem | 0 | D | keep· |  |
