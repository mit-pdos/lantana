# Declarations: `Examples/`

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `Examples/ArrayClient.lean` — 133 lines, 7 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Examples.ArrayClient.double` | def | 3 (examples 3) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 31 | `Examples.ArrayClient.arrayClient` | def | 2 (examples 2) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 41 | `Examples.ArrayClient.doubles` | abbrev | 1 (examples 1) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 48 | `Examples.ArrayClient.double_wp` | theorem | 1 (examples 1) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 60 | `Examples.ArrayClient.arrayClient_spec` | theorem | 1 (examples 1) | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 124 | `Examples.ArrayClient.arraySig` | abbrev | 1 (examples 1) | D | move | a closing signature: beside the library whose ghost state it adds (E2) |
| 127 | `Examples.ArrayClient.arrayClient_adequate` | theorem | 0 | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |

## `Examples/Callback.lean` — 128 lines, 13 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Examples.Callback.exchange` | abbrev | 2 (examples 2) | D | keep· |  |
| 33 | `Examples.Callback.skip` | def | 5 (examples 5) |  | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 36 | `Examples.Callback.demo` | def | 2 (examples 2) |  | keep· |  |
| 45 | `Examples.Callback.taskN` | abbrev | 7 (examples 6, tests 1) |  | keep· |  |
| 48 | `Examples.Callback.runs` | abbrev | 12 (examples 10, tests 2) | D | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 52 | `Examples.Callback.taskCell` | abbrev | 7 (examples 6, tests 1) |  | keep· |  |
| 56 | `Examples.Callback.exchange_known` | theorem | 1 (examples 1) | D | keep· |  |
| 71 | `Examples.Callback.skip_known` | theorem | 2 (examples 2) |  | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 77 | `Examples.Callback.demo_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 101 | `Examples.Callback.demo_adequate` | theorem | 0 | D | keep· |  |
| 106 | `Examples.Callback.keepN` | abbrev | 2 (examples 2) |  | drop | no program, not closed; `keep_run` has no user (E10); used only by `Examples.Callback.keep_known`, `Examples.Callback.keep_run`, dropped too |
| 109 | `Examples.Callback.keep_known` | theorem | 1 (examples 1) |  | drop | no program, not closed; `keep_run` has no user (E10); used only by `Examples.Callback.keep_run`, dropped too |
| 118 | `Examples.Callback.keep_run` | theorem | 0 | D | drop | no program, not closed; `keep_run` has no user (E10) |

## `Examples/CounterClient.lean` — 71 lines, 5 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Examples.CounterClient.counterN` | abbrev | 1 (examples 1) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 29 | `Examples.CounterClient.counterClient` | def | 3 (examples 2, tests 1) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 39 | `Examples.CounterClient.counterClient_spec` | theorem | 2 (examples 1, tests 1) | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 61 | `Examples.CounterClient.counterSig` | abbrev | 1 (examples 1) | D | move | a closing signature: beside the library whose ghost state it adds (E2) |
| 64 | `Examples.CounterClient.counterClient_adequate` | theorem | 0 | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |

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
| 118 | `Examples.EvenOdd.odd_known` | theorem | 0 |  | drop | no user (E10) |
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
| 80 | `Examples.LockClient.runs` | abbrev | 4 (examples 4) | D | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 84 | `Examples.LockClient.callbackCode` | abbrev | 1 (examples 1) |  | keep· |  |
| 88 | `Examples.LockClient.idle` | def | 3 (examples 3) |  | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 91 | `Examples.LockClient.alloc` | def | 3 (examples 3) | D | keep· |  |
| 94 | `Examples.LockClient.callbackClient` | def | 3 (examples 3) |  | keep· |  |
| 104 | `Examples.LockClient.known_idle` | theorem | 1 (examples 1) |  | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 110 | `Examples.LockClient.known_alloc` | theorem | 1 (examples 1) |  | rename | `X_known` in every other file: `alloc_known` (E10) |
| 116 | `Examples.LockClient.callbackClient_spec` | theorem | 2 (examples 2) | D | keep· |  |
| 152 | `Examples.LockClient.lockSig` | abbrev | 5 (examples 5) | D | move | a closing signature: beside the library whose ghost state it adds (E2) |
| 155 | `Examples.LockClient.instLockLockSig` | instance | 3 (examples 3) |  | decide | a global anonymous instance that chooses an implementation: name it in the closing statement, or make it local (E6) |
| 157 | `Examples.LockClient.counterClient_adequate` | theorem | 0 | D | keep· |  |
| 161 | `Examples.LockClient.callbackClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/LockedCallback.lean` — 164 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 32 | `Examples.LockedCallback.tick` | abbrev | 2 (examples 2) |  | keep· |  |
| 38 | `Examples.LockedCallback.skip` | def | 3 (examples 3) |  | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 41 | `Examples.LockedCallback.call` | def | 3 (examples 3) | D | keep· |  |
| 45 | `Examples.LockedCallback.ticks` | def | 2 (examples 2) |  | keep· |  |
| 65 | `Examples.LockedCallback.runs` | abbrev | 5 (examples 5) | D | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 69 | `Examples.LockedCallback.counterCode` | abbrev | 4 (examples 4) | D | merge | defined again in `NestedLocks.lean` (E2) |
| 73 | `Examples.LockedCallback.cellCode` | abbrev | 3 (examples 3) |  | keep· |  |
| 80 | `Examples.LockedCallback.skip_known` | theorem | 1 (examples 1) |  | merge | `runs`, the unit thunk and its claim are defined in three files: one home in a library (E2) |
| 86 | `Examples.LockedCallback.tick_known` | theorem | 1 (examples 1) | D | keep· |  |
| 105 | `Examples.LockedCallback.call_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 118 | `Examples.LockedCallback.ticks_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 156 | `Examples.LockedCallback.ticks_adequate` | theorem | 0 | D | decide | optional capstone: `NestedLocks` and `Callback` in one resource (E1) |

## `Examples/NestedLocks.lean` — 154 lines, 9 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 31 | `Examples.NestedLocks.work` | def | 3 (examples 3) |  | keep· |  |
| 43 | `Examples.NestedLocks.replace` | def | 3 (examples 3) |  | keep· |  |
| 52 | `Examples.NestedLocks.nestedLocks` | def | 2 (examples 2) |  | keep· |  |
| 65 | `Examples.NestedLocks.counterCode` | abbrev | 4 (examples 4) | D | merge | defined again in `LockedCallback.lean` (E2) |
| 69 | `Examples.NestedLocks.cellCode` | abbrev | 3 (examples 3) |  | keep· |  |
| 77 | `Examples.NestedLocks.work_spec` | theorem | 1 (examples 1) | D | keep· |  |
| 99 | `Examples.NestedLocks.replace_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 117 | `Examples.NestedLocks.nestedLocks_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 146 | `Examples.NestedLocks.nestedLocks_adequate` | theorem | 0 | D | keep· |  |

## `Examples/ParClient.lean` — 83 lines, 7 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Examples.ParClient.contribN` | abbrev | 1 (examples 1) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 31 | `Examples.ParClient.parClient` | def | 2 (examples 2) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 41 | `Examples.ParClient.ccounter_split` | theorem | 1 (examples 1) |  | move | a lemma about the counter: `HeapLang/Lib/Counter.lean` (E2) |
| 46 | `Examples.ParClient.ccounter_join` | theorem | 1 (examples 1) |  | move | a lemma about the counter: `HeapLang/Lib/Counter.lean` (E2) |
| 53 | `Examples.ParClient.parClient_spec` | theorem | 1 (examples 1) | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 74 | `Examples.ParClient.parSig` | abbrev | 1 (examples 1) | D | move | a closing signature: beside the library whose ghost state it adds (E2) |
| 77 | `Examples.ParClient.parClient_adequate` | theorem | 0 |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |

## `Examples/ReadOnlyCell.lean` — 60 lines, 3 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Examples.ReadOnlyCell.readOnlyCell` | def | 2 (examples 2) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 33 | `Examples.ReadOnlyCell.readOnlyCell_spec` | theorem | 1 (examples 1) | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 54 | `Examples.ReadOnlyCell.readOnlyCell_adequate` | theorem | 0 |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |

## `Examples/RecursiveMailbox.lean` — 185 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Examples.RecursiveMailbox.mailN` | abbrev | 7 (examples 7) |  | rename | the library's label is `mailboxN` (E10) |
| 34 | `Examples.RecursiveMailbox.mailboxes` | abbrev | 16 (examples 13, tests 3) | D | decide | the user's node, written against `Model/`: an interface for declaring a node, or say that nodes are model-level (E4) |
| 42 | `Examples.RecursiveMailbox.mailboxForm` | abbrev | 4 (examples 4) |  | decide | the user's node, written against `Model/`: an interface for declaring a node, or say that nodes are model-level (E4) |
| 46 | `Examples.RecursiveMailbox.mailboxAlgebra` | def | 10 (examples 8, tests 2) | D | decide | the user's node, written against `Model/`: an interface for declaring a node, or say that nodes are model-level (E4) |
| 54 | `Examples.RecursiveMailbox.mailboxes_algebraFor` | instance | 2 (examples 1, tests 1) | D | decide | the user's node, written against `Model/`: an interface for declaring a node, or say that nodes are model-level (E4) |
| 65 | `Examples.RecursiveMailbox.mailboxCode` | abbrev | 6 (examples 6) | D | keep· |  |
| 69 | `Examples.RecursiveMailbox.isMailbox` | abbrev | 5 (examples 5) |  | keep· |  |
| 73 | `Examples.RecursiveMailbox.mailboxCode_means` | instance | 3 (examples 3) | D | decide | the user's node, written against `Model/`: an interface for declaring a node, or say that nodes are model-level (E4) |
| 87 | `Examples.RecursiveMailbox.newMailbox_spec` | theorem | 1 (examples 1) |  | decide | repeat 48 lines of proof of `HeapLang/Lib/Mailbox.lean` at the recursive handle (E2) |
| 99 | `Examples.RecursiveMailbox.send_spec` | theorem | 1 (examples 1) | D | decide | repeat 48 lines of proof of `HeapLang/Lib/Mailbox.lean` at the recursive handle (E2) |
| 115 | `Examples.RecursiveMailbox.take_spec` | theorem | 1 (examples 1) | D | decide | repeat 48 lines of proof of `HeapLang/Lib/Mailbox.lean` at the recursive handle (E2) |
| 142 | `Examples.RecursiveMailbox.mailClient` | def | 2 (examples 2) |  | keep· |  |
| 154 | `Examples.RecursiveMailbox.mailClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 175 | `Examples.RecursiveMailbox.mailboxSig` | abbrev | 1 (examples 1) | D | move | a closing signature: beside the library whose ghost state it adds (E2) |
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
| 30 | `Examples.RwLockClient.evenCell` | abbrev | 3 (examples 3) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 34 | `Examples.RwLockClient.evenCell_fractional` | instance | 1 (examples 1) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 53 | `Examples.RwLockClient.reader` | def | 3 (examples 3) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 58 | `Examples.RwLockClient.writer` | def | 3 (examples 3) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 62 | `Examples.RwLockClient.rwClient` | def | 2 (examples 2) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 74 | `Examples.RwLockClient.reader_spec` | theorem | 1 (examples 1) | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 89 | `Examples.RwLockClient.writer_spec` | theorem | 1 (examples 1) | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 106 | `Examples.RwLockClient.rwClient_spec` | theorem | 1 (examples 1) |  | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |
| 138 | `Examples.RwLockClient.rwLockSig` | abbrev | 2 (examples 2) | D | move | a closing signature: beside the library whose ghost state it adds (E2) |
| 142 | `Examples.RwLockClient.instRwLockRwLockSig` | instance | 1 (examples 1) |  | decide | a global anonymous instance that chooses an implementation: name it in the closing statement, or make it local (E6) |
| 144 | `Examples.RwLockClient.rwClient_adequate` | theorem | 0 | D | move | a client of a ported library or of a law of the heap, nothing of this logic: `Tests/Interface/` (E1) |

## `Examples/SentHandles.lean` — 158 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 35 | `Examples.SentHandles.sendLock` | def | 3 (examples 3) |  | move | `LockClient` through a queue: `Tests/Interface/`; `bitCode` is `LockClient.cellBody` again (E1, E2) |
| 45 | `Examples.SentHandles.bitCode` | abbrev | 2 (examples 2) |  | move | `LockClient` through a queue: `Tests/Interface/`; `bitCode` is `LockClient.cellBody` again (E1, E2) |
| 49 | `Examples.SentHandles.lockedCell` | abbrev | 1 (examples 1) |  | move | `LockClient` through a queue: `Tests/Interface/`; `bitCode` is `LockClient.cellBody` again (E1, E2) |
| 53 | `Examples.SentHandles.sendLock_spec` | theorem | 2 (examples 2) |  | move | `LockClient` through a queue: `Tests/Interface/`; `bitCode` is `LockClient.cellBody` again (E1, E2) |
| 95 | `Examples.SentHandles.sendLock_adequate` | theorem | 0 | D | move | `LockClient` through a queue: `Tests/Interface/`; `bitCode` is `LockClient.cellBody` again (E1, E2) |
| 99 | `Examples.SentHandles.sendLock_ticket_adequate` | theorem | 0 |  | move | `LockClient` through a queue: `Tests/Interface/`; `bitCode` is `LockClient.cellBody` again (E1, E2) |
| 105 | `Examples.SentHandles.answer` | def | 2 (examples 2) |  | keep· |  |
| 108 | `Examples.SentHandles.sendJoin` | def | 2 (examples 2) |  | keep· |  |
| 117 | `Examples.SentHandles.spawnN` | abbrev | 2 (examples 2) |  | keep· |  |
| 120 | `Examples.SentHandles.joinCode` | abbrev | 1 (examples 1) |  | keep· |  |
| 124 | `Examples.SentHandles.sendJoin_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 151 | `Examples.SentHandles.sendJoin_adequate` | theorem | 0 | D | keep· |  |

## `Examples/StoredTask.lean` — 174 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Examples.StoredTask.storeSelf` | abbrev | 2 (examples 2) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 33 | `Examples.StoredTask.callCell` | abbrev | 2 (examples 2) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 37 | `Examples.StoredTask.storer` | def | 3 (examples 3) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 41 | `Examples.StoredTask.mainPar` | def | 2 (examples 2) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 48 | `Examples.StoredTask.storeSelf_known` | theorem | 1 (examples 1) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 62 | `Examples.StoredTask.callCell_known` | theorem | 1 (examples 1) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 78 | `Examples.StoredTask.storer_spec` | theorem | 1 (examples 1) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 107 | `Examples.StoredTask.mainPar_spec` | theorem | 1 (examples 1) |  | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 134 | `Examples.StoredTask.mainPar_adequate` | theorem | 0 | D | decide | `Callback` with a fork: merge `mainPar` into `Callback.lean`, or a test (E1) |
| 139 | `Examples.StoredTask.loopF` | def | 3 (examples 3) |  | move | the knot loop: `Examples/LandinsKnot.lean` (E1) |
| 142 | `Examples.StoredTask.loop` | def | 2 (examples 2) |  | move | the knot loop: `Examples/LandinsKnot.lean` (E1) |
| 145 | `Examples.StoredTask.trueCode` | abbrev | 2 (examples 2) |  | move | the knot loop: `Examples/LandinsKnot.lean` (E1) |
| 148 | `Examples.StoredTask.loopF_spec` | theorem | 1 (examples 1) |  | move | the knot loop: `Examples/LandinsKnot.lean` (E1) |
| 160 | `Examples.StoredTask.loop_spec` | theorem | 1 (examples 1) |  | move | the knot loop: `Examples/LandinsKnot.lean` (E1) |
| 168 | `Examples.StoredTask.loop_adequate` | theorem | 0 |  | move | the knot loop: `Examples/LandinsKnot.lean` (E1) |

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
| 113 | `Examples.TaskQueue.Clients.member` | def | 6 (examples 6) |  | move | the pair of tasks is `Tests/Interface/ClaimFamily.lean` with a queue: `Tests/Interface/` (E1) |
| 120 | `Examples.TaskQueue.Clients.memberBody` | abbrev | 2 (examples 2) |  | move | the pair of tasks is `Tests/Interface/ClaimFamily.lean` with a queue: `Tests/Interface/` (E1) |
| 128 | `Examples.TaskQueue.Clients.member_beta` | theorem | 1 (examples 1) |  | move | the pair of tasks is `Tests/Interface/ClaimFamily.lean` with a queue: `Tests/Interface/` (E1) |
| 133 | `Examples.TaskQueue.Clients.pairArg` | abbrev | 2 (examples 2) |  | move | the pair of tasks is `Tests/Interface/ClaimFamily.lean` with a queue: `Tests/Interface/` (E1) |
| 137 | `Examples.TaskQueue.Clients.member_known` | theorem | 1 (examples 1) | D | move | the pair of tasks is `Tests/Interface/ClaimFamily.lean` with a queue: `Tests/Interface/` (E1) |
| 153 | `Examples.TaskQueue.Clients.pairMain` | def | 3 (examples 3) |  | move | the pair of tasks is `Tests/Interface/ClaimFamily.lean` with a queue: `Tests/Interface/` (E1) |
| 160 | `Examples.TaskQueue.Clients.pairMain_spec` | theorem | 2 (examples 2) | D | move | the pair of tasks is `Tests/Interface/ClaimFamily.lean` with a queue: `Tests/Interface/` (E1) |

## `Examples/TaskQueue/Closed.lean` — 54 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Examples.TaskQueue.Closed.queueSig` | abbrev | 5 (examples 5) | D | move | a closing signature: beside the library whose ghost state it adds (E2) |
| 29 | `Examples.TaskQueue.Closed.instLockQueueSig` | instance | 1 (examples 1) |  | decide | a global anonymous instance that chooses an implementation: name it in the closing statement, or make it local (E6) |
| 31 | `Examples.TaskQueue.Closed.instTaskQueueQueueSig` | instance | 2 (examples 2) |  | decide | a global anonymous instance that chooses an implementation: name it in the closing statement, or make it local (E6) |
| 33 | `Examples.TaskQueue.Closed.application_adequate_queue` | theorem | 0 | D | keep· |  |
| 37 | `Examples.TaskQueue.Closed.pairMain_adequate_queue` | theorem | 0 |  | move | goes with the pair of tasks: `Tests/Interface/` (E1) |
| 42 | `Examples.TaskQueue.Closed.instTaskQueueHeapSigUnitULiftNoneOmega` | instance | 2 (examples 2) |  | decide | a global anonymous instance that chooses an implementation: name it in the closing statement, or make it local (E6) |
| 44 | `Examples.TaskQueue.Closed.application_adequate_mailbox` | theorem | 0 | D | keep· |  |
| 48 | `Examples.TaskQueue.Closed.pairMain_adequate_mailbox` | theorem | 0 |  | move | goes with the pair of tasks: `Tests/Interface/` (E1) |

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
| 101 | `Examples.Twice.tick` | abbrev | 0 |  | drop | no user; its docstring is wrong (E10) |
| 105 | `Examples.Twice.tickClient` | def | 2 (examples 2) |  | move | test material beside the subject of the file: `Tests/Interface/` (E1) |
| 108 | `Examples.Twice.tickClient_spec` | theorem | 1 (examples 1) |  | move | test material beside the subject of the file: `Tests/Interface/` (E1) |
| 124 | `Examples.Twice.tickClient_adequate` | theorem | 0 |  | move | test material beside the subject of the file: `Tests/Interface/` (E1) |
| 133 | `Examples.Twice.twiceClaim` | abbrev | 5 (examples 5) |  | keep· |  |
| 141 | `Examples.Twice.twice_known` | theorem | 2 (examples 2) | D | keep· |  |
| 152 | `Examples.Twice.twiceN` | abbrev | 1 (examples 1) |  | keep· |  |
| 155 | `Examples.Twice.twiceCell` | abbrev | 1 (examples 1) |  | keep· |  |
| 162 | `Examples.Twice.intStage` | abbrev | 4 (examples 4) |  | keep· |  |
| 165 | `Examples.Twice.incr_known` | theorem | 2 (examples 2) |  | keep· |  |
| 173 | `Examples.Twice.twice_known_above` | theorem | 1 (examples 1) | D | move | test material beside the subject of the file: `Tests/Interface/` (E1) |
| 190 | `Examples.Twice.aboveClient` | def | 2 (examples 2) |  | move | test material beside the subject of the file: `Tests/Interface/` (E1) |
| 193 | `Examples.Twice.aboveClient_spec` | theorem | 1 (examples 1) |  | move | test material beside the subject of the file: `Tests/Interface/` (E1) |
| 205 | `Examples.Twice.aboveClient_adequate` | theorem | 0 | D | move | test material beside the subject of the file: `Tests/Interface/` (E1) |
| 209 | `Examples.Twice.storedClient` | def | 2 (examples 2) |  | keep· |  |
| 213 | `Examples.Twice.storedClient_spec` | theorem | 1 (examples 1) |  | keep· |  |
| 257 | `Examples.Twice.storedClient_adequate` | theorem | 0 | D | keep· |  |

## `Examples/TwoLocks.lean` — 129 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Examples.TwoLocks.ticketSig` | abbrev | 5 (examples 5) | D | move | the second closing of `LockClient`: into `LockClient.lean` (E1) |
| 31 | `Examples.TwoLocks.instLockTicketSig` | instance | 3 (examples 3) |  | move | the second closing of `LockClient`: into `LockClient.lean` (E1) |
| 33 | `Examples.TwoLocks.counterClient_ticket_adequate` | theorem | 0 |  | move | the second closing of `LockClient`: into `LockClient.lean` (E1) |
| 37 | `Examples.TwoLocks.callbackClient_ticket_adequate` | theorem | 0 |  | move | the second closing of `LockClient`: into `LockClient.lean` (E1) |
| 45 | `Examples.TwoLocks.twoLockClient` | def | 2 (examples 2) |  | drop | repeats the script of `LockClient` at two locks (E1, E2); used only by `Examples.TwoLocks.twoLockClient_adequate`, `Examples.TwoLocks.twoLockClient_spec`, dropped too |
| 62 | `Examples.TwoLocks.twoLockClient_spec` | theorem | 1 (examples 1) |  | drop | repeats the script of `LockClient` at two locks (E1, E2); used only by `Examples.TwoLocks.twoLockClient_adequate`, dropped too |
| 115 | `Examples.TwoLocks.twoLockSig` | abbrev | 3 (examples 3) | D | move | the signature of `NestedLocks` and `LockedCallback`: into `NestedLocks.lean` (E1) |
| 120 | `Examples.TwoLocks.twoLockClient_adequate` | theorem | 0 | D | drop | repeats the script of `LockClient` at two locks (E1, E2) |
