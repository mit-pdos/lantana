# Review guide: the files of Lantana

Every Lean file of `Lantana/` and `LantanaTest/` once, with its length in lines and what
it contains: the heading of its module docstring, or the docstring's first sentence. The files
are grouped by part (the layers and the languages of the library in the order of
`scripts/check-imports.sh`, then the tests and the two root modules) and by directory, in the
order of their imports; a row names a file of the directory of its heading.
`scripts/gen-guide.py` writes the tables and `scripts/check-guide.py` checks them. Text between
`<!-- prose -->` and `<!-- end prose -->` is written by hand, and the generator keeps it.

## `Init` (1 file, 14 lines)

### `Lantana/` (1 file, 14 lines)

| File | Lines | Contents |
|---|--:|---|
| `Init.lean` | 14 | `Lantana.Init` |

## `Prelude` (11 files, 1000 lines)

### `Lantana/Prelude/` (10 files, 985 lines)

| File | Lines | Contents |
|---|--:|---|
| `FunMap.lean` | 40 | Functions as partial maps |
| `GenMap.lean` | 102 | Finite maps of a camera |
| `Level.lean` | 101 | Levels |
| `List.lean` | 71 | Facts on `List` and `Option` |
| `Nat.lean` | 41 | Least witnesses on `Nat` |
| `Ordinal.lean` | 147 | Ordinals: layers, fuel and the fair-scheduler bound |
| `Qp.lean` | 22 | Positive rationals |
| `NatMap.lean` | 253 | Finite maps and sets keyed by naturals |
| `OrdinalLevel.lean` | 33 | The ordinals as levels |
| `Ids.lean` | 175 | Identifiers: threads, obligations, fairness witnesses, parents |

### `Lantana/` (1 file, 15 lines)

| File | Lines | Contents |
|---|--:|---|
| `Prelude.lean` | 15 | (no module docstring) |

## `Temporal` (13 files, 2181 lines)

### `Lantana/Temporal/` (5 files, 834 lines)

| File | Lines | Contents |
|---|--:|---|
| `Trace.lean` | 158 | Traces and trace properties |
| `TracePropRules.lean` | 409 | Rules of trace entailment |
| `LeadsTo.lean` | 152 | Leads-to |
| `ThreadSystem.lean` | 92 | Thread systems |
| `Fairness.lean` | 23 | The attempt–grant theory of fairness |

### `Lantana/Temporal/Fairness/` (7 files, 1336 lines)

| File | Lines | Contents |
|---|--:|---|
| `MissHit.lean` | 323 | The engine: miss–hit fairness on positions |
| `AttemptGrant.lean` | 232 | The core: attempt–grant fairness over trace properties |
| `FairnessAssumption.lean` | 208 | Fairness assumptions |
| `Action.lean` | 131 | Actions: strong and weak fairness, the recipes `strong` and `weak` |
| `OwnView.lean` | 131 | The recipe `own`: a thread's view of an action |
| `Scheduling.lean` | 99 | Fair scheduling |
| `FairLabel.lean` | 212 | Fair labelling |

### `Lantana/` (1 file, 11 lines)

| File | Lines | Contents |
|---|--:|---|
| `Temporal.lean` | 11 | (no module docstring) |

## `Algebra` (7 files, 1415 lines)

### `Lantana/Algebra/` (6 files, 1403 lines)

| File | Lines | Contents |
|---|--:|---|
| `ListOfSets.lean` | 174 | Lists of finite sets |
| `AuthMra.lean` | 218 | Authoritative monotone knowledge |
| `Measure.lean` | 210 | Measures |
| `OCM.lean` | 257 | Ordered commutative monoids |
| `BCred.lean` | 253 | Bounded credits |
| `Bank.lean` | 291 | The bank camera |

### `Lantana/` (1 file, 12 lines)

| File | Lines | Contents |
|---|--:|---|
| `Algebra.lean` | 12 | (no module docstring) |

## `BaseLogic` (64 files, 15001 lines)

### `Lantana/BaseLogic/` (16 files, 3619 lines)

| File | Lines | Contents |
|---|--:|---|
| `Logic.lean` | 111 | The logic of Lantana, as an interface |
| `CoPset.lean` | 75 | `CoPset` masks over the names of a registry |
| `Obligation.lean` | 246 | Obligations |
| `BigOp.lean` | 213 | Big separating conjunctions over maps, sets and lists |
| `FUpd.lean` | 356 | The fancy update |
| `Flat.lean` | 66 | The flat model of the logic |
| `LockLevel.lean` | 106 | Lock levels |
| `Witness.lean` | 170 | Witnesses |
| `Invariants.lean` | 136 | Invariants |
| `ModelRel.lean` | 388 | Round relations of the obligation model |
| `CInvariants.lean` | 248 | Cancelable invariants |
| `Forest.lean` | 950 | The obligation forest: pure part |
| `InvHeap.lean` | 294 | Invariant locations |
| `FairWitness.lean` | 180 | Fairness witnesses |
| `Model.lean` | 36 | The obligation model |
| `Ranks.lean` | 44 | The base logic in the tower |

### `Lantana/BaseLogic/Ghost/` (2 files, 473 lines)

| File | Lines | Contents |
|---|--:|---|
| `Res.lean` | 189 | Ghost resources of discrete cameras |
| `Own.lean` | 284 | Ownership of ghost state |

### `Lantana/BaseLogic/Ghost/Lib/` (6 files, 1652 lines)

| File | Lines | Contents |
|---|--:|---|
| `GhostMap.lean` | 470 | Ghost maps |
| `GhostVar.lean` | 150 | Ghost variables |
| `MonoList.lean` | 240 | Ghost state for append-only lists |
| `MonoNat.lean` | 172 | Monotone natural numbers |
| `GenHeap.lean` | 455 | The generalized heap |
| `MonoZ.lean` | 165 | Monotone non-negative integers |

### `Lantana/BaseLogic/Model/` (9 files, 6955 lines)

| File | Lines | Contents |
|---|--:|---|
| `ModelHistory.lean` | 316 | The model history |
| `OSat.lean` | 1052 | Ghost state of obligations |
| `OForest.lean` | 2049 | The obligation forest and the threads |
| `OInv.lean` | 129 | Invariants over the state of an obligation |
| `OWit.lean` | 530 | The ghost state of witnesses |
| `OPredsBase.lean` | 449 | The user-facing predicates on obligations and witnesses |
| `OFair.lean` | 763 | The ghost state of fairness witnesses |
| `MUpd.lean` | 606 | The model interpretation and the model update |
| `OPreds.lean` | 1061 | The children predicates and the forest operations as model updates |

### `Lantana/BaseLogic/Ranks/` (11 files, 1157 lines)

| File | Lines | Contents |
|---|--:|---|
| `Floor.lean` | 205 | The floor of a proposition at a rank, in the proof mode |
| `OrdinalRank.lean` | 210 | The ranks of a world: the ordinals |
| `Level.lean` | 49 | Ranks as levels |
| `Logic.lean` | 63 | The tower of worlds, a model of the logic |
| `IProp.lean` | 140 | The propositions of Lantana |
| `LockLevel.lean` | 37 | The ranks of lock levels |
| `Names.lean` | 39 | The labels of a world |
| `ClosedWorld.lean` | 99 | Closed worlds |
| `CInvariants.lean` | 37 | The ranks of cancelable invariants |
| `InvHeap.lean` | 75 | The ranks of the invariant heap |
| `AtWorld.lean` | 203 | The classes of the base logic at a world |

### `Lantana/BaseLogic/Ranks/Ghost/` (1 file, 36 lines)

| File | Lines | Contents |
|---|--:|---|
| `Own.lean` | 36 | The rank of ghost ownership |

### `Lantana/BaseLogic/Ranks/Mask/` (3 files, 215 lines)

| File | Lines | Contents |
|---|--:|---|
| `CoPset.lean` | 76 | `CoPset` masks over the names of the tower |
| `FUpd.lean` | 44 | The invariant state of a world signature |
| `Invariants.lean` | 95 | Native storage of invariants in the tower |

### `Lantana/BaseLogic/Ranks/Ghost/Lib/` (6 files, 255 lines)

| File | Lines | Contents |
|---|--:|---|
| `GhostMap.lean` | 42 | The ranks of ghost maps |
| `GhostVar.lean` | 30 | The ranks of ghost variables |
| `MonoList.lean` | 44 | The ranks of append-only lists |
| `MonoNat.lean` | 43 | The ranks of monotone naturals |
| `GenHeap.lean` | 56 | The ranks of the generic heap |
| `MonoZ.lean` | 40 | The ranks of monotone integers |

### `Lantana/BaseLogic/Ranks/Model/` (9 files, 614 lines)

| File | Lines | Contents |
|---|--:|---|
| `ModelHistory.lean` | 51 | The ranks of the model history |
| `OSat.lean` | 84 | The ranks of the obligation state |
| `OForest.lean` | 109 | The ranks of the obligation forest |
| `OWit.lean` | 60 | The ranks of the witness layer |
| `OInv.lean` | 39 | The ranks of obligation invariants |
| `OPredsBase.lean` | 85 | The ranks of the predicates on obligations and witnesses |
| `OFair.lean` | 93 | The ranks of fair witnesses |
| `MUpd.lean` | 44 | The ranks of the model interpretation |
| `OPreds.lean` | 49 | The ranks of the obligation predicates |

### `Lantana/` (1 file, 25 lines)

| File | Lines | Contents |
|---|--:|---|
| `BaseLogic.lean` | 25 | (no module docstring) |

## `ProgramLogic` (29 files, 10606 lines)

### `Lantana/ProgramLogic/` (18 files, 9120 lines)

| File | Lines | Contents |
|---|--:|---|
| `Language.lean` | 128 | Lantana's additions to Iris-Lean's language interface |
| `Notation.lean` | 360 | Notations for the liveness weakest precondition |
| `CallSpec.lean` | 312 | Call specifications |
| `Configuration.lean` | 422 | Configurations, thread steps, runs, and Lantana's language as a thread system |
| `Fairness.lean` | 124 | Declared fairness assumptions |
| `HistoryInterp.lean` | 246 | The history of configurations and the state interpretation |
| `TemporalRegistry.lean` | 400 | The temporal registry |
| `TemporalClass.lean` | 137 | The ghost state of the temporal layer |
| `OblForest.lean` | 1206 | The obligation-forest interface |
| `OblForestRules.lean` | 1617 | Derived rules of the obligation-forest interface |
| `WeakestPre.lean` | 1590 | The liveness weakest precondition `lWP` |
| `Call.lean` | 77 | Calls of a call specification |
| `Coind.lean` | 245 | Loops by coinduction: the tactic `lwp_coind` |
| `Lifting.lean` | 1053 | Lifting lemmas |
| `Closing.lean` | 587 | Closing a call specification |
| `EctxLifting.lean` | 218 | Lifting lemmas for languages with evaluation contexts |
| `OwnedActions.lean` | 379 | Actions owned by threads |
| `Ranks.lean` | 19 | The program logic in the tower |

### `Lantana/ProgramLogic/Ranks/` (5 files, 350 lines)

| File | Lines | Contents |
|---|--:|---|
| `HistoryInterp.lean` | 35 | The ranks of the history |
| `TemporalRegistry.lean` | 40 | The ranks of the registry |
| `OblForest.lean` | 138 | The ranks of the obligation-forest interface |
| `OblForestRules.lean` | 51 | The ranks of the derived obligation predicates |
| `AtWorld.lean` | 86 | The classes of the program logic at a world |

### `Lantana/ProgramLogic/Knowledge/` (2 files, 438 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 334 | Claims: code stored at a knowledge |
| `Along.lean` | 104 | A family of claims read along a key |

### `Lantana/ProgramLogic/Combined/` (3 files, 674 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 167 | Claims at a rank of the tower |
| `WorldClaims.lean` | 160 | The claims of a world |
| `Formula.lean` | 347 | Formulas for the live judgment |

### `Lantana/` (1 file, 24 lines)

| File | Lines | Contents |
|---|--:|---|
| `ProgramLogic.lean` | 24 | (no module docstring) |

## `Trace` (37 files, 9800 lines)

### `Lantana/Trace/` (11 files, 3421 lines)

| File | Lines | Contents |
|---|--:|---|
| `StateAtom.lean` | 58 | The state atoms |
| `Guarantee.lean` | 510 | Temporal guarantees `P ⊨ₜ[s] G`: records, bundles and the one-step property |
| `GuaranteeRules.lean` | 433 | Rules for temporal guarantees |
| `TemporalFormula.lean` | 387 | Temporal formulas: the registry, `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar` |
| `TemporalFormulaRules.lean` | 928 | Rules for the temporal formulas `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar` |
| `TemporalFormulaRun.lean` | 694 | The run: certification of the registry, and the loops that read the formulas off a run |
| `GuaranteeInfer.lean` | 270 | Inferring guarantees |
| `GuaranteeRec.lean` | 93 | Guarantees of fixpoints |
| `Adequacy.lean` | 11 | (no module docstring) |
| `CrashRegistry.lean` | 10 | (no module docstring) |
| `Ranks.lean` | 27 | The trace layer at the ranks of the tower |

### `Lantana/Trace/Adequacy/` (5 files, 1833 lines)

| File | Lines | Contents |
|---|--:|---|
| `Alloc.lean` | 65 | Adequacy: allocating the ghost state |
| `Step.lean` | 352 | Adequacy: facts about one step |
| `RunStep.lean` | 458 | Adequacy: one step of the run |
| `Temporal.lean` | 339 | Adequacy (Theorem 1) |
| `Safety.lean` | 619 | Adequacy: safety |

### `Lantana/Trace/Knowledge/` (1 file, 38 lines)

| File | Lines | Contents |
|---|--:|---|
| `Record.lean` | 38 | The records as stratified knowledge |

### `Lantana/Trace/CrashRegistry/` (4 files, 1798 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 1061 | The crash registry: definitions, opening, starting and the guarantee |
| `Crash.lean` | 265 | The crash registry: the crash of a group |
| `Operations.lean` | 415 | The crash registry: the members' operations |
| `Traces.lean` | 57 | The crash registry: response properties from its reading |

### `Lantana/Trace/Ranks/` (10 files, 1975 lines)

| File | Lines | Contents |
|---|--:|---|
| `Guarantee.lean` | 89 | Guarantees at the rank of the content |
| `GuaranteeRules.lean` | 224 | Rules for temporal guarantees at the rank of the content |
| `TemporalFormula.lean` | 234 | Temporal formulas at the rank of the content: `alwaysI`, `untilI`, `finallyI`, `untilIDone` |
| `AtWorld.lean` | 145 | The trace layer at a world |
| `TemporalFormulaRules.lean` | 524 | Rules for the temporal formulas at the rank of the content |
| `TemporalFormulaRun.lean` | 195 | The guarantees of the temporal formulas at the rank of the content |
| `GuaranteeInfer.lean` | 311 | Inferring guarantees: the temporal formulas |
| `GuaranteeRec.lean` | 69 | Guarantees of fixpoints at the rank of the content |
| `GuaranteeSaved.lean` | 169 | Temporal formulas in ghost state |
| `CrashRegistry.lean` | 15 | The crash registry at the ranks of the tower |

### `Lantana/Trace/Ranks/Adequacy/` (2 files, 395 lines)

| File | Lines | Contents |
|---|--:|---|
| `Temporal.lean` | 211 | Adequacy (Theorem 1) with a resource of a rank |
| `Safety.lean` | 184 | Adequacy: safety with a resource of a rank |

### `Lantana/Trace/Ranks/CrashRegistry/` (3 files, 323 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 132 | The crash registry at the ranks of the tower |
| `Crash.lean` | 77 | The crash registry at the ranks of the tower: the crash of a group |
| `Operations.lean` | 114 | The crash registry at the ranks of the tower: the members' operations |

### `Lantana/` (1 file, 17 lines)

| File | Lines | Contents |
|---|--:|---|
| `Trace.lean` | 17 | (no module docstring) |

## `Budget.Core` (8 files, 1109 lines)

### `Lantana/Budget/Core/` (7 files, 1097 lines)

| File | Lines | Contents |
|---|--:|---|
| `Layer.lean` | 132 | Comparisons of layers |
| `Measure.lean` | 77 | The order of measures |
| `Depth.lean` | 97 | Depths |
| `Cost.lean` | 203 | Costs |
| `Fund.lean` | 333 | Units and funds |
| `Gas.lean` | 208 | Gas and clocks |
| `Ranks.lean` | 47 | The budget framework in the tower |

### `Lantana/Budget/` (1 file, 12 lines)

| File | Lines | Contents |
|---|--:|---|
| `Core.lean` | 12 | (no module docstring) |

## `HeapLang` (68 files, 29695 lines)

### `Lantana/HeapLang/` (10 files, 3527 lines)

| File | Lines | Contents |
|---|--:|---|
| `Syntax.lean` | 460 | HeapLang: syntax |
| `Notation.lean` | 524 | HeapLang: program notation |
| `Semantics.lean` | 459 | HeapLang: semantics |
| `Instances.lean` | 289 | HeapLang: the language instance and its class instances |
| `Fairness.lean` | 141 | Fair choices of HeapLang |
| `PrimitiveLaws.lean` | 881 | The program logic of HeapLang: ghost state, assertions, primitive laws |
| `ProofMode.lean` | 624 | Proof-mode support for HeapLang: the step tactics |
| `TemporalLaws.lean` | 73 | The temporal laws of HeapLang |
| `Ranks.lean` | 42 | HeapLang in the tower |
| `Examples.lean` | 34 | (no module docstring) |

### `Lantana/Budget/HeapLang/` (3 files, 479 lines)

| File | Lines | Contents |
|---|--:|---|
| `Size.lean` | 56 | The size of HeapLang code |
| `ProofMode.lean` | 393 | Proof-mode support for the gas of HeapLang code |
| `Examples.lean` | 30 | (no module docstring) |

### `Lantana/HeapLang/Examples/` (29 files, 14974 lines)

| File | Lines | Contents |
|---|--:|---|
| `Cameras.lean` | 198 | The cameras of the examples |
| `ExtendedInt.lean` | 124 | Integers extended with `±∞` |
| `Flag.lean` | 494 | The flag |
| `Lib.lean` | 104 | Lemmas shared by the examples |
| `FlagStable.lean` | 464 | The stable flag |
| `Handoff.lean` | 522 | A handoff cell |
| `Nondet.lean` | 327 | Nested waits to a nondeterministic depth |
| `Task.lean` | 68 | Stored tasks |
| `TicketLock.lean` | 2060 | A ticket lock that can be deleted |
| `TicketLock2.lean` | 1095 | A starvation-free ticket lock |
| `Queue.lean` | 1172 | A queue protected by a ticket lock, whose elements carry obligations |
| `TicketLock2Iface.lean` | 189 | The starvation-free ticket lock as a library of operations |
| `TicketLockMono.lean` | 1530 | The ticket lock whose guarantee records that `next` never decreases |
| `TaskQueue.lean` | 635 | A task queue, run by a forked worker thread |
| `World.lean` | 92 | A closed world for the examples |
| `CertDischarge.lean` | 357 | A discharge in the pre-step modality, with nested structures |
| `FlagClient.lean` | 412 | A client of the flag: one thread sets it, another waits for it |
| `FlagFork.lean` | 388 | A flag set by a forked thread |
| `HandoffClient.lean` | 515 | A client of the handoff |
| `NonstrictMove.lean` | 219 | A move below an obligation of the same layer is unsound |
| `Paradox.lean` | 475 | The no-fuel rule and two loops |
| `TaskQueueClient.lean` | 671 | A client of the task queue: a reentrant task |
| `TicketLock2Client.lean` | 359 | A client of the starvation-free ticket lock |
| `Coin.lean` | 317 | A thread that waits for a fair coin |
| `FlagStableClient.lean` | 387 | A client of the stable flag: one thread sets it, another waits for it |
| `HandoffFlagStableClient.lean` | 503 | A client of the handoff over the stable flag |
| `TaskQueueFlagStableClient.lean` | 592 | A client of the task queue over the stable flag |
| `TicketLock2IfaceClient.lean` | 315 | The client of the ticket lock through the lock's specification |
| `TicketLock2IfaceContended.lean` | 390 | A contended client of the ticket lock through the lock's specification |

### `Lantana/` (1 file, 27 lines)

| File | Lines | Contents |
|---|--:|---|
| `HeapLang.lean` | 27 | HeapLang |

### `Lantana/Budget/` (1 file, 8 lines)

| File | Lines | Contents |
|---|--:|---|
| `HeapLang.lean` | 8 | (no module docstring) |

### `Lantana/Budget/HeapLang/Examples/` (24 files, 10680 lines)

| File | Lines | Contents |
|---|--:|---|
| `ExtendedInt.lean` | 47 | Integers extended with `±∞`, with units |
| `Flag.lean` | 271 | The flag, with units |
| `FlagStable.lean` | 275 | The stable flag, with units |
| `Handoff.lean` | 388 | A handoff cell, with units |
| `Nondet.lean` | 273 | Nested waits to a nondeterministic depth, with units |
| `Task.lean` | 64 | Stored tasks, with units |
| `TicketLock.lean` | 1337 | A ticket lock that can be deleted, with units |
| `TicketLock2.lean` | 616 | A starvation-free ticket lock, with units |
| `Queue.lean` | 904 | A queue protected by a ticket lock, with units |
| `TicketLock2Iface.lean` | 186 | The starvation-free ticket lock as a library of operations, with units |
| `TicketLockMono.lean` | 1222 | The ticket lock whose `next` never decreases, with units |
| `TaskQueue.lean` | 603 | A task queue, run by a forked worker thread, with units |
| `CertDischarge.lean` | 268 | A commitment discharged in a pre-step modality, with units |
| `FlagClient.lean` | 342 | A client of the flag, with units |
| `FlagFork.lean` | 309 | A flag set by a forked thread, with units |
| `HandoffClient.lean` | 427 | A client of the handoff, with units |
| `TaskQueueClient.lean` | 564 | A client of the task queue, with units |
| `TicketLock2Client.lean` | 294 | A client of the starvation-free ticket lock, with units |
| `Coin.lean` | 294 | A thread that waits for a fair coin, with units |
| `FlagStableClient.lean` | 346 | A client of the stable flag, with units |
| `HandoffFlagStableClient.lean` | 432 | A client of the handoff over the stable flag, with units |
| `TaskQueueFlagStableClient.lean` | 536 | A client of the task queue over the stable flag, with units |
| `TicketLock2IfaceClient.lean` | 305 | The client of the ticket lock through the lock's specification, with units |
| `TicketLock2IfaceContended.lean` | 377 | A contended client of the ticket lock through the lock's specification, with units |

## `ToyMach` (39 files, 10053 lines)

### `Lantana/ToyMach/` (18 files, 6186 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 220 | ToyMach: the language |
| `Prog.lean` | 120 | ToyMach: the order on programs |
| `Step.lean` | 347 | ToyMach: the steps |
| `Shape.lean` | 252 | ToyMach: the shape of the pool |
| `Crash.lean` | 237 | ToyMach: crashed threads |
| `Spec.lean` | 244 | ToyMach: the trace properties |
| `Fairness.lean` | 413 | ToyMach: the declared fairness assumptions |
| `Runs.lean` | 193 | ToyMach: facts of the runs |
| `BytesLive.lean` | 115 | ToyMach: item 5 on traces |
| `Resources.lean` | 1533 | ToyMach: the ghost state and the state interpretation |
| `BaseLemmas.lean` | 977 | ToyMach: the weakest preconditions and the base lemmas |
| `Readings.lean` | 60 | ToyMach: the readings of the system's formulas |
| `Init.lean` | 146 | ToyMach: the initial resources |
| `RulesAt.lean` | 834 | ToyMach: the rules at exact counts and a bill |
| `Safety.lean` | 42 | ToyMach: the safety half of the theorem |
| `Liveness.lean` | 134 | ToyMach: items 4 and 5 |
| `Rules.lean` | 295 | ToyMach: the rules for single instructions |
| `Ranks.lean` | 24 | ToyMach at one world |

### `Lantana/Budget/ToyMach/` (2 files, 206 lines)

| File | Lines | Contents |
|---|--:|---|
| `Rules.lean` | 188 | ToyMach with units: the rules |
| `Ranks.lean` | 18 | ToyMach with units at one world |

### `Lantana/Budget/` (1 file, 7 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 7 | (no module docstring) |

### `Lantana/ToyMach/Ranks/` (11 files, 2837 lines)

| File | Lines | Contents |
|---|--:|---|
| `AtWorld.lean` | 39 | ToyMach's ghost state at a world |
| `Resources.lean` | 196 | The ranks of ToyMach's ghost state |
| `World.lean` | 215 | ToyMach: the closed world and adequacy |
| `EraRegistry.lean` | 550 | ToyMach: the crash registry of an era |
| `Invariants.lean` | 391 | ToyMach: the invariants of the safety properties |
| `EraCut.lean` | 147 | ToyMach: the power cut on the crash registry of an era |
| `Wait.lean` | 240 | ToyMach: the secondary's wait for the flag |
| `Device.lean` | 283 | ToyMach: the device with its standing promise |
| `Harts.lean` | 509 | ToyMach: the two harts with their promises |
| `Programs.lean` | 193 | ToyMach: the power thread and the start |
| `Liveness.lean` | 74 | ToyMach: the toy's theorem |

### `Lantana/Budget/ToyMach/Ranks/` (6 files, 782 lines)

| File | Lines | Contents |
|---|--:|---|
| `EraRegistry.lean` | 135 | ToyMach with units: a thread's promise |
| `Wait.lean` | 142 | ToyMach with units: the secondary's wait for the flag |
| `Device.lean` | 129 | ToyMach with units: the device with its standing promise |
| `Harts.lean` | 256 | ToyMach with units: the two harts with their promises |
| `Programs.lean` | 55 | ToyMach with units: the power thread and the start |
| `Liveness.lean` | 65 | ToyMach with units: the toy's theorem |

### `Lantana/` (1 file, 35 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 35 | ToyMach |

## `LantanaTest` (106 files, 20253 lines)

### `LantanaTest/` (46 files, 7373 lines)

| File | Lines | Contents |
|---|--:|---|
| `Notation.lean` | 131 | Tests of the `lWP` notations with a dummy instance, whose call specifications are numbers (`Lwp.noSpec` is `0`) and whose hypotheses are booleans (`Lwp.noHyp` is `false`) |
| `LeadsTo.lean` | 149 | Tests for leads-to (`Lantana.Temporal.LeadsTo`) |
| `Coind.lean` | 508 | Tests for `lWP` with coinduction hypotheses, over an arbitrary language |
| `Interface.lean` | 296 | Tests for `lWP` against a call specification (`Lantana.ProgramLogic.CallSpec`, `Call` and `Closing`), over an arbitrary language at a world |
| `OwnedActions.lean` | 703 | Tests for fairness assumptions owned by threads (`Fairness.OwnedActions`), over a language with a picker, which owns an assumption "the pick returns `k`" for every number, and a tosser, which owns "the toss returns `0`" |
| `Custody.lean` | 582 | Tests for the custody of the state interpretation (`lwp_stateInterp_mupd`, `lwp_stateInterp_mupd_mask`, `mupd_of_stateInterp`) with the base forms of the forest operations (`Obl.new_mupdBase`), over a language of workers whose state interpretation is a ledger of the threads' bills |
| `LiftingShapes.lean` | 565 | Tests for the lifting lemmas with the bill presented after the step, `lwp_lift_step_nodes_si_late`, and in the shape of Iris-Lean's `wp_lift_step`, `lwp_lift_step_nodes_fupd` and `lwp_lift_step_fupd`; and the axioms of their forms `lwp_lift_step_nodes_si_late_mupd` and `lwp_lift_step_nodes_fupd_mupd` |
| `GuaranteeSaved.lean` | 79 | Tests for saved guarantees (`Lantana/Trace/Ranks/GuaranteeSaved.lean`) |
| `CrashRegistry.lean` | 16 | The crash registry |
| `TraceCore.lean` | 144 | Tests for the core of the trace layer, over any world with the instances of the layer |
| `TraceRules.lean` | 94 | Tests for the rules of the temporal formulas (`Lantana.Trace.TemporalFormulaRules`), over any world with the instances of the trace layer and two propositions `A`, `B` of rank zero |
| `TraceRun.lean` | 62 | Tests for the run of the trace layer |
| `Events.lean` | 14 | A language whose steps emit events, verified end to end |
| `Foundations.lean` | 22 | Tests of each side of the foundations (`scripts/check-foundations.py`, `FOUNDATIONS`) |
| `ToyMach.lean` | 25 | Tests for ToyMach, one file for each part of `docs/toymach.md` |
| `Algebra.lean` | 155 | Tests of the cameras of `Lantana.Algebra` at their instances |
| `Basic.lean` | 12 | Smoke tests |
| `Budget.lean` | 426 | Tests of the budget framework |
| `Cameras.lean` | 198 | The closed world of the tests |
| `FUpd.lean` | 183 | Tests for Lantana's fancy update and invariants |
| `FairRules.lean` | 329 | Tests for the interface of fairness witnesses (`Fair.*`) |
| `Fairness.lean` | 129 | Tests for the attempt–grant theory of fairness (`Lantana.Temporal.Fairness`) |
| `Guarantee.lean` | 46 | Tests for temporal guarantees |
| `Measure.lean` | 41 | Tests of the measure notation and of `Measure.rep` |
| `Model.lean` | 81 | Tests of the pure obligation model |
| `OblForestRules.lean` | 203 | Tests for the derived rules of the obligation-forest interface |
| `Ranks.lean` | 70 | Tests for the ranks of a world (`Lantana/BaseLogic/Ranks/OrdinalRank.lean`), at a world that is a variable |
| `StatementForms.lean` | 187 | Tests for two statement forms |
| `Temporal.lean` | 98 | Tests for the language-independent trace layer (`Lantana.Temporal`) |
| `TemporalFormula.lean` | 116 | Tests for the temporal formulas |
| `TrProp.lean` | 27 | Tests for trace properties |
| `WeakestPre.lean` | 118 | Tests for the liveness weakest precondition `lWP` |
| `Adequacy.lean` | 95 | Tests for adequacy |
| `ClosedWorld.lean` | 195 | Tests for closed worlds (`Lantana/BaseLogic/Ranks/ClosedWorld.lean`), with `Iris` and `Lantana` open and no instance or rank written |
| `GuaranteeInfer.lean` | 264 | Tests for guarantee inference at an explicit rank (`GuarOfAt`, `IntoGuarAt`), where no rank of a connective or of a temporal formula is computed |
| `HeapLang.lean` | 34 | The tests of HeapLang |
| `IrisIdioms.lean` | 243 | Tests for the idioms of proofs written against Iris-Lean, over Lantana's fancy update at the closed world of `LantanaTest.Cameras`, with the namespaces of such a proof opened and the names unqualified |
| `ModelAlloc.lean` | 24 | Tests for the model at the closed world of `LantanaTest.Cameras` over HeapLang |
| `OFair.lean` | 216 | Tests for the ghost state of fairness witnesses at the closed world of `LantanaTest.Cameras`, with assumptions indexed by `Nat` |
| `OForest.lean` | 111 | Tests for the obligation forest at the closed world of `LantanaTest.Cameras` |
| `OPreds.lean` | 141 | Tests for the model behind the sealed obligation-forest interface, at the closed world of `LantanaTest.Cameras` with assumptions indexed by `Empty` |
| `OSat.lean` | 70 | Tests for the ghost state of obligations at the closed world of `LantanaTest.Cameras` |
| `OWit.lean` | 44 | Tests for the ghost state of witnesses at the closed world of `LantanaTest.Cameras` |
| `Registry.lean` | 94 | Tests for the temporal registry at the closed world of `LantanaTest.Cameras` for HeapLang |
| `Crash.lean` | 16 | A language whose threads crash, verified end to end |
| `CrashGroup.lean` | 17 | A group of workers that one step crashes together, verified end to end on the crash registry |

### `LantanaTest/Foundations/` (8 files, 1418 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 211 | Claims over an abstract model, on the side of knowledge |
| `Callback.lean` | 367 | A reentrant callback, by knowledge alone |
| `ClaimsFlat.lean` | 74 | Claims at the flat model |
| `CallbackFlat.lean` | 150 | The reentrant callback at the flat model |
| `ClaimsTower.lean` | 81 | Claims at a rank of the tower |
| `CallbackTower.lean` | 209 | The reentrant callback at a rank of the tower |
| `FormulaCallback.lean` | 221 | The reentrant callback at a world of formulas |
| `Storage.lean` | 105 | Higher-order storage, by ranks alone |

### `LantanaTest/ToyMach/` (14 files, 3533 lines)

| File | Lines | Contents |
|---|--:|---|
| `Runs.lean` | 197 | Tests for the facts of the toy machine's runs and for item 5 on traces |
| `World.lean` | 136 | Tests for the toy's trace properties and closed world |
| `Out.lean` | 153 | Tests for the bytes an era has emitted as a monotone list |
| `Bill.lean` | 467 | Tests for the bill and its fuel |
| `Era.lean` | 278 | Tests for the crash registry of an era |
| `Fair.lean` | 245 | Tests for the rules at exact counts and the wait on a fairness witness |
| `Halted.lean` | 139 | Tests for the mirror of a halted hart |
| `Device.lean` | 192 | Tests for the device's standing promise |
| `Harts.lean` | 168 | Tests for the two harts with their promises |
| `Liveness.lean` | 153 | Tests for items 4 and 5 and the toy's theorem |
| `Safety.lean` | 61 | Tests for the safety half of the toy's theorem |
| `Budget.lean` | 554 | Tests of ToyMach with units |
| `Lang.lean` | 368 | Tests for the toy machine's language |
| `Rules.lean` | 422 | Tests for the toy machine's rules for single instructions |

### `LantanaTest/CrashRegistry/` (3 files, 747 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 214 | Tests for the crash registry's foundation |
| `Crash.lean` | 226 | Tests for the crash of a crash registry |
| `Operations.lean` | 307 | Tests for the members' operations of the crash registry |

### `LantanaTest/Events/` (4 files, 531 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 192 | A language whose steps emit events: the language, its world, its state interpretation |
| `Run.lean` | 104 | A language whose steps emit events: runs |
| `Step.lean` | 110 | A language whose steps emit events: the step rule and the counter |
| `Adequacy.lean` | 125 | A language whose steps emit events: the property and the end-to-end theorem |

### `LantanaTest/HeapLang/` (19 files, 3512 lines)

| File | Lines | Contents |
|---|--:|---|
| `FlagInterface.lean` | 116 | A client against the specification of `Flag.set`, closed by `Flag.set_spec` |
| `QueueEnvelope.lean` | 187 | The task queue over an envelope of stored claims |
| `TaskQueueUse.lean` | 96 | A use of the task queue by a client that is not reentrant |
| `QueueClaims.lean` | 74 | The task queue with known claims |
| `QueueClient.lean` | 643 | The reentrant client of the task queue, at a knowledge of its tasks |
| `QueueClaimsClient.lean` | 228 | The reentrant client of the task queue, with known claims |
| `QueueProviders.lean` | 260 | The task queue with providers that only submit |
| `Examples.lean` | 158 | Tests of the examples |
| `ExamplesAdequacy.lean` | 76 | Tests of the case studies that test the adequacy theorem |
| `ExamplesCoin.lean` | 55 | Tests of the coin (`Lantana.HeapLang.Examples.Coin`) |
| `ExamplesQueue.lean` | 168 | Tests of the queue, the task queue and its reentrant clients |
| `ExamplesTicketLock.lean` | 116 | Tests of the ticket lock |
| `ExamplesTicketLock2.lean` | 103 | Tests of the starvation-free ticket lock (`TicketLock2`) and its client (`TicketLock2Client`) |
| `ExamplesTicketLockMono.lean` | 133 | Tests of the ticket lock with a monotone `next` |
| `FairnessDecl.lean` | 228 | Tests for the declared fairness assumptions (`Lantana.ProgramLogic.Fairness`, `Lantana.HeapLang.Fairness`) |
| `Language.lean` | 77 | HeapLang smoke tests |
| `Laws.lean` | 315 | Tests for the program logic of HeapLang |
| `Loops.lean` | 310 | Tests for HeapLang's laws and step tactics at coinduction hypotheses |
| `SpecRules.lean` | 169 | Tests for HeapLang's laws and step tactics at an arbitrary call specification `J` |

### `LantanaTest/Crash/` (6 files, 1526 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 244 | A language whose threads crash: the language, its world, its state interpretation |
| `Step.lean` | 188 | A language whose threads crash: the step rule and the facts about the pool |
| `Kill.lean` | 397 | A language whose threads crash: the shared invariant and the killer |
| `Reviver.lean` | 110 | A language whose threads crash: the reviver |
| `Worker.lean` | 240 | A language whose threads crash: the worker |
| `Adequacy.lean` | 347 | A language whose threads crash: the closed systems and their liveness |

### `LantanaTest/CrashGroup/` (6 files, 1613 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 327 | A group of workers crashed together: the language, its world, its state interpretation |
| `Step.lean` | 250 | A group of workers crashed together: the step rule and the facts about the pool |
| `Group.lean` | 283 | A group of workers crashed together: the group and its membership |
| `Killer.lean` | 182 | A group of workers crashed together: the killer |
| `Worker.lean` | 370 | A group of workers crashed together: a worker |
| `Adequacy.lean` | 201 | A group of workers crashed together: the closed system and its liveness |

## The roots (2 files, 80 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lantana.lean` | 28 | (no module docstring) |
| `LantanaTest.lean` | 52 | (no module docstring) |
