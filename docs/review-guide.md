# Review guide: the files of Lantana

Every Lean file of `Lantana/` and `LantanaTest/` once, with its length in lines and what
it contains: the heading of its module docstring, or the docstring's first sentence. The files
are grouped by part (the layers and the languages of the library in the order of
`scripts/check-imports.sh`, then the tests and the two root modules) and by directory, in the
order of their imports; a row names a file of the directory of its heading.
`scripts/gen-guide.py` writes the tables and `scripts/check-guide.py` checks them. Text between
`<!-- prose -->` and `<!-- end prose -->` is written by hand, and the generator keeps it.

<!-- prose -->
Reading order: the interface and its models (`BaseLogic`, with `docs/interface.md`), the
judgment (`ProgramLogic`), guarantees, temporal formulas and adequacy (`Trace`), then a language
and its case studies (`HeapLang`). `Prelude`, `Temporal` and `Algebra` are read as needed; the
budgets, the toy machine and the examples of `Lantana/Examples/` come after. In each layer the
common part comes first, then the directories `Ranks/`, `Knowledge/` and `Combined/`
(`docs/interface.md`, §3).
<!-- end prose -->

## `Init` (1 file, 14 lines)

<!-- prose -->
The environment of every module: Iris-Lean's attributes, notations and linters.
<!-- end prose -->

### `Lantana/` (1 file, 14 lines)

| File | Lines | Contents |
|---|--:|---|
| `Init.lean` | 14 | `Lantana.Init` |

## `Prelude` (11 files, 976 lines)

<!-- prose -->
Identifiers, finite maps, levels and ordinals, and facts on standard types; no logic.
<!-- end prose -->

### `Lantana/Prelude/` (10 files, 959 lines)

| File | Lines | Contents |
|---|--:|---|
| `FunMap.lean` | 39 | Functions as partial maps |
| `GenMap.lean` | 96 | Finite maps of a camera |
| `Level.lean` | 98 | Levels |
| `List.lean` | 66 | Facts on `List` and `Option` |
| `Nat.lean` | 35 | Least witnesses on `Nat` |
| `Ordinal.lean` | 141 | Ordinals: layers, fuel and the fair-scheduler bound |
| `Qp.lean` | 22 | Positive rationals |
| `NatMap.lean` | 249 | Finite maps and sets keyed by naturals |
| `OrdinalLevel.lean` | 33 | The ordinals as levels |
| `Ids.lean` | 180 | Identifiers: threads, obligations, fairness witnesses, parents |

### `Lantana/` (1 file, 17 lines)

| File | Lines | Contents |
|---|--:|---|
| `Prelude.lean` | 17 | The prelude: identifiers, finite maps, levels, ordinals, and facts on standard types |

## `Temporal` (13 files, 2032 lines)

<!-- prose -->
Traces, trace properties and thread systems, and the attempt–grant theory of fairness, with no
separation logic and no language (`docs/temporal.md`).
<!-- end prose -->

### `Lantana/Temporal/` (5 files, 793 lines)

| File | Lines | Contents |
|---|--:|---|
| `Trace.lean` | 156 | Traces and trace properties |
| `TracePropRules.lean` | 397 | Rules of trace entailment |
| `LeadsTo.lean` | 136 | Leads-to |
| `ThreadSystem.lean` | 89 | Thread systems |
| `Fairness.lean` | 15 | The attempt–grant theory of fairness: assumptions, recipes, scheduling and labelling |

### `Lantana/Temporal/Fairness/` (7 files, 1226 lines)

| File | Lines | Contents |
|---|--:|---|
| `MissHit.lean` | 294 | The engine: miss–hit fairness on positions |
| `AttemptGrant.lean` | 212 | The core: attempt–grant fairness over trace properties |
| `FairnessAssumption.lean` | 189 | Fairness assumptions |
| `Action.lean` | 122 | Actions: strong and weak fairness, the recipes `strong` and `weak` |
| `OwnView.lean` | 120 | The recipe `own`: a thread's view of an action |
| `Scheduling.lean` | 93 | Fair scheduling |
| `FairLabel.lean` | 196 | Fair labelling |

### `Lantana/` (1 file, 13 lines)

| File | Lines | Contents |
|---|--:|---|
| `Temporal.lean` | 13 | The temporal layer: traces, trace properties, thread systems and fairness |

## `Algebra` (7 files, 1361 lines)

<!-- prose -->
Measures and the cameras that the obligation model is built from.
<!-- end prose -->

### `Lantana/Algebra/` (6 files, 1347 lines)

| File | Lines | Contents |
|---|--:|---|
| `ListOfSets.lean` | 167 | Lists of finite sets |
| `AuthMra.lean` | 212 | Authoritative monotone knowledge |
| `Measure.lean` | 199 | Measures |
| `OCM.lean` | 241 | Ordered commutative monoids |
| `BCred.lean` | 247 | Bounded credits |
| `Bank.lean` | 281 | The bank camera |

### `Lantana/` (1 file, 14 lines)

| File | Lines | Contents |
|---|--:|---|
| `Algebra.lean` | 14 | Measures, ordered monoids, the cameras of fuel, credits and monotone knowledge |

## `BaseLogic` (48 files, 14405 lines)

<!-- prose -->
The interface over `PROP` (`Logic.lean`), the fancy update and invariants over it, the ghost
libraries (`Ghost/`), the obligation model (`Obligations/`, `docs/model.md`) and the flat world;
`Ranks/` is the tower as a model and the base logic at a world (`docs/interface.md`, §1).
<!-- end prose -->

### `Lantana/BaseLogic/` (11 files, 1600 lines)

| File | Lines | Contents |
|---|--:|---|
| `Logic.lean` | 107 | The logic of Lantana, as an interface |
| `CoPset.lean` | 73 | `CoPset` masks over the names of a registry |
| `BigOp.lean` | 198 | Big separating conjunctions over maps, sets and lists |
| `FUpd.lean` | 347 | The fancy update |
| `Flat.lean` | 64 | The flat model of the logic |
| `LockLevel.lean` | 100 | Lock levels |
| `Invariants.lean` | 129 | Invariants |
| `CInvariants.lean` | 245 | Cancelable invariants |
| `InvHeap.lean` | 293 | Invariant locations |
| `Obligations.lean` | 28 | The obligation model: obligations, witnesses, the forest and the model update |
| `Ranks.lean` | 16 | The base logic in the tower: worlds, ranks, the floor and the classes at a world |

### `Lantana/BaseLogic/Ghost/` (8 files, 2138 lines)

| File | Lines | Contents |
|---|--:|---|
| `Res.lean` | 188 | Ghost resources of discrete cameras |
| `Own.lean` | 281 | Ownership of ghost state |
| `GhostMap.lean` | 468 | Ghost maps |
| `GhostVar.lean` | 174 | Ghost variables |
| `MonoList.lean` | 240 | Ghost state for append-only lists |
| `MonoNat.lean` | 172 | Monotone natural numbers |
| `GenHeap.lean` | 450 | The generalized heap |
| `MonoZ.lean` | 165 | Monotone non-negative integers |

### `Lantana/BaseLogic/Obligations/` (20 files, 8799 lines)

| File | Lines | Contents |
|---|--:|---|
| `Obligation.lean` | 236 | Obligations |
| `Witness.lean` | 166 | Witnesses |
| `ModelHistory.lean` | 301 | The model history |
| `ModelRel.lean` | 374 | Round relations of the obligation model |
| `Forest.lean` | 903 | The obligation forest: pure part |
| `OSatGhost.lean` | 538 | The ghost state of obligations |
| `OSat.lean` | 506 | The invariant of the obligations |
| `FairWitness.lean` | 176 | Fairness witnesses |
| `OForestGhost.lean` | 226 | The ghost state of the obligation forest |
| `OForestNodes.lean` | 400 | The nodes of the obligation forest |
| `OInv.lean` | 126 | Invariants over the state of an obligation |
| `OWit.lean` | 512 | The ghost state of witnesses |
| `ForestMaps.lean` | 376 | The authoritative maps of the obligation forest |
| `OPredsBase.lean` | 442 | The user-facing predicates on obligations and witnesses |
| `OFair.lean` | 751 | The ghost state of fairness witnesses |
| `OForest.lean` | 613 | The obligation forest and the threads |
| `MUpd.lean` | 598 | The model interpretation and the model update |
| `OForestSteps.lean` | 482 | The obligation forest: rules for obligations |
| `OPreds.lean` | 333 | The children predicates |
| `Rounds.lean` | 740 | The forest operations as model updates |

### `Lantana/BaseLogic/Ranks/` (8 files, 1839 lines)

| File | Lines | Contents |
|---|--:|---|
| `Floor.lean` | 80 | The floor of a proposition, in the proof mode |
| `World.lean` | 392 | The worlds of the tower |
| `Logic.lean` | 155 | The tower of worlds, a model of the logic |
| `ClosedWorld.lean` | 97 | Closed worlds |
| `Ghost.lean` | 223 | The ranks of ghost ownership |
| `Invariants.lean` | 178 | The ranks of invariants |
| `AtWorld.lean` | 199 | The classes of the base logic at a world |
| `Obligations.lean` | 515 | The ranks of the obligation model |

### `Lantana/` (1 file, 29 lines)

| File | Lines | Contents |
|---|--:|---|
| `BaseLogic.lean` | 29 | The base logic: ghost state, the fancy update, invariants and the obligation model |

## `ProgramLogic` (32 files, 10471 lines)

<!-- prose -->
Languages and configurations, the obligation-forest interface, `lWP` with its coinduction, call
specifications and their closing (`docs/program-logic.md`); `Ranks.lean` gives the classes at a
world, `Knowledge/` the claims about code and `Combined/` the claims in the tower.
<!-- end prose -->

### `Lantana/ProgramLogic/` (26 files, 9376 lines)

| File | Lines | Contents |
|---|--:|---|
| `Language.lean` | 127 | Lantana's additions to Iris-Lean's language interface |
| `Notation.lean` | 360 | Notations for the liveness weakest precondition |
| `CallSpec.lean` | 309 | Call specifications |
| `Configuration.lean` | 391 | Configurations, thread steps, runs, and Lantana's language as a thread system |
| `Fairness.lean` | 119 | Declared fairness assumptions |
| `HistoryInterp.lean` | 240 | The history of configurations and the state interpretation |
| `TemporalRegistry.lean` | 387 | The temporal registry |
| `TemporalClass.lean` | 132 | The ghost state of the temporal layer |
| `OblForest.lean` | 1175 | The obligation-forest interface |
| `ModelUpdate.lean` | 274 | The rules of the model update |
| `OblPredicates.lean` | 357 | The rules of the obligation predicates |
| `OblWitness.lean` | 426 | Witness induction and fairness witnesses |
| `OblForestRules.lean` | 583 | The model updates of the obligation forest |
| `WeakestPreStep.lean` | 438 | One step of the liveness weakest precondition |
| `WeakestPre.lean` | 634 | The liveness weakest precondition `lWP` |
| `Coind.lean` | 245 | Loops by coinduction: the tactic `lwp_coind` |
| `WeakestPreRules.lean` | 580 | The rules of the liveness weakest precondition |
| `Call.lean` | 72 | Calls of a call specification |
| `Lifting.lean` | 818 | Lifting lemmas |
| `Closing.lean` | 547 | Closing a call specification |
| `OwnedActions.lean` | 361 | Actions owned by threads |
| `PureSteps.lean` | 256 | Pure steps |
| `EctxLifting.lean` | 216 | Lifting lemmas for languages with evaluation contexts |
| `Ranks.lean` | 308 | The program logic in the tower |
| `Knowledge.lean` | 10 | Claims: code stored at a knowledge, what is known, and a family read along a key |
| `Combined.lean` | 11 | Claims in the tower of worlds: at a rank, stored by a world, and as formulas |

### `Lantana/ProgramLogic/Knowledge/` (2 files, 418 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 321 | Claims: code stored at a knowledge |
| `Along.lean` | 97 | A family of claims read along a key |

### `Lantana/` (1 file, 32 lines)

| File | Lines | Contents |
|---|--:|---|
| `ProgramLogic.lean` | 32 | The program logic: configurations, the obligation-forest interface, `lWP` and its rules |

### `Lantana/ProgramLogic/Combined/` (3 files, 645 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 157 | Claims at a rank of the tower |
| `WorldClaims.lean` | 152 | The claims of a world |
| `Formula.lean` | 336 | Formulas for the live judgment |

## `Trace` (35 files, 8882 lines)

<!-- prose -->
Guarantees and records, the registry of temporal formulas, the crash registry and the adequacy
proof (`docs/adequacy.md`, `docs/crash-registry.md`); `Ranks/` has the forms at the rank of a
content and adequacy at a world.
<!-- end prose -->

### `Lantana/Trace/` (13 files, 3479 lines)

| File | Lines | Contents |
|---|--:|---|
| `StateAtom.lean` | 58 | The state atoms |
| `Guarantee.lean` | 498 | Temporal guarantees `P ⊨ₜ[s] G`: records, bundles and the one-step property |
| `GuaranteeRules.lean` | 412 | Rules for temporal guarantees |
| `Knowledge.lean` | 38 | The records as stratified knowledge |
| `TemporalFormula.lean` | 377 | Temporal formulas: the registry, `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar` |
| `TemporalFormulaRules.lean` | 919 | Rules for the temporal formulas `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar` |
| `TemporalFormulaRun.lean` | 688 | The run: certification of the registry, and the loops that read the formulas off a run |
| `GuaranteeInfer.lean` | 269 | Inferring guarantees |
| `Cameras.lean` | 86 | The cameras of the temporal layer |
| `GuaranteeRec.lean` | 88 | Guarantees of fixpoints |
| `Adequacy.lean` | 13 | The adequacy proof: allocation, one step, the run, and the two theorems |
| `CrashRegistry.lean` | 13 | The crash registry: the shared ghost state of a group of threads that crash together |
| `Ranks.lean` | 20 | The trace layer at the ranks of the tower: the forms at the rank of their content |

### `Lantana/Trace/Adequacy/` (5 files, 1389 lines)

| File | Lines | Contents |
|---|--:|---|
| `Alloc.lean` | 64 | Adequacy: allocating the ghost state |
| `Step.lean` | 349 | Adequacy: facts about one step |
| `RunStep.lean` | 446 | Adequacy: one step of the run |
| `Temporal.lean` | 355 | Adequacy (Theorem 1) |
| `Safety.lean` | 175 | Adequacy: safety |

### `Lantana/Trace/CrashRegistry/` (5 files, 1833 lines)

| File | Lines | Contents |
|---|--:|---|
| `Bookkeeping.lean` | 531 | The bookkeeping of a crash registry |
| `Basic.lean` | 590 | The crash registry: definitions, opening, starting and the guarantee |
| `Crash.lean` | 261 | The crash registry: the crash of a group |
| `Operations.lean` | 400 | The crash registry: the members' operations |
| `Traces.lean` | 51 | The crash registry: response properties from its reading |

### `Lantana/Trace/Ranks/` (11 files, 2161 lines)

| File | Lines | Contents |
|---|--:|---|
| `AtWorld.lean` | 69 | The classes of the trace layer at a world |
| `Guarantee.lean` | 47 | Guarantees at the rank of the content |
| `Adequacy.lean` | 438 | Adequacy at a world, with a resource of a rank |
| `GuaranteeRules.lean` | 113 | Rules for temporal guarantees at the rank of the content |
| `TemporalFormula.lean` | 230 | Temporal formulas at the rank of the content: `alwaysI`, `untilI`, `finallyI`, `untilIDone` |
| `TemporalFormulaRules.lean` | 536 | Rules for the temporal formulas at the rank of the content |
| `TemporalFormulaRun.lean` | 106 | The guarantees of the temporal formulas at the rank of the content |
| `CrashRegistry.lean` | 255 | The crash registry at the ranks of the tower |
| `GuaranteeInfer.lean` | 149 | Inferring guarantees: the temporal formulas |
| `GuaranteeRec.lean` | 52 | Guarantees of fixpoints at the rank of the content |
| `GuaranteeSaved.lean` | 166 | Temporal formulas in ghost state |

### `Lantana/` (1 file, 20 lines)

| File | Lines | Contents |
|---|--:|---|
| `Trace.lean` | 20 | The trace layer: guarantees, temporal formulas, the crash registry and adequacy |

## `Budget.Core` (8 files, 1118 lines)

<!-- prose -->
Budgets, generic in the language: specifications that ask a unit in place of a measure
(`docs/budget.md`).
<!-- end prose -->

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

### `Lantana/Budget/` (1 file, 21 lines)

| File | Lines | Contents |
|---|--:|---|
| `Core.lean` | 21 | The budget framework |

## `HeapLang` (91 files, 26347 lines)

<!-- prose -->
The language, its laws and step tactics; the case studies in `Lantana/HeapLang/Examples/`, read
from `Flag` and `FlagFork`; the budget framework for HeapLang and the budgeted copies of the case
studies.
<!-- end prose -->

### `Lantana/HeapLang/` (10 files, 3534 lines)

| File | Lines | Contents |
|---|--:|---|
| `Syntax.lean` | 460 | HeapLang: syntax |
| `Notation.lean` | 524 | HeapLang: program notation |
| `Semantics.lean` | 459 | HeapLang: semantics |
| `Instances.lean` | 289 | HeapLang: the language instance and its class instances |
| `Fairness.lean` | 141 | Fair choices of HeapLang |
| `PrimitiveLaws.lean` | 881 | The program logic of HeapLang: ghost state, assertions, primitive laws |
| `ProofMode.lean` | 624 | Proof-mode support for HeapLang: the step tactics |
| `Ranks.lean` | 42 | HeapLang in the tower |
| `TemporalLaws.lean` | 73 | The temporal laws of HeapLang |
| `Examples.lean` | 41 | (no module docstring) |

### `Lantana/Budget/HeapLang/` (3 files, 481 lines)

| File | Lines | Contents |
|---|--:|---|
| `Size.lean` | 56 | The size of HeapLang code |
| `ProofMode.lean` | 393 | Proof-mode support for the gas of HeapLang code |
| `Examples.lean` | 32 | (no module docstring) |

### `Lantana/HeapLang/Examples/` (36 files, 9528 lines)

| File | Lines | Contents |
|---|--:|---|
| `Cameras.lean` | 149 | The cameras of the examples |
| `ExtendedInt.lean` | 120 | Integers extended with `±∞` |
| `Flag.lean` | 475 | The flag |
| `Lib.lean` | 100 | Lemmas shared by the examples |
| `FlagStable.lean` | 439 | The stable flag |
| `Nondet.lean` | 286 | Nested waits to a nondeterministic depth |
| `Task.lean` | 71 | Stored tasks |
| `FlagSpec.lean` | 124 | What a client knows of a flag |
| `TaskClaims.lean` | 100 | Stored tasks as known claims |
| `Handoff.lean` | 456 | A handoff cell |
| `TicketLock2.lean` | 22 | A starvation-free ticket lock |
| `TicketLock.lean` | 24 | A ticket lock that can be deleted |
| `TicketLock2Iface.lean` | 186 | The starvation-free ticket lock as a library of operations |
| `TicketLockMono.lean` | 520 | The ticket lock whose guarantee records that `next` never decreases |
| `Queue.lean` | 22 | A queue protected by a ticket lock, whose elements carry obligations |
| `TaskQueue.lean` | 571 | A task queue, run by a forked worker thread |
| `World.lean` | 86 | A closed world for the examples |
| `CertDischarge.lean` | 338 | A discharge in the pre-step modality, with nested structures |
| `FlagClient.lean` | 402 | A client of the flag: one thread sets it, another waits for it |
| `FlagFork.lean` | 357 | A flag set by a forked thread |
| `HandoffClient.lean` | 494 | A client of the handoff |
| `NonstrictMove.lean` | 209 | A move below an obligation of the same layer is unsound |
| `Paradox.lean` | 462 | The no-fuel rule and two loops |
| `QueueEnvelope.lean` | 187 | The task queue over an envelope of stored claims |
| `TaskQueueClient.lean` | 611 | A client of the task queue: a reentrant task |
| `TicketLock2Client.lean` | 346 | A client of the starvation-free ticket lock |
| `Coin.lean` | 304 | A thread that waits for a fair coin |
| `FlagStableClient.lean` | 74 | A client of the stable flag: one thread sets it, another waits for it |
| `HandoffFlagStableClient.lean` | 72 | A client of the handoff over the stable flag |
| `QueueClaims.lean` | 74 | The task queue with known claims |
| `QueueClient.lean` | 647 | The reentrant client of the task queue, at a knowledge of its tasks |
| `TaskQueueFlagStableClient.lean` | 81 | A client of the task queue over the stable flag |
| `TicketLock2IfaceClient.lean` | 304 | The client of the ticket lock through the lock's specification |
| `QueueClaimsClient.lean` | 205 | The reentrant client of the task queue, with known claims |
| `QueueProviders.lean` | 239 | The task queue with providers that only submit |
| `TicketLock2IfaceContended.lean` | 371 | A contended client of the ticket lock through the lock's specification |

### `Lantana/` (1 file, 27 lines)

| File | Lines | Contents |
|---|--:|---|
| `HeapLang.lean` | 27 | HeapLang |

### `Lantana/Budget/` (1 file, 15 lines)

| File | Lines | Contents |
|---|--:|---|
| `HeapLang.lean` | 15 | The budget framework for HeapLang |

### `Lantana/Budget/HeapLang/Examples/` (26 files, 7029 lines)

| File | Lines | Contents |
|---|--:|---|
| `ExtendedInt.lean` | 47 | Integers extended with `±∞`, with units |
| `Flag.lean` | 258 | The flag, with units |
| `FlagStable.lean` | 261 | The stable flag, with units |
| `Nondet.lean` | 244 | Nested waits to a nondeterministic depth, with units |
| `Task.lean` | 65 | Stored tasks, with units |
| `FlagSpec.lean` | 74 | What a client knows of a flag, with units |
| `TaskClaims.lean` | 95 | Stored tasks as known claims, with units |
| `Handoff.lean` | 347 | A handoff cell, with units |
| `TicketLock2.lean` | 590 | A starvation-free ticket lock, with units |
| `TicketLock2Iface.lean` | 184 | The starvation-free ticket lock as a library of operations, with units |
| `TicketLock.lean` | 22 | A ticket lock that can be deleted, with units |
| `Queue.lean` | 815 | A queue protected by a ticket lock, with units |
| `TicketLockMono.lean` | 242 | The ticket lock whose `next` never decreases, with units |
| `CertDischarge.lean` | 256 | A commitment discharged in a pre-step modality, with units |
| `FlagClient.lean` | 351 | A client of the flag, with units |
| `FlagFork.lean` | 297 | A flag set by a forked thread, with units |
| `HandoffClient.lean` | 420 | A client of the handoff, with units |
| `TaskQueue.lean` | 544 | A task queue, run by a forked worker thread, with units |
| `TicketLock2Client.lean` | 285 | A client of the starvation-free ticket lock, with units |
| `Coin.lean` | 281 | A thread that waits for a fair coin, with units |
| `FlagStableClient.lean` | 60 | A client of the stable flag, with units |
| `HandoffFlagStableClient.lean` | 56 | A client of the handoff over the stable flag, with units |
| `TaskQueueClient.lean` | 525 | A client of the task queue, with units |
| `TicketLock2IfaceClient.lean` | 294 | The client of the ticket lock through the lock's specification, with units |
| `TaskQueueFlagStableClient.lean` | 60 | A client of the task queue over the stable flag, with units |
| `TicketLock2IfaceContended.lean` | 356 | A contended client of the ticket lock through the lock's specification, with units |

### `Lantana/HeapLang/Examples/TicketLock/` (4 files, 2167 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 639 | The ticket lock: program, ghost state and invariant |
| `Guarantee.lean` | 353 | The ticket lock: guarantees and traces |
| `Specs.lean` | 496 | The ticket lock: `init`, `release` and `delete` |
| `Acquire.lean` | 679 | The ticket lock: `acquire` |

### `Lantana/HeapLang/Examples/TicketLock2/` (3 files, 1106 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 313 | The starvation-free ticket lock: program, ghost state and invariant |
| `Guarantee.lean` | 182 | The starvation-free ticket lock: guarantees and traces |
| `Specs.lean` | 611 | The starvation-free ticket lock: specifications |

### `Lantana/Budget/HeapLang/Examples/TicketLock/` (4 files, 1359 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 176 | The ticket lock with units: invariant |
| `Guarantee.lean` | 164 | The ticket lock with units: guarantees |
| `Specs.lean` | 449 | The ticket lock with units: `init`, `release` and `delete` |
| `Acquire.lean` | 570 | The ticket lock with units: `acquire` |

### `Lantana/HeapLang/Examples/Queue/` (3 files, 1101 lines)

| File | Lines | Contents |
|---|--:|---|
| `Defs.lean` | 297 | The queue: program, ghost state and invariants |
| `Guarantee.lean` | 99 | The queue: guarantees and traces |
| `Specs.lean` | 705 | The queue: specifications |

## `ToyMach` (39 files, 10104 lines)

<!-- prose -->
The toy machine: its language and rules over the interface, then its verified system at one world
in `Lantana/ToyMach/System/`, and the same with units (`docs/toymach.md`).
<!-- end prose -->

### `Lantana/ToyMach/` (20 files, 6428 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 220 | ToyMach: the language |
| `Prog.lean` | 120 | ToyMach: the order on programs |
| `Step.lean` | 347 | ToyMach: the steps |
| `Shape.lean` | 252 | ToyMach: the shape of the pool |
| `Spec.lean` | 243 | ToyMach: the trace properties |
| `Runs.lean` | 193 | ToyMach: facts of the runs |
| `BytesLive.lean` | 115 | ToyMach: item 5 on traces |
| `Crash.lean` | 237 | ToyMach: crashed threads |
| `Fairness.lean` | 413 | ToyMach: the declared fairness assumptions |
| `Resources.lean` | 640 | ToyMach: the ghost state |
| `Ledger.lean` | 920 | ToyMach: the ledger and the state interpretation |
| `Readings.lean` | 60 | ToyMach: the readings of the system's formulas |
| `BaseLemmas.lean` | 977 | ToyMach: the weakest preconditions and the base lemmas |
| `Ranks.lean` | 218 | ToyMach in the tower |
| `Safety.lean` | 42 | ToyMach: the safety half of the theorem |
| `Init.lean` | 146 | ToyMach: the initial resources |
| `Liveness.lean` | 134 | ToyMach: items 4 and 5 |
| `RulesAt.lean` | 834 | ToyMach: the rules at exact counts and a bill |
| `Rules.lean` | 295 | ToyMach: the rules for single instructions |
| `System.lean` | 22 | The verified system of ToyMach |

### `Lantana/Budget/ToyMach/` (2 files, 206 lines)

| File | Lines | Contents |
|---|--:|---|
| `Rules.lean` | 188 | ToyMach with units: the rules |
| `System.lean` | 18 | The verified system of ToyMach with units |

### `Lantana/ToyMach/System/` (9 files, 2641 lines)

| File | Lines | Contents |
|---|--:|---|
| `World.lean` | 218 | ToyMach: the closed world and adequacy |
| `EraRegistry.lean` | 558 | ToyMach: the crash registry of an era |
| `Invariants.lean` | 454 | ToyMach: the invariants of the safety properties |
| `EraCut.lean` | 147 | ToyMach: the power cut on the crash registry of an era |
| `Wait.lean` | 232 | ToyMach: the secondary's wait for the flag |
| `Device.lean` | 271 | ToyMach: the device with its standing promise |
| `Harts.lean` | 518 | ToyMach: the two harts with their promises |
| `Programs.lean` | 169 | ToyMach: the power thread and the start |
| `Liveness.lean` | 74 | ToyMach: the toy's theorem |

### `Lantana/` (1 file, 37 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 37 | ToyMach |

### `Lantana/Budget/` (1 file, 14 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 14 | The budget framework for ToyMach |

### `Lantana/Budget/ToyMach/System/` (6 files, 778 lines)

| File | Lines | Contents |
|---|--:|---|
| `EraRegistry.lean` | 143 | ToyMach with units: a thread's promise |
| `Wait.lean` | 142 | ToyMach with units: the secondary's wait for the flag |
| `Device.lean` | 129 | ToyMach with units: the device with its standing promise |
| `Harts.lean` | 244 | ToyMach with units: the two harts with their promises |
| `Programs.lean` | 55 | ToyMach with units: the power thread and the start |
| `Liveness.lean` | 65 | ToyMach with units: the toy's theorem |

## `Budget` (1 file, 20 lines)

<!-- prose -->
The entry of the budget tree.
<!-- end prose -->

### `Lantana/` (1 file, 20 lines)

| File | Lines | Contents |
|---|--:|---|
| `Budget.lean` | 20 | Budgets |

## `Examples` (29 files, 4844 lines)

<!-- prose -->
Developments at one world beside the case studies: each foundation alone and their meeting
(`Foundations/`), and languages whose steps emit events or crash threads.
<!-- end prose -->

### `Lantana/Examples/Foundations/` (8 files, 1333 lines)

| File | Lines | Contents |
|---|--:|---|
| `Storage.lean` | 78 | Higher-order storage, by ranks alone |
| `Claims.lean` | 211 | Claims over an abstract model, on the side of knowledge |
| `ClaimsFlat.lean` | 74 | Claims at the flat model |
| `Callback.lean` | 367 | A reentrant callback, by knowledge alone |
| `ClaimsTower.lean` | 81 | Claims at a rank of the tower |
| `CallbackFlat.lean` | 134 | The reentrant callback at the flat model |
| `CallbackTower.lean` | 188 | The reentrant callback at a rank of the tower |
| `FormulaCallback.lean` | 200 | The reentrant callback at a world of formulas |

### `Lantana/Examples/CrashGroup/` (6 files, 1536 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 266 | A group of workers crashed together: the language, its world, its state interpretation |
| `Step.lean` | 250 | A group of workers crashed together: the step rule and the facts about the pool |
| `Group.lean` | 283 | A group of workers crashed together: the group and its membership |
| `Killer.lean` | 182 | A group of workers crashed together: the killer |
| `Worker.lean` | 370 | A group of workers crashed together: a worker |
| `Adequacy.lean` | 185 | A group of workers crashed together: the closed system and its liveness |

### `Lantana/Examples/CrashWorker/` (6 files, 1443 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 184 | A language whose threads crash: the language, its world, its state interpretation |
| `Step.lean` | 188 | A language whose threads crash: the step rule and the facts about the pool |
| `Kill.lean` | 397 | A language whose threads crash: the shared invariant and the killer |
| `Reviver.lean` | 110 | A language whose threads crash: the reviver |
| `Worker.lean` | 240 | A language whose threads crash: the worker |
| `Adequacy.lean` | 324 | A language whose threads crash: the closed systems and their liveness |

### `Lantana/Examples/Events/` (4 files, 438 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 123 | A language whose steps emit events: the language, its world, its state interpretation |
| `Run.lean` | 97 | A language whose steps emit events: runs |
| `Step.lean` | 110 | A language whose steps emit events: the step rule and the counter |
| `Adequacy.lean` | 108 | A language whose steps emit events: the property and the end-to-end theorem |

### `Lantana/Examples/` (4 files, 76 lines)

| File | Lines | Contents |
|---|--:|---|
| `Events.lean` | 16 | A language whose steps emit events |
| `CrashWorker.lean` | 19 | A worker that crashes |
| `CrashGroup.lean` | 19 | A group of workers that crash together |
| `Foundations.lean` | 22 | The two foundations, apart and together |

### `Lantana/` (1 file, 18 lines)

| File | Lines | Contents |
|---|--:|---|
| `Examples.lean` | 18 | Examples of the two foundations and of small languages |

## `LantanaTest` (69 files, 11294 lines)

<!-- prose -->
The tests, whose directories follow those of the library.
<!-- end prose -->

### `LantanaTest/Algebra/` (1 file, 45 lines)

| File | Lines | Contents |
|---|--:|---|
| `Measure.lean` | 45 | Tests of the measure notation and of `Measure.rep` |

### `LantanaTest/` (8 files, 1016 lines)

| File | Lines | Contents |
|---|--:|---|
| `Algebra.lean` | 164 | Tests of the cameras of `Lantana.Algebra` at their instances |
| `Temporal.lean` | 87 | Tests for the language-independent trace layer (`Lantana.Temporal`) |
| `Trace.lean` | 144 | Tests for the core of the trace layer, over any world with the instances of the layer |
| `BaseLogic.lean` | 234 | Tests for the idioms of proofs written against Iris-Lean, over Lantana's fancy update at the closed world of `LantanaTest.Trace.Cameras`, with the namespaces of such a proof opened and the names unqualified |
| `ToyMach.lean` | 25 | Tests for ToyMach, one file for each part of `docs/toymach.md` |
| `Examples.lean` | 69 | Tests of the examples of small languages |
| `Budget.lean` | 272 | Tests of the budget framework |
| `HeapLang.lean` | 21 | The tests of HeapLang |

### `LantanaTest/Temporal/` (3 files, 214 lines)

| File | Lines | Contents |
|---|--:|---|
| `LeadsTo.lean` | 125 | Tests for leads-to (`Lantana.Temporal.LeadsTo`) |
| `Trace.lean` | 27 | Tests for trace properties |
| `Fairness.lean` | 62 | Tests for the attempt–grant theory of fairness (`Lantana.Temporal.Fairness`) |

### `LantanaTest/BaseLogic/` (3 files, 339 lines)

| File | Lines | Contents |
|---|--:|---|
| `FUpd.lean` | 184 | Tests for Lantana's fancy update and invariants |
| `Obligations.lean` | 85 | Tests of the pure obligation model |
| `Ranks.lean` | 70 | Tests for the ranks of a world (`Lantana/BaseLogic/Ranks/World.lean`), at a world that is a variable |

### `LantanaTest/ToyMach/` (14 files, 2304 lines)

| File | Lines | Contents |
|---|--:|---|
| `Runs.lean` | 142 | Tests for the facts of the toy machine's runs and for item 5 on traces |
| `World.lean` | 103 | Tests for the toy's trace properties and closed world |
| `Lang.lean` | 241 | Tests for the toy machine's language |
| `Rules.lean` | 286 | Tests for the toy machine's rules for single instructions |
| `Out.lean` | 108 | Tests for the bytes an era has emitted as a monotone list |
| `Bill.lean` | 285 | Tests for the bill and its fuel |
| `Era.lean` | 225 | Tests for the crash registry of an era |
| `Fair.lean` | 116 | Tests for the rules at exact counts and the wait on a fairness witness |
| `Halted.lean` | 86 | Tests for the mirror of a halted hart |
| `Device.lean` | 125 | Tests for the device's standing promise |
| `Harts.lean` | 80 | Tests for the two harts with their promises |
| `Liveness.lean` | 106 | Tests for items 4 and 5 and the toy's theorem |
| `Safety.lean` | 32 | Tests for the safety half of the toy's theorem |
| `Budget.lean` | 369 | Tests of ToyMach with units |

### `LantanaTest/Trace/CrashRegistry/` (3 files, 596 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 152 | Tests for the crash registry's foundation |
| `Crash.lean` | 184 | Tests for the crash of a crash registry |
| `Operations.lean` | 260 | Tests for the members' operations of the crash registry |

### `LantanaTest/Trace/` (6 files, 824 lines)

| File | Lines | Contents |
|---|--:|---|
| `CrashRegistry.lean` | 16 | The crash registry |
| `Cameras.lean` | 152 | The closed world of the tests |
| `Guarantee.lean` | 46 | Tests for temporal guarantees |
| `TemporalFormula.lean` | 107 | Tests for the temporal formulas |
| `TemporalFormulaRules.lean` | 94 | Tests for the rules of the temporal formulas (`Lantana.Trace.TemporalFormulaRules`), over any world with the instances of the trace layer and two propositions `A`, `B` of rank zero |
| `GuaranteeInfer.lean` | 409 | Tests for guarantee inference at an explicit rank (`GuarOfAt`, `IntoGuarAt`), where no rank of a connective or of a temporal formula is computed |

### `LantanaTest/ProgramLogic/` (10 files, 3165 lines)

| File | Lines | Contents |
|---|--:|---|
| `Notation.lean` | 135 | Tests of the `lWP` notations with a dummy instance, whose call specifications are numbers (`Lwp.noSpec` is `0`) and whose hypotheses are booleans (`Lwp.noHyp` is `false`) |
| `CallSpec.lean` | 247 | Tests for `lWP` against a call specification (`Lantana.ProgramLogic.CallSpec`, `Call` and `Closing`), over an arbitrary language at a world |
| `Coind.lean` | 508 | Tests for `lWP` with coinduction hypotheses, over an arbitrary language |
| `OblForest.lean` | 303 | Tests for the interface of fairness witnesses (`Fair.*`) |
| `OblForestRules.lean` | 203 | Tests for the derived rules of the obligation-forest interface |
| `OwnedActions.lean` | 579 | Tests for fairness assumptions owned by threads (`Fairness.OwnedActions`), over a language with a picker, which owns an assumption "the pick returns `k`" for every number, and a tosser, which owns "the toss returns `0`" |
| `WeakestPre.lean` | 118 | Tests for the liveness weakest precondition `lWP` |
| `Lifting.lean` | 522 | Tests for the lifting lemmas with the bill presented after the step, `lwp_lift_step_nodes_si_late`, and in the shape of Iris-Lean's `wp_lift_step`, `lwp_lift_step_nodes_fupd` and `lwp_lift_step_fupd` |
| `WeakestPreRules.lean` | 455 | Tests for the custody of the state interpretation (`lwp_stateInterp_mupd`, `lwp_stateInterp_mupd_mask`, `mupd_of_stateInterp`) with the base forms of the forest operations (`Obl.new_mupdBase`), over a language of workers whose state interpretation is a ledger of the threads' bills |
| `TemporalRegistry.lean` | 95 | Tests for the temporal registry at the closed world of `LantanaTest.Trace.Cameras` for HeapLang |

### `LantanaTest/HeapLang/` (6 files, 1191 lines)

| File | Lines | Contents |
|---|--:|---|
| `Fairness.lean` | 178 | Tests for the declared fairness assumptions (`Lantana.ProgramLogic.Fairness`, `Lantana.HeapLang.Fairness`) |
| `Instances.lean` | 77 | HeapLang smoke tests |
| `Laws.lean` | 330 | Tests for the program logic of HeapLang |
| `SpecRules.lean` | 169 | Tests for HeapLang's laws and step tactics at an arbitrary call specification `J` |
| `Examples.lean` | 127 | Tests of the examples of HeapLang |
| `Loops.lean` | 310 | Tests for HeapLang's laws and step tactics at coinduction hypotheses |

### `LantanaTest/Trace/Ranks/` (4 files, 361 lines)

| File | Lines | Contents |
|---|--:|---|
| `GuaranteeSaved.lean` | 66 | Tests for saved guarantees (`Lantana/Trace/Ranks/GuaranteeSaved.lean`) |
| `TemporalFormulaRun.lean` | 62 | Tests for the run of the trace layer |
| `Adequacy.lean` | 77 | Tests for adequacy |
| `GuaranteeRules.lean` | 156 | Tests for two statement forms |

### `LantanaTest/BaseLogic/Obligations/` (6 files, 560 lines)

| File | Lines | Contents |
|---|--:|---|
| `MUpd.lean` | 25 | Tests for the model at the closed world of `LantanaTest.Trace.Cameras` over HeapLang |
| `OFair.lean` | 170 | Tests for the ghost state of fairness witnesses at the closed world of `LantanaTest.Trace.Cameras`, with assumptions indexed by `Nat` |
| `OForest.lean` | 111 | Tests for the obligation forest at the closed world of `LantanaTest.Trace.Cameras` |
| `OPreds.lean` | 140 | Tests for the model behind the sealed obligation-forest interface, at the closed world of `LantanaTest.Trace.Cameras` with assumptions indexed by `Empty` |
| `OSat.lean` | 70 | Tests for the ghost state of obligations at the closed world of `LantanaTest.Trace.Cameras` |
| `OWit.lean` | 44 | Tests for the ghost state of witnesses at the closed world of `LantanaTest.Trace.Cameras` |

### `LantanaTest/BaseLogic/Ranks/` (1 file, 196 lines)

| File | Lines | Contents |
|---|--:|---|
| `ClosedWorld.lean` | 196 | Tests for closed worlds (`Lantana/BaseLogic/Ranks/ClosedWorld.lean`), with `Iris` and `Lantana` open and no instance or rank written |

### `LantanaTest/HeapLang/Examples/` (4 files, 483 lines)

| File | Lines | Contents |
|---|--:|---|
| `Flag.lean` | 109 | A client against the specification of `Flag.set`, closed by `Flag.set_spec` |
| `TaskQueue.lean` | 96 | A use of the task queue by a client that is not reentrant |
| `TicketLock.lean` | 187 | Tests of the ticket locks |
| `Queue.lean` | 91 | Tests of the queue, the task queue and its clients |

## The roots (2 files, 71 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lantana.lean` | 23 | (no module docstring) |
| `LantanaTest.lean` | 48 | (no module docstring) |
