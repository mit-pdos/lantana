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

## `Prelude` (11 files, 1008 lines)

<!-- prose -->
Identifiers, finite maps, levels and ordinals, and facts on standard types; no logic.
<!-- end prose -->

### `Lantana/Prelude/` (10 files, 990 lines)

| File | Lines | Contents |
|---|--:|---|
| `FunMap.lean` | 39 | Functions as partial maps |
| `GenMap.lean` | 96 | Finite maps of a camera |
| `Level.lean` | 98 | Levels |
| `List.lean` | 88 | Facts on `List` and `Option` |
| `Nat.lean` | 35 | Least witnesses on `Nat` |
| `Ordinal.lean` | 141 | Ordinals: layers, fuel and the fair-scheduler bound |
| `Qp.lean` | 39 | Positive rationals |
| `NatMap.lean` | 241 | Finite maps and sets keyed by naturals |
| `OrdinalLevel.lean` | 33 | The ordinals as levels |
| `Ids.lean` | 180 | Identifiers: threads, obligations, fairness witnesses, parents |

### `Lantana/` (1 file, 18 lines)

| File | Lines | Contents |
|---|--:|---|
| `Prelude.lean` | 18 | The prelude: identifiers, finite maps, levels, ordinals, and facts on standard types |

## `Temporal` (13 files, 2019 lines)

<!-- prose -->
Traces, trace properties and thread systems, and the attempt–grant theory of fairness, with no
separation logic and no language (`docs/temporal.md`).
<!-- end prose -->

### `Lantana/Temporal/` (5 files, 788 lines)

| File | Lines | Contents |
|---|--:|---|
| `Trace.lean` | 164 | Traces and trace properties |
| `TracePropRules.lean` | 384 | Rules of trace entailment |
| `LeadsTo.lean` | 136 | Leads-to |
| `ThreadSystem.lean` | 89 | Thread systems |
| `Fairness.lean` | 15 | The attempt–grant theory of fairness: assumptions, recipes, scheduling and labelling |

### `Lantana/Temporal/Fairness/` (7 files, 1218 lines)

| File | Lines | Contents |
|---|--:|---|
| `MissHit.lean` | 290 | The engine: miss–hit fairness on positions |
| `AttemptGrant.lean` | 212 | The core: attempt–grant fairness over trace properties |
| `FairnessAssumption.lean` | 189 | Fairness assumptions |
| `Action.lean` | 122 | Actions: strong and weak fairness, the recipes `strong` and `weak` |
| `OwnView.lean` | 120 | The recipe `own`: a thread's view of an action |
| `Scheduling.lean` | 93 | Fair scheduling |
| `FairLabel.lean` | 192 | Fair labelling |

### `Lantana/` (1 file, 13 lines)

| File | Lines | Contents |
|---|--:|---|
| `Temporal.lean` | 13 | The temporal layer: traces, trace properties, thread systems and fairness |

## `Algebra` (7 files, 1306 lines)

<!-- prose -->
Measures and the cameras that the obligation model is built from.
<!-- end prose -->

### `Lantana/Algebra/` (6 files, 1292 lines)

| File | Lines | Contents |
|---|--:|---|
| `ListOfSets.lean` | 159 | Lists of finite sets |
| `AuthMra.lean` | 211 | Authoritative monotone knowledge |
| `Measure.lean` | 195 | Measures |
| `OCM.lean` | 223 | Ordered commutative monoids |
| `BCred.lean` | 243 | Bounded credits |
| `Bank.lean` | 261 | The bank camera |

### `Lantana/` (1 file, 14 lines)

| File | Lines | Contents |
|---|--:|---|
| `Algebra.lean` | 14 | Measures, ordered monoids, the cameras of fuel, credits and monotone knowledge |

## `BaseLogic` (48 files, 14154 lines)

<!-- prose -->
The interface over `PROP` (`Logic.lean`), the fancy update and invariants over it, the ghost
libraries (`Ghost/`), the obligation model (`Obligations/`, `docs/model.md`) and the flat world;
`Ranks/` is the tower as a model and the base logic at a world (`docs/interface.md`, §1).
<!-- end prose -->

### `Lantana/BaseLogic/` (11 files, 1624 lines)

| File | Lines | Contents |
|---|--:|---|
| `Logic.lean` | 107 | The logic of Lantana, as an interface |
| `CoPset.lean` | 73 | `CoPset` masks over the names of a registry |
| `BigOp.lean` | 216 | Big separating conjunctions over maps, sets and lists |
| `FUpd.lean` | 347 | The fancy update |
| `Flat.lean` | 64 | The flat model of the logic |
| `LockLevel.lean` | 98 | Lock levels |
| `Invariants.lean` | 129 | Invariants |
| `CInvariants.lean` | 245 | Cancelable invariants |
| `InvHeap.lean` | 301 | Invariant locations |
| `Obligations.lean` | 28 | The obligation model: obligations, witnesses, the forest and the model update |
| `Ranks.lean` | 16 | The base logic in the tower: worlds, ranks, the floor and the classes at a world |

### `Lantana/BaseLogic/Ghost/` (8 files, 2136 lines)

| File | Lines | Contents |
|---|--:|---|
| `Res.lean` | 188 | Ghost resources of discrete cameras |
| `Own.lean` | 274 | Ownership of ghost state |
| `GhostMap.lean` | 466 | Ghost maps |
| `GhostVar.lean` | 194 | Ghost variables |
| `MonoList.lean` | 236 | Ghost state for append-only lists |
| `MonoNat.lean` | 170 | Monotone natural numbers |
| `GenHeap.lean` | 445 | The generalized heap |
| `MonoZ.lean` | 163 | Monotone non-negative integers |

### `Lantana/BaseLogic/Obligations/` (20 files, 8703 lines)

| File | Lines | Contents |
|---|--:|---|
| `Obligation.lean` | 243 | Obligations |
| `Witness.lean` | 181 | Witnesses |
| `ModelHistory.lean` | 298 | The model history |
| `ModelRel.lean` | 349 | Round relations of the obligation model |
| `Forest.lean` | 895 | The obligation forest: pure part |
| `OSatGhost.lean` | 520 | The ghost state of obligations |
| `OSat.lean` | 507 | The invariant of the obligations |
| `FairWitness.lean` | 176 | Fairness witnesses |
| `OForestGhost.lean` | 223 | The ghost state of the obligation forest |
| `OForestNodes.lean` | 396 | The nodes of the obligation forest |
| `OInv.lean` | 126 | Invariants over the state of an obligation |
| `OWit.lean` | 512 | The ghost state of witnesses |
| `ForestMaps.lean` | 376 | The authoritative maps of the obligation forest |
| `OPredsBase.lean` | 441 | The user-facing predicates on obligations and witnesses |
| `OFair.lean` | 742 | The ghost state of fairness witnesses |
| `OForest.lean` | 609 | The obligation forest and the threads |
| `MUpd.lean` | 599 | The model interpretation and the model update |
| `OForestSteps.lean` | 466 | The obligation forest: rules for obligations |
| `OPreds.lean` | 312 | The children predicates |
| `Rounds.lean` | 732 | The forest operations as model updates |

### `Lantana/BaseLogic/Ranks/` (8 files, 1662 lines)

| File | Lines | Contents |
|---|--:|---|
| `Floor.lean` | 80 | The floor of a proposition, in the proof mode |
| `World.lean` | 382 | The worlds of the tower |
| `Logic.lean` | 141 | The tower of worlds, a model of the logic |
| `ClosedWorld.lean` | 97 | Closed worlds |
| `Ghost.lean` | 176 | The ranks of ghost ownership |
| `Invariants.lean` | 152 | The ranks of invariants |
| `AtWorld.lean` | 199 | The classes of the base logic at a world |
| `Obligations.lean` | 435 | The ranks of the obligation model |

### `Lantana/` (1 file, 29 lines)

| File | Lines | Contents |
|---|--:|---|
| `BaseLogic.lean` | 29 | The base logic: ghost state, the fancy update, invariants and the obligation model |

## `ProgramLogic` (32 files, 10508 lines)

<!-- prose -->
Languages and configurations, the obligation-forest interface, `lWP` with its coinduction, call
specifications and their closing (`docs/program-logic.md`); `Ranks.lean` gives the classes at a
world, `Knowledge/` the claims about code and `Combined/` the claims in the tower.
<!-- end prose -->

### `Lantana/ProgramLogic/` (26 files, 9398 lines)

| File | Lines | Contents |
|---|--:|---|
| `Language.lean` | 127 | Lantana's additions to Iris-Lean's language interface |
| `Notation.lean` | 362 | Notations for the liveness weakest precondition |
| `CallSpec.lean` | 313 | Call specifications |
| `Configuration.lean` | 391 | Configurations, thread steps, runs, and Lantana's language as a thread system |
| `Fairness.lean` | 119 | Declared fairness assumptions |
| `HistoryInterp.lean` | 240 | The history of configurations and the state interpretation |
| `TemporalRegistry.lean` | 382 | The temporal registry |
| `TemporalClass.lean` | 132 | The ghost state of the temporal layer |
| `OblForest.lean` | 1176 | The obligation-forest interface |
| `ModelUpdate.lean` | 274 | The rules of the model update |
| `OblPredicates.lean` | 360 | The rules of the obligation predicates |
| `OblWitness.lean` | 426 | Witness induction and fairness witnesses |
| `OblForestRules.lean` | 583 | The model updates of the obligation forest |
| `WeakestPreStep.lean` | 439 | One step of the liveness weakest precondition |
| `WeakestPre.lean` | 637 | The liveness weakest precondition `lWP` |
| `Coind.lean` | 245 | Loops by coinduction: the tactic `lwp_coind` |
| `WeakestPreRules.lean` | 582 | The rules of the liveness weakest precondition |
| `Call.lean` | 72 | Calls of a call specification |
| `Lifting.lean` | 820 | Lifting lemmas |
| `Closing.lean` | 547 | Closing a call specification |
| `OwnedActions.lean` | 361 | Actions owned by threads |
| `PureSteps.lean` | 258 | Pure steps |
| `EctxLifting.lean` | 216 | Lifting lemmas for languages with evaluation contexts |
| `Ranks.lean` | 315 | The program logic in the tower |
| `Knowledge.lean` | 10 | Claims: code stored at a knowledge, what is known, and a family read along a key |
| `Combined.lean` | 11 | Claims in the tower of worlds: at a rank, stored by a world, and as formulas |

### `Lantana/ProgramLogic/Knowledge/` (2 files, 433 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 336 | Claims: code stored at a knowledge |
| `Along.lean` | 97 | A family of claims read along a key |

### `Lantana/` (1 file, 32 lines)

| File | Lines | Contents |
|---|--:|---|
| `ProgramLogic.lean` | 32 | The program logic: configurations, the obligation-forest interface, `lWP` and its rules |

### `Lantana/ProgramLogic/Combined/` (3 files, 645 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 156 | Claims at a rank of the tower |
| `WorldClaims.lean` | 153 | The claims of a world |
| `Formula.lean` | 336 | Formulas for the live judgment |

## `Trace` (35 files, 8903 lines)

<!-- prose -->
Guarantees and records, the registry of temporal formulas, the crash registry and the adequacy
proof (`docs/adequacy.md`, `docs/crash-registry.md`); `Ranks/` has the forms at the rank of a
content and adequacy at a world.
<!-- end prose -->

### `Lantana/Trace/` (13 files, 3473 lines)

| File | Lines | Contents |
|---|--:|---|
| `StateAtom.lean` | 58 | The state atoms |
| `Guarantee.lean` | 480 | Temporal guarantees `P ⊨ₜ[s] G`: records, bundles and the one-step property |
| `GuaranteeRules.lean` | 427 | Rules for temporal guarantees |
| `Knowledge.lean` | 38 | The records as stratified knowledge |
| `TemporalFormula.lean` | 379 | Temporal formulas: the registry, `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar` |
| `TemporalFormulaRules.lean` | 914 | Rules for the temporal formulas `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar` |
| `TemporalFormulaRun.lean` | 688 | The run: certification of the registry, and the loops that read the formulas off a run |
| `GuaranteeInfer.lean` | 269 | Inferring guarantees |
| `Cameras.lean` | 86 | The cameras of the temporal layer |
| `GuaranteeRec.lean` | 88 | Guarantees of fixpoints |
| `Adequacy.lean` | 13 | The adequacy proof: allocation, one step, the run, and the four general theorems |
| `CrashRegistry.lean` | 13 | The crash registry: the shared ghost state of a group of threads that crash together |
| `Ranks.lean` | 20 | The trace layer at the ranks of the tower: the forms at the rank of their content |

### `Lantana/Trace/Adequacy/` (5 files, 1394 lines)

| File | Lines | Contents |
|---|--:|---|
| `Alloc.lean` | 64 | Adequacy: allocating the ghost state |
| `Step.lean` | 349 | Adequacy: facts about one step |
| `RunStep.lean` | 446 | Adequacy: one step of the run |
| `Temporal.lean` | 359 | Adequacy (Theorem 1) |
| `Safety.lean` | 176 | Adequacy: safety |

### `Lantana/Trace/CrashRegistry/` (5 files, 1822 lines)

| File | Lines | Contents |
|---|--:|---|
| `Bookkeeping.lean` | 531 | The bookkeeping of a crash registry |
| `Basic.lean` | 578 | The crash registry: definitions, opening, starting and the guarantee |
| `Crash.lean` | 261 | The crash registry: the crash of a group |
| `Operations.lean` | 401 | The crash registry: the members' operations |
| `Traces.lean` | 51 | The crash registry: response properties from its reading |

### `Lantana/Trace/Ranks/` (11 files, 2194 lines)

| File | Lines | Contents |
|---|--:|---|
| `AtWorld.lean` | 69 | The classes of the trace layer at a world |
| `Guarantee.lean` | 47 | Guarantees at the rank of the content |
| `Adequacy.lean` | 439 | Adequacy at a world, with a resource of a rank |
| `GuaranteeRules.lean` | 114 | Rules for temporal guarantees at the rank of the content |
| `TemporalFormula.lean` | 230 | Temporal formulas at the rank of the content: `alwaysI`, `untilI`, `finallyI`, `untilIDone` |
| `TemporalFormulaRules.lean` | 565 | Rules for the temporal formulas at the rank of the content |
| `TemporalFormulaRun.lean` | 106 | The guarantees of the temporal formulas at the rank of the content |
| `CrashRegistry.lean` | 257 | The crash registry at the ranks of the tower |
| `GuaranteeInfer.lean` | 149 | Inferring guarantees: the temporal formulas |
| `GuaranteeRec.lean` | 52 | Guarantees of fixpoints at the rank of the content |
| `GuaranteeSaved.lean` | 166 | Temporal formulas in ghost state |

### `Lantana/` (1 file, 20 lines)

| File | Lines | Contents |
|---|--:|---|
| `Trace.lean` | 20 | The trace layer: guarantees, temporal formulas, the crash registry and adequacy |

## `Budget.Core` (8 files, 1086 lines)

<!-- prose -->
Budgets, generic in the language: specifications that ask a unit in place of a measure
(`docs/budget.md`).
<!-- end prose -->

### `Lantana/Budget/Core/` (7 files, 1065 lines)

| File | Lines | Contents |
|---|--:|---|
| `Layer.lean` | 132 | Comparisons of layers |
| `Measure.lean` | 76 | The order of measures |
| `Depth.lean` | 98 | Depths |
| `Cost.lean` | 203 | Costs |
| `Fund.lean` | 317 | Units and funds |
| `Gas.lean` | 192 | Gas and clocks |
| `Ranks.lean` | 47 | The budget framework in the tower |

### `Lantana/Budget/` (1 file, 21 lines)

| File | Lines | Contents |
|---|--:|---|
| `Core.lean` | 21 | The budget framework |

## `HeapLang` (92 files, 25951 lines)

<!-- prose -->
The language, its laws and step tactics; the case studies in `Lantana/HeapLang/Examples/`, read
from `Flag` and `FlagFork`; the budget framework for HeapLang and the budgeted copies of the case
studies.
<!-- end prose -->

### `Lantana/HeapLang/` (11 files, 3647 lines)

| File | Lines | Contents |
|---|--:|---|
| `Syntax.lean` | 471 | HeapLang: syntax |
| `Notation.lean` | 521 | HeapLang: program notation |
| `Semantics.lean` | 461 | HeapLang: semantics |
| `Instances.lean` | 280 | HeapLang: the language instance and its class instances |
| `Fairness.lean` | 135 | Fair choices of HeapLang |
| `PrimitiveLaws.lean` | 890 | The program logic of HeapLang: ghost state, assertions, primitive laws |
| `Adequacy.lean` | 81 | HeapLang's ghost state for adequacy |
| `ProofMode.lean` | 622 | Proof-mode support for HeapLang: the step tactics |
| `TemporalLaws.lean` | 76 | The temporal laws of HeapLang |
| `Ranks.lean` | 60 | HeapLang in the tower |
| `Examples.lean` | 50 | The examples of HeapLang: the case studies of the paper, their clients and their libraries |

### `Lantana/Budget/HeapLang/` (3 files, 500 lines)

| File | Lines | Contents |
|---|--:|---|
| `Size.lean` | 56 | The size of HeapLang code |
| `ProofMode.lean` | 406 | Proof-mode support for the gas of HeapLang code |
| `Examples.lean` | 38 | The examples of HeapLang with units in place of measures |

### `Lantana/HeapLang/Examples/` (36 files, 9268 lines)

| File | Lines | Contents |
|---|--:|---|
| `Cameras.lean` | 90 | The cameras of the examples |
| `ExtendedInt.lean` | 120 | Integers extended with `±∞` |
| `Flag.lean` | 472 | The flag |
| `Lib.lean` | 84 | Lemmas shared by the examples |
| `FlagStable.lean` | 443 | The stable flag |
| `Nondet.lean` | 286 | Nested waits to a nondeterministic depth |
| `Task.lean` | 71 | Stored tasks |
| `FlagSpec.lean` | 129 | What a client knows of a flag |
| `TaskClaims.lean` | 100 | Stored tasks as known claims |
| `Handoff.lean` | 408 | A handoff cell |
| `TicketLock2.lean` | 22 | A starvation-free ticket lock |
| `TicketLock.lean` | 21 | A ticket lock that can be deleted |
| `TicketLock2Iface.lean` | 181 | The starvation-free ticket lock as a library of operations |
| `TicketLockMono.lean` | 504 | The ticket lock whose guarantee records that `next` never decreases |
| `Queue.lean` | 22 | A queue protected by a ticket lock, whose elements carry obligations |
| `TaskQueue.lean` | 561 | A task queue, run by a forked worker thread |
| `World.lean` | 74 | A closed world for the examples |
| `CertDischarge.lean` | 341 | A discharge in the pre-step modality, with nested structures |
| `FlagClient.lean` | 396 | A client of the flag: one thread sets it, another waits for it |
| `FlagFork.lean` | 351 | A flag set by a forked thread |
| `HandoffClient.lean` | 487 | A client of the handoff |
| `NonstrictMove.lean` | 206 | A move below an obligation of the same layer is unsound |
| `Paradox.lean` | 443 | The no-fuel rule and two loops |
| `QueueEnvelope.lean` | 201 | The task queue over an envelope of stored claims |
| `TaskQueueClient.lean` | 604 | A client of the task queue: a reentrant task |
| `TicketLock2Client.lean` | 331 | A client of the starvation-free ticket lock |
| `Coin.lean` | 298 | A thread that waits for a fair coin |
| `FlagStableClient.lean` | 74 | A client of the stable flag: one thread sets it, another waits for it |
| `HandoffFlagStableClient.lean` | 72 | A client of the handoff over the stable flag |
| `QueueClaims.lean` | 73 | The task queue with known claims |
| `QueueClient.lean` | 647 | The reentrant client of the task queue, at a knowledge of its tasks |
| `TaskQueueFlagStableClient.lean` | 73 | A client of the task queue over the stable flag |
| `TicketLock2IfaceClient.lean` | 288 | The client of the ticket lock through the lock's specification |
| `QueueClaimsClient.lean` | 206 | The reentrant client of the task queue, with known claims |
| `QueueProviders.lean` | 233 | The task queue with providers that only submit |
| `TicketLock2IfaceContended.lean` | 356 | A contended client of the ticket lock through the lock's specification |

### `Lantana/` (1 file, 24 lines)

| File | Lines | Contents |
|---|--:|---|
| `HeapLang.lean` | 24 | HeapLang |

### `Lantana/Budget/` (1 file, 15 lines)

| File | Lines | Contents |
|---|--:|---|
| `HeapLang.lean` | 15 | The budget framework for HeapLang |

### `Lantana/Budget/HeapLang/Examples/` (26 files, 6926 lines)

| File | Lines | Contents |
|---|--:|---|
| `ExtendedInt.lean` | 47 | Integers extended with `±∞`, with units |
| `Flag.lean` | 258 | The flag, with units |
| `FlagStable.lean` | 261 | The stable flag, with units |
| `Nondet.lean` | 244 | Nested waits to a nondeterministic depth, with units |
| `Task.lean` | 65 | Stored tasks, with units |
| `FlagSpec.lean` | 74 | What a client knows of a flag, with units |
| `TaskClaims.lean` | 95 | Stored tasks as known claims, with units |
| `Handoff.lean` | 344 | A handoff cell, with units |
| `TicketLock2.lean` | 586 | A starvation-free ticket lock, with units |
| `TicketLock2Iface.lean` | 180 | The starvation-free ticket lock as a library of operations, with units |
| `TicketLock.lean` | 22 | A ticket lock that can be deleted, with units |
| `Queue.lean` | 811 | A queue protected by a ticket lock, with units |
| `TicketLockMono.lean` | 240 | The ticket lock whose `next` never decreases, with units |
| `CertDischarge.lean` | 250 | A commitment discharged in a pre-step modality, with units |
| `FlagClient.lean` | 345 | A client of the flag, with units |
| `FlagFork.lean` | 285 | A flag set by a forked thread, with units |
| `HandoffClient.lean` | 411 | A client of the handoff, with units |
| `TaskQueue.lean` | 550 | A task queue, run by a forked worker thread, with units |
| `TicketLock2Client.lean` | 272 | A client of the starvation-free ticket lock, with units |
| `Coin.lean` | 275 | A thread that waits for a fair coin, with units |
| `FlagStableClient.lean` | 60 | A client of the stable flag, with units |
| `HandoffFlagStableClient.lean` | 56 | A client of the handoff over the stable flag, with units |
| `TaskQueueClient.lean` | 520 | A client of the task queue, with units |
| `TicketLock2IfaceClient.lean` | 277 | The client of the ticket lock through the lock's specification, with units |
| `TaskQueueFlagStableClient.lean` | 60 | A client of the task queue over the stable flag, with units |
| `TicketLock2IfaceContended.lean` | 338 | A contended client of the ticket lock through the lock's specification, with units |

### `Lantana/HeapLang/Examples/TicketLock/` (4 files, 2076 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 626 | The ticket lock: program, ghost state and invariant |
| `Guarantee.lean` | 306 | The ticket lock: guarantees and traces |
| `Specs.lean` | 477 | The ticket lock: `init`, `release` and `delete` |
| `Acquire.lean` | 667 | The ticket lock: `acquire` |

### `Lantana/HeapLang/Examples/TicketLock2/` (3 files, 1079 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 308 | The starvation-free ticket lock: program, ghost state and invariant |
| `Guarantee.lean` | 167 | The starvation-free ticket lock: guarantees and traces |
| `Specs.lean` | 604 | The starvation-free ticket lock: specifications |

### `Lantana/Budget/HeapLang/Examples/TicketLock/` (4 files, 1331 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 171 | The ticket lock with units: invariant |
| `Guarantee.lean` | 161 | The ticket lock with units: guarantees |
| `Specs.lean` | 441 | The ticket lock with units: `init`, `release` and `delete` |
| `Acquire.lean` | 558 | The ticket lock with units: `acquire` |

### `Lantana/HeapLang/Examples/Queue/` (3 files, 1085 lines)

| File | Lines | Contents |
|---|--:|---|
| `Defs.lean` | 281 | The queue: program, ghost state and invariants |
| `Guarantee.lean` | 99 | The queue: guarantees and traces |
| `Specs.lean` | 705 | The queue: specifications |

## `ToyMach` (39 files, 9539 lines)

<!-- prose -->
The toy machine: its language and rules over the interface, then its verified system at one world
in `Lantana/ToyMach/System/`, and the same with units (`docs/toymach.md`).
<!-- end prose -->

### `Lantana/ToyMach/` (20 files, 6144 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 226 | ToyMach: the language |
| `Prog.lean` | 106 | ToyMach: the order on programs |
| `Step.lean` | 321 | ToyMach: the steps |
| `Shape.lean` | 232 | ToyMach: the shape of the pool |
| `Spec.lean` | 280 | ToyMach: the trace properties |
| `Runs.lean` | 177 | ToyMach: facts of the runs |
| `BytesLive.lean` | 101 | ToyMach: `bytesLive` on traces |
| `Crash.lean` | 217 | ToyMach: crashed threads |
| `Fairness.lean` | 388 | ToyMach: the declared fairness assumptions |
| `Resources.lean` | 653 | ToyMach: the ghost state |
| `Ledger.lean` | 861 | ToyMach: the ledger and the state interpretation |
| `Readings.lean` | 60 | ToyMach: the readings of the system's formulas |
| `BaseLemmas.lean` | 947 | ToyMach: the weakest preconditions and the base lemmas |
| `Ranks.lean` | 184 | ToyMach in the tower |
| `Safety.lean` | 36 | ToyMach: the safety half of the theorem |
| `Init.lean` | 129 | ToyMach: the initial resources |
| `Liveness.lean` | 117 | ToyMach: the two liveness properties |
| `RulesAt.lean` | 807 | ToyMach: the rules at exact counts and a bill |
| `Rules.lean` | 281 | ToyMach: the rules for single instructions |
| `System.lean` | 21 | The verified system of ToyMach |

### `Lantana/Budget/ToyMach/` (2 files, 201 lines)

| File | Lines | Contents |
|---|--:|---|
| `Rules.lean` | 183 | ToyMach with units: the rules |
| `System.lean` | 18 | The verified system of ToyMach with units |

### `Lantana/ToyMach/System/` (9 files, 2444 lines)

| File | Lines | Contents |
|---|--:|---|
| `World.lean` | 228 | ToyMach: the closed world and adequacy |
| `EraRegistry.lean` | 517 | ToyMach: the crash registry of an era |
| `Invariants.lean` | 381 | ToyMach: the invariants of the safety properties |
| `EraCut.lean` | 141 | ToyMach: the power cut on the crash registry of an era |
| `Wait.lean` | 156 | ToyMach: the secondary's wait for the flag |
| `Device.lean` | 261 | ToyMach: the device with its standing promise |
| `Harts.lean` | 502 | ToyMach: the two harts with their promises |
| `Programs.lean` | 180 | ToyMach: the power thread and the start |
| `Liveness.lean` | 78 | ToyMach: the toy's theorem |

### `Lantana/` (1 file, 33 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 33 | ToyMach |

### `Lantana/Budget/` (1 file, 14 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 14 | The budget framework for ToyMach |

### `Lantana/Budget/ToyMach/System/` (6 files, 703 lines)

| File | Lines | Contents |
|---|--:|---|
| `EraRegistry.lean` | 100 | ToyMach with units: a thread's promise |
| `Wait.lean` | 144 | ToyMach with units: the secondary's wait for the flag |
| `Device.lean` | 126 | ToyMach with units: the device with its standing promise |
| `Harts.lean` | 235 | ToyMach with units: the two harts with their promises |
| `Programs.lean` | 40 | ToyMach with units: the power thread and the start |
| `Liveness.lean` | 58 | ToyMach with units: the toy's theorem |

## `Budget` (1 file, 20 lines)

<!-- prose -->
The entry of the budget tree.
<!-- end prose -->

### `Lantana/` (1 file, 20 lines)

| File | Lines | Contents |
|---|--:|---|
| `Budget.lean` | 20 | Budgets |

## `Examples` (29 files, 4708 lines)

<!-- prose -->
Developments at one world beside the case studies: each foundation alone and their meeting
(`Foundations/`), and languages whose steps emit events or crash threads.
<!-- end prose -->

### `Lantana/Examples/Foundations/` (8 files, 1296 lines)

| File | Lines | Contents |
|---|--:|---|
| `Storage.lean` | 77 | Higher-order storage, by ranks alone |
| `Claims.lean` | 190 | Claims over an abstract model, on the side of knowledge |
| `ClaimsFlat.lean` | 68 | Claims at the flat model |
| `Callback.lean` | 364 | A reentrant callback, by knowledge alone |
| `ClaimsTower.lean` | 79 | Claims at a rank of the tower |
| `CallbackFlat.lean` | 134 | The reentrant callback at the flat model |
| `CallbackTower.lean` | 185 | The reentrant callback at a rank of the tower |
| `FormulaCallback.lean` | 199 | The reentrant callback at a world of formulas |

### `Lantana/Examples/CrashGroup/` (6 files, 1492 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 259 | A group of workers crashed together: the language, its world, its state interpretation |
| `Step.lean` | 238 | A group of workers crashed together: the step rule and the facts about the pool |
| `Group.lean` | 271 | A group of workers crashed together: the group and its membership |
| `Killer.lean` | 176 | A group of workers crashed together: the killer |
| `Worker.lean` | 367 | A group of workers crashed together: a worker |
| `Adequacy.lean` | 181 | A group of workers crashed together: the closed system and its liveness |

### `Lantana/Examples/CrashWorker/` (6 files, 1407 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 183 | A language whose threads crash: the language, its world, its state interpretation |
| `Step.lean` | 179 | A language whose threads crash: the step rule and the facts about the pool |
| `Kill.lean` | 393 | A language whose threads crash: the shared invariant and the killer |
| `Reviver.lean` | 110 | A language whose threads crash: the reviver |
| `Worker.lean` | 240 | A language whose threads crash: the worker |
| `Adequacy.lean` | 302 | A language whose threads crash: the closed systems and their liveness |

### `Lantana/Examples/Events/` (4 files, 422 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 120 | A language whose steps emit events: the language, its world, its state interpretation |
| `Run.lean` | 91 | A language whose steps emit events: runs |
| `Step.lean` | 110 | A language whose steps emit events: the step rule and the counter |
| `Adequacy.lean` | 101 | A language whose steps emit events: the property and the end-to-end theorem |

### `Lantana/Examples/` (4 files, 73 lines)

| File | Lines | Contents |
|---|--:|---|
| `Events.lean` | 16 | A language whose steps emit events |
| `CrashWorker.lean` | 18 | A worker that crashes |
| `CrashGroup.lean` | 18 | A group of workers that crash together |
| `Foundations.lean` | 21 | The two foundations, apart and together |

### `Lantana/` (1 file, 18 lines)

| File | Lines | Contents |
|---|--:|---|
| `Examples.lean` | 18 | Examples of the two foundations and of small languages |

## `LantanaTest` (69 files, 11323 lines)

<!-- prose -->
The tests, whose directories follow those of the library.
<!-- end prose -->

### `LantanaTest/Algebra/` (1 file, 49 lines)

| File | Lines | Contents |
|---|--:|---|
| `Measure.lean` | 49 | Tests of the measures |

### `LantanaTest/` (8 files, 1018 lines)

| File | Lines | Contents |
|---|--:|---|
| `Algebra.lean` | 165 | Tests of the cameras at fuel and layers |
| `Temporal.lean` | 89 | Tests of the trace layer |
| `Trace.lean` | 145 | Tests of the core of the trace layer |
| `BaseLogic.lean` | 230 | Tests of the idioms of Iris-Lean proofs over Lantana's fancy update |
| `ToyMach.lean` | 22 | The tests of ToyMach, one file for each part of `docs/toymach.md` |
| `Examples.lean` | 69 | Tests of the examples of small languages |
| `Budget.lean` | 280 | Tests of the budget framework |
| `HeapLang.lean` | 18 | The tests of HeapLang: its instances, program logic, fairness assumptions and examples |

### `LantanaTest/Temporal/` (3 files, 209 lines)

| File | Lines | Contents |
|---|--:|---|
| `LeadsTo.lean` | 115 | Tests of leads-to |
| `Trace.lean` | 29 | Tests of trace properties |
| `Fairness.lean` | 65 | Tests of the attempt–grant theory of fairness |

### `LantanaTest/BaseLogic/` (3 files, 349 lines)

| File | Lines | Contents |
|---|--:|---|
| `FUpd.lean` | 188 | Tests of the fancy update and invariants |
| `Obligations.lean` | 91 | Tests of the pure obligation model |
| `Ranks.lean` | 70 | Tests of the ranks of a world |

### `LantanaTest/ToyMach/` (14 files, 2292 lines)

| File | Lines | Contents |
|---|--:|---|
| `Runs.lean` | 143 | Tests of the facts of the toy machine's runs and of item 5 on traces |
| `World.lean` | 106 | Tests of the toy's trace properties and closed world |
| `Lang.lean` | 244 | Tests of the toy machine's language |
| `Rules.lean` | 285 | Tests of the toy machine's rules for single instructions |
| `Out.lean` | 106 | Tests of the bytes an era has emitted |
| `Bill.lean` | 280 | Tests of the bill and its fuel |
| `Era.lean` | 222 | Tests of the crash registry of an era |
| `Fair.lean` | 117 | Tests of the rules at exact counts and the wait on a fairness witness |
| `Halted.lean` | 88 | Tests of the mirror of a halted hart |
| `Device.lean` | 123 | Tests of the device's standing promise |
| `Harts.lean` | 76 | Tests of the two harts with their promises |
| `Liveness.lean` | 103 | Tests of the liveness items and the toy's theorem |
| `Safety.lean` | 35 | Tests of the safety half of the toy's theorem |
| `Budget.lean` | 364 | Tests of ToyMach with units of the budget framework |

### `LantanaTest/Trace/CrashRegistry/` (3 files, 590 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 153 | Tests of the crash registry's foundation |
| `Crash.lean` | 180 | Tests of the crash of a crash registry |
| `Operations.lean` | 257 | Tests of the members' operations of the crash registry |

### `LantanaTest/Trace/` (6 files, 823 lines)

| File | Lines | Contents |
|---|--:|---|
| `CrashRegistry.lean` | 11 | The tests of the crash registry: its foundation, the members' operations and the crash |
| `Cameras.lean` | 152 | The closed world of the tests |
| `Guarantee.lean` | 48 | Tests of temporal guarantees |
| `TemporalFormula.lean` | 110 | Tests of the temporal formulas |
| `TemporalFormulaRules.lean` | 93 | Tests of the rules of the temporal formulas |
| `GuaranteeInfer.lean` | 409 | Tests of guarantee inference at an explicit rank |

### `LantanaTest/ProgramLogic/` (10 files, 3163 lines)

| File | Lines | Contents |
|---|--:|---|
| `Notation.lean` | 139 | Tests of the `lWP` notations |
| `CallSpec.lean` | 242 | Tests of `lWP` against a call specification |
| `Coind.lean` | 508 | Tests of `lWP` with coinduction hypotheses |
| `OblForest.lean` | 303 | Tests of the interface of fairness witnesses |
| `OblForestRules.lean` | 203 | Tests of the derived rules of the obligation-forest interface |
| `OwnedActions.lean` | 579 | Tests of fairness assumptions owned by threads |
| `WeakestPre.lean` | 121 | Tests of the liveness weakest precondition |
| `Lifting.lean` | 519 | Tests of the lifting lemmas with the bill presented after the step |
| `WeakestPreRules.lean` | 449 | Tests of the custody of the state interpretation |
| `TemporalRegistry.lean` | 100 | Tests of the temporal registry |

### `LantanaTest/HeapLang/` (6 files, 1214 lines)

| File | Lines | Contents |
|---|--:|---|
| `Fairness.lean` | 186 | Tests of HeapLang's declared fairness assumptions |
| `Instances.lean` | 80 | Tests of HeapLang's notation and instances |
| `Laws.lean` | 339 | Tests of HeapLang's laws and step tactics |
| `Loops.lean` | 313 | Tests of HeapLang's laws and step tactics at coinduction hypotheses |
| `SpecRules.lean` | 169 | Tests of HeapLang's laws and tactics at a call specification |
| `Examples.lean` | 127 | Tests of the examples of HeapLang |

### `LantanaTest/Trace/Ranks/` (4 files, 372 lines)

| File | Lines | Contents |
|---|--:|---|
| `GuaranteeSaved.lean` | 69 | Tests of saved guarantees |
| `TemporalFormulaRun.lean` | 64 | Tests of the run of the trace layer |
| `Adequacy.lean` | 80 | Tests of adequacy |
| `GuaranteeRules.lean` | 159 | Tests of two statement forms |

### `LantanaTest/BaseLogic/Obligations/` (6 files, 566 lines)

| File | Lines | Contents |
|---|--:|---|
| `MUpd.lean` | 28 | Tests of the allocation of the model |
| `OFair.lean` | 168 | Tests of the ghost state of fairness witnesses |
| `OForest.lean` | 113 | Tests of the obligation forest |
| `OPreds.lean` | 139 | Tests of the model behind the obligation-forest interface |
| `OSat.lean` | 72 | Tests of the ghost state of obligations |
| `OWit.lean` | 46 | Tests of the ghost state of witnesses |

### `LantanaTest/BaseLogic/Ranks/` (1 file, 197 lines)

| File | Lines | Contents |
|---|--:|---|
| `ClosedWorld.lean` | 197 | Tests of closed worlds |

### `LantanaTest/HeapLang/Examples/` (4 files, 481 lines)

| File | Lines | Contents |
|---|--:|---|
| `Flag.lean` | 109 | Tests of a client against the specification of `Flag.set` |
| `TaskQueue.lean` | 99 | Tests of the task queue with a client that is not reentrant |
| `TicketLock.lean` | 183 | Tests of the ticket locks |
| `Queue.lean` | 90 | Tests of the queue, the task queue and its clients |

## The roots (2 files, 75 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lantana.lean` | 25 | Lantana: a separation logic for liveness, with its languages, examples and budgets |
| `LantanaTest.lean` | 50 | The tests of Lantana: one test file for each library file or directory of `Lantana/` |
