# Review guide: the files of Lantana

Every Lean file of `Lantana/` and `LantanaTest/` once, with its length in lines and what
it contains: the heading of its module docstring, or the docstring's first sentence. The files
are grouped by part (the layers of the library, its languages and the trees above them in the
order of `scripts/check-imports.sh`, then the tests and the two root modules) and by directory,
in the order of their imports; a row names a file of the directory of its heading.
`scripts/gen-guide.py` writes the tables and `scripts/check-guide.py` checks them. Text between
`<!-- prose -->` and `<!-- end prose -->` is written by hand, and the generator keeps it.

<!-- prose -->
Reading order: the propositions and the ghost libraries (`IProp`, `Lib`), the obligation model
(`Model`, `docs/model.md`), the program logic (`ProgramLogic`, `docs/program-logic.md`,
`docs/adequacy.md`), then HeapLang: its signature, its libraries and its examples (`HeapLang`,
`docs/interface.md`, `docs/usage.md`). `Prelude`, `Temporal`, `Algebra` and `Upstream` are read
as needed; the proof mode, the extensions, the toy machine, the examples of small languages and
the budgets come after.
<!-- end prose -->

## `Init` (1 file, 13 lines)

<!-- prose -->
The environment of every module: Iris-Lean's attributes, notations and linters.
<!-- end prose -->

### `Lantana/` (1 file, 13 lines)

| File | Lines | Contents |
|---|--:|---|
| `Init.lean` | 13 | The initial module of Lantana |

## `Prelude` (11 files, 1252 lines)

<!-- prose -->
Identifiers, finite maps, lists of finite sets, ordinals and facts on standard types, and big
separating conjunctions over any BI.
<!-- end prose -->

### `Lantana/Prelude/` (10 files, 1231 lines)

| File | Lines | Contents |
|---|--:|---|
| `FunMap.lean` | 39 | Functions as partial maps |
| `GenMap.lean` | 73 | Finite maps of a camera |
| `List.lean` | 93 | Facts on `List` and `Option` |
| `ListOfSets.lean` | 158 | Lists of finite sets |
| `Nat.lean` | 35 | Least witnesses on `Nat` |
| `Ordinal.lean` | 141 | Ordinals: layers, fuel and the fair-scheduler bound |
| `Qp.lean` | 39 | Positive rationals |
| `NatMap.lean` | 241 | Finite maps and sets keyed by naturals |
| `Ids.lean` | 184 | Identifiers: threads, obligations, fairness witnesses, parents |
| `BigOp.lean` | 228 | Big separating conjunctions over maps, sets and lists |

### `Lantana/` (1 file, 21 lines)

| File | Lines | Contents |
|---|--:|---|
| `Prelude.lean` | 21 | The prelude |

## `Temporal` (13 files, 2026 lines)

<!-- prose -->
Traces, trace properties and their rules, leads-to, thread systems and the attempt–grant theory of
fairness, at any type of configurations (`docs/temporal.md`).
<!-- end prose -->

### `Lantana/Temporal/` (5 files, 793 lines)

| File | Lines | Contents |
|---|--:|---|
| `Trace.lean` | 164 | Traces and trace properties |
| `TracePropRules.lean` | 386 | Rules of trace entailment |
| `LeadsTo.lean` | 139 | Leads-to |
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

### `Lantana/` (1 file, 15 lines)

| File | Lines | Contents |
|---|--:|---|
| `Temporal.lean` | 15 | The temporal layer |

## `Algebra` (6 files, 1149 lines)

<!-- prose -->
Measures and the cameras that the obligation model is built from.
<!-- end prose -->

### `Lantana/Algebra/` (5 files, 1136 lines)

| File | Lines | Contents |
|---|--:|---|
| `AuthMra.lean` | 211 | Authoritative monotone knowledge |
| `Measure.lean` | 198 | Measures |
| `OCM.lean` | 223 | Ordered commutative monoids |
| `BCred.lean` | 243 | Bounded credits |
| `Bank.lean` | 261 | The bank camera |

### `Lantana/` (1 file, 13 lines)

| File | Lines | Contents |
|---|--:|---|
| `Algebra.lean` | 13 | Measures, ordered monoids, the cameras of fuel, credits and monotone knowledge |

## `Upstream` (9 files, 543 lines)

<!-- prose -->
Laws of the package that it does not state, in its namespace and under its binders.
<!-- end prose -->

### `Lantana/Upstream/` (8 files, 521 lines)

| File | Lines | Contents |
|---|--:|---|
| `AsEmpValid.lean` | 33 | An entailment from `emp` asserted as its conclusion |
| `Base.lean` | 52 | Ownership in a product |
| `CodeBigSep.lean` | 52 | The codes of the big separating conjunctions over a finite set and over a finite map |
| `CodeBinders.lean` | 94 | Codes of the quantifiers over data at the universe of the base |
| `CodeLabel.lean` | 50 | A code at its label |
| `FUpd.lean` | 150 | More laws of the masked update |
| `InvAt.lean` | 55 | Invariants at a label, at any decoder |
| `RankZero.lean` | 35 | The numeral zero below every ordinal rank |

### `Lantana/` (1 file, 22 lines)

| File | Lines | Contents |
|---|--:|---|
| `Upstream.lean` | 22 | Laws of the package `NoStepIndex` that it does not state |

## `IProp` (1 file, 47 lines)

<!-- prose -->
The package's propositions at Lantana's universes (`docs/interface.md`, §1).
<!-- end prose -->

### `Lantana/` (1 file, 47 lines)

| File | Lines | Contents |
|---|--:|---|
| `IProp.lean` | 47 | The propositions of Lantana |

## `Lib` (13 files, 2551 lines)

<!-- prose -->
The ghost libraries in the base, the package's at Lantana's universes and Lantana's own; a file
`…At` states the laws of a cell that is a component of the base.
<!-- end prose -->

### `Lantana/Lib/` (11 files, 2160 lines)

| File | Lines | Contents |
|---|--:|---|
| `GhostMap.lean` | 380 | Ghost maps |
| `GhostVar.lean` | 198 | Ghost variables |
| `LockLevel.lean` | 94 | Lock levels |
| `MonoList.lean` | 216 | Append-only lists |
| `MonoNat.lean` | 155 | Monotone natural numbers |
| `Token.lean` | 66 | Tokens |
| `GhostMapAt.lean` | 368 | Ghost maps at a component |
| `GhostVarAt.lean` | 121 | Ghost variables at a component |
| `MonoListAt.lean` | 205 | Append-only lists at a component |
| `MonoNatAt.lean` | 180 | Monotone natural numbers at a component |
| `MonoZ.lean` | 177 | Monotone non-negative integers |

### `Lantana/Lib/Heap/` (1 file, 367 lines)

| File | Lines | Contents |
|---|--:|---|
| `Heap.lean` | 367 | The heap |

### `Lantana/` (1 file, 24 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lib.lean` | 24 | The ghost libraries in the base: the package's at Lantana's universes, and Lantana's own |

## `Model` (23 files, 9507 lines)

<!-- prose -->
The obligation model (`docs/model.md`): obligations, witnesses and the forest as data
(`Obligations/`), their ghost state (`Ghost/`), the predicates, the invariants over obligations,
the model update and fitting.
<!-- end prose -->

### `Lantana/Model/Obligations/` (6 files, 2280 lines)

| File | Lines | Contents |
|---|--:|---|
| `Obligation.lean` | 246 | Obligations |
| `Witness.lean` | 183 | Witnesses |
| `ModelRel.lean` | 352 | Round relations of the obligation model |
| `Forest.lean` | 895 | The obligation forest: pure part |
| `ForestMaps.lean` | 425 | The authoritative maps of the obligation forest |
| `FairWitness.lean` | 179 | Fairness witnesses |

### `Lantana/Model/Ghost/` (10 files, 4697 lines)

| File | Lines | Contents |
|---|--:|---|
| `Cells.lean` | 399 | The cells of the obligation model |
| `ModelHistory.lean` | 282 | The model history |
| `OForestGhost.lean` | 228 | The ghost state of the obligation forest |
| `OSatGhost.lean` | 539 | The ghost state of obligations |
| `OSat.lean` | 495 | The invariant of the obligations |
| `OForestNodes.lean` | 440 | The nodes of the obligation forest |
| `OWit.lean` | 537 | The ghost state of witnesses |
| `OFair.lean` | 675 | The ghost state of fairness witnesses |
| `OForest.lean` | 631 | The obligation forest and the threads |
| `OForestSteps.lean` | 471 | The obligation forest: rules for obligations |

### `Lantana/Model/` (6 files, 2496 lines)

| File | Lines | Contents |
|---|--:|---|
| `Preds.lean` | 555 | The predicates of obligations and witnesses |
| `Update.lean` | 585 | The model interpretation and the model update |
| `Fits.lean` | 144 | The model update fits under a bound |
| `ForestPreds.lean` | 214 | The predicates of the forest |
| `Inv.lean` | 257 | Invariants over the state of an obligation |
| `Rounds.lean` | 741 | The forest operations as model updates |

### `Lantana/` (1 file, 34 lines)

| File | Lines | Contents |
|---|--:|---|
| `Model.lean` | 34 | The obligation model |

## `ProgramLogic` (51 files, 16691 lines)

<!-- prose -->
Languages and runs, the interface of obligations and the masked model update, the trace layer
(history, registry, records, temporal formulas and their rules), the judgment and its rules
(`WeakestPre/`), claims (`Knowledge/`), adequacy (`Adequacy/`) and the formula layer at a level
(`Formula/`); `docs/program-logic.md` and `docs/adequacy.md`.
<!-- end prose -->

### `Lantana/ProgramLogic/` (15 files, 4811 lines)

| File | Lines | Contents |
|---|--:|---|
| `Language.lean` | 86 | Lantana's additions to Iris-Lean's language interface |
| `Configuration.lean` | 440 | Configurations, thread steps, runs, and Lantana's language as a thread system |
| `Fairness.lean` | 122 | Declared fairness assumptions |
| `StateAtom.lean` | 58 | The state atoms |
| `TraceCells.lean` | 220 | The cells of the trace layer |
| `History.lean` | 220 | The history of configurations and the history interpretation |
| `OwnedActions.lean` | 90 | Actions owned by threads |
| `Registry.lean` | 375 | The temporal registry |
| `Record.lean` | 505 | Records and guarantees under a bound |
| `GuaranteeRules.lean` | 498 | Rules for temporal guarantees |
| `Temporal.lean` | 303 | The temporal interpretation and the temporal tokens |
| `RecordFits.lean` | 266 | Records, guarantees and the temporal interpretation fit under a bound |
| `TemporalRules.lean` | 536 | The rules of the temporal tokens |
| `TemporalRun.lean` | 702 | The run: certification of the registry, and the loops that read the formulas off a run |
| `TemporalRulesSet.lean` | 390 | The rules of sets and forests of untils |

### `Lantana/ProgramLogic/ModelUpdate/` (3 files, 551 lines)

| File | Lines | Contents |
|---|--:|---|
| `Defs.lean` | 60 | The masked model update |
| `Fits.lean` | 66 | The masked model update fits under a rank |
| `Laws.lean` | 425 | The laws of the masked model update |

### `Lantana/ProgramLogic/Obligations/` (5 files, 2562 lines)

| File | Lines | Contents |
|---|--:|---|
| `Defs.lean` | 447 | The predicates of the interface of obligations |
| `Forest.lean` | 675 | The rules of the obligation forest |
| `Predicates.lean` | 385 | The rules of the obligation predicates |
| `Witness.lean` | 440 | Witness induction and fairness witnesses |
| `ForestRules.lean` | 615 | The model updates of the obligation forest |

### `Lantana/ProgramLogic/WeakestPre/` (12 files, 4182 lines)

| File | Lines | Contents |
|---|--:|---|
| `Program.lean` | 66 | The parameters of a program |
| `CallSpec.lean` | 298 | Call specifications |
| `Core.lean` | 535 | The step functional |
| `Step.lean` | 413 | One step and the up-to closure |
| `WeakestPre.lean` | 653 | The weakest precondition |
| `Call.lean` | 154 | Calls |
| `Fits.lean` | 257 | What of a weakest precondition fits under a rank |
| `Simulation.lean` | 178 | Simulation and a persistent frame |
| `Lifting.lean` | 852 | Lifting lemmas |
| `OwnedActions.lean` | 291 | Actions owned by threads: the lifting lemmas |
| `PureSteps.lean` | 300 | Pure steps |
| `EctxLifting.lean` | 185 | Lifting lemmas for languages with evaluation contexts |

### `Lantana/ProgramLogic/Adequacy/` (4 files, 1409 lines)

| File | Lines | Contents |
|---|--:|---|
| `Step.lean` | 265 | Adequacy: facts about one step |
| `RunStep.lean` | 559 | Adequacy: one step of the run |
| `Temporal.lean` | 353 | Adequacy: temporal adequacy |
| `Safety.lean` | 232 | Adequacy: safety |

### `Lantana/ProgramLogic/Knowledge/` (3 files, 575 lines)

| File | Lines | Contents |
|---|--:|---|
| `Claims.lean` | 398 | Claims: stored programs as a knowledge that is fixed afterwards |
| `AtRank.lean` | 97 | Claims at a rank of the tower |
| `Positions.lean` | 80 | Positions of a claim |

### `Lantana/ProgramLogic/Formula/` (8 files, 2539 lines)

| File | Lines | Contents |
|---|--:|---|
| `ModelUpdate.lean` | 43 | The model update of a level |
| `Temporal.lean` | 494 | Temporal formulas over codes, at a level |
| `TemporalRules.lean` | 724 | The rules of the temporal formulas over codes, at a level |
| `Adequacy.lean` | 156 | Adequacy at a theory |
| `WeakestPre.lean` | 95 | The weakest preconditions of a level |
| `Calls.lean` | 587 | The weakest precondition as a library of claims |
| `CallsAlone.lean` | 95 | The live calls alone |
| `Standard.lean` | 345 | The standard core of a signature |

### `Lantana/` (1 file, 62 lines)

| File | Lines | Contents |
|---|--:|---|
| `ProgramLogic.lean` | 62 | The program logic |

## `ProofMode` (6 files, 1117 lines)

<!-- prose -->
The proof mode beside the package's: the binders of `code(…)`, coinduction, the inference of
guarantees and the temporal formulas (`docs/interface.md`, §8).
<!-- end prose -->

### `Lantana/ProofMode/` (5 files, 1100 lines)

| File | Lines | Contents |
|---|--:|---|
| `Printing.lean` | 71 | What the delaborators share |
| `CodeBinders.lean` | 130 | The binders of `code(…)` over data at the universe of the base |
| `Cofix.lean` | 267 | Coinduction in the proof mode |
| `Guarantee.lean` | 527 | Inferring guarantees |
| `Temporal.lean` | 105 | The proof mode of the temporal formulas over codes |

### `Lantana/` (1 file, 17 lines)

| File | Lines | Contents |
|---|--:|---|
| `ProofMode.lean` | 17 | The proof mode of Lantana, beside the package's |

## `Extensions` (11 files, 2725 lines)

<!-- prose -->
Off the critical path: the crash registry (`docs/crash-registry.md`), linking with a hidden
library, and the guarantees of fixed points and in ghost state.
<!-- end prose -->

### `Lantana/Extensions/CrashRegistry/` (6 files, 2034 lines)

| File | Lines | Contents |
|---|--:|---|
| `Bookkeeping.lean` | 531 | The bookkeeping of a crash registry |
| `Readings.lean` | 50 | The readings of a crash registry |
| `Traces.lean` | 55 | The crash registry: response properties from its reading |
| `Basic.lean` | 689 | The crash registry: definitions, opening, starting and the guarantee |
| `Crash.lean` | 273 | The crash registry: the crash of a group |
| `Operations.lean` | 436 | The crash registry: the members' operations |

### `Lantana/Extensions/` (3 files, 288 lines)

| File | Lines | Contents |
|---|--:|---|
| `GuaranteeRec.lean` | 101 | Guarantees of fixed points |
| `GuaranteeSaved.lean` | 173 | Guarantees in ghost state |
| `CrashRegistry.lean` | 14 | The crash registry: the shared ghost state of a group of threads that crash together |

### `Lantana/Extensions/ProgramLogic/WeakestPre/` (1 file, 387 lines)

| File | Lines | Contents |
|---|--:|---|
| `Link.lean` | 387 | Linking with a hidden library |

### `Lantana/` (1 file, 16 lines)

| File | Lines | Contents |
|---|--:|---|
| `Extensions.lean` | 16 | Extensions, off the critical path |

## `Budget.Core` (6 files, 1300 lines)

<!-- prose -->
Budgets, generic in the language: specifications that ask a unit in place of a measure
(`docs/budget.md`).
<!-- end prose -->

### `Lantana/Budget/Core/` (6 files, 1300 lines)

| File | Lines | Contents |
|---|--:|---|
| `Layer.lean` | 132 | Comparisons of layers |
| `Measure.lean` | 80 | The order of measures |
| `Depth.lean` | 102 | Depths |
| `Cost.lean` | 206 | Costs |
| `Fund.lean` | 515 | Units and funds |
| `Gas.lean` | 265 | Gas and clocks |

## `HeapLang` (93 files, 24370 lines)

<!-- prose -->
The language, its laws and tactics, its signature (`Sig/`, `docs/interface.md`), its libraries
(`Lib/`) and its closed examples (`Examples/`), read from `Flag` and `FlagFork`
(`docs/usage.md`); then the size of code, the gas tactics and the budgeted twins under
`Lantana/Budget/HeapLang/` (`docs/budget.md`, §7 and §8).
<!-- end prose -->

### `Lantana/HeapLang/` (14 files, 5472 lines)

| File | Lines | Contents |
|---|--:|---|
| `Syntax.lean` | 474 | HeapLang: syntax |
| `Notation.lean` | 527 | HeapLang: program notation |
| `Semantics.lean` | 466 | HeapLang: semantics |
| `Instances.lean` | 346 | HeapLang: the language instance and its class instances |
| `Fairness.lean` | 138 | Fair choices of HeapLang |
| `State.lean` | 396 | HeapLang: the state interpretation and the notation |
| `TemporalLaws.lean` | 89 | The temporal laws of HeapLang |
| `PrimitiveLaws.lean` | 667 | HeapLang: the primitive laws |
| `TacticLemmas.lean` | 390 | HeapLang: the lemmas of the tactics |
| `TacticLemmasHeap.lean` | 165 | HeapLang: the lemmas of the tactics of the heap and of fork |
| `Tactics.lean` | 630 | HeapLang: the tactics of the proof mode, the core |
| `TacticsHeap.lean` | 1144 | HeapLang: the tactics of the heap, fork, calls and values |
| `Lib.lean` | 19 | HeapLang: the libraries, each stated at a signature |
| `Examples.lean` | 21 | HeapLang: closed programs, their specifications and the properties of their runs |

### `Lantana/HeapLang/Sig/` (10 files, 2990 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 233 | The signature of a HeapLang user, and its words |
| `Claims.lean` | 355 | The triple claims of a signature |
| `Invariants.lean` | 126 | The invariants, saved propositions and stored updates of a signature |
| `Rules.lean` | 66 | The rules of the weakest precondition at a signature |
| `Standard.lean` | 61 | The standard signatures |
| `Temporal.lean` | 87 | The temporal formulas of a signature |
| `Adequacy.lean` | 311 | Adequacy at a signature |
| `Notation.lean` | 563 | The notation of HeapLang's signature |
| `Triple.lean` | 392 | The triple of a signature |
| `Printing.lean` | 796 | The printing of HeapLang's signature |

### `Lantana/Budget/HeapLang/` (5 files, 687 lines)

| File | Lines | Contents |
|---|--:|---|
| `Size.lean` | 56 | The size of HeapLang code |
| `Tactics.lean` | 520 | HeapLang: the gas tactics |
| `Claims.lean` | 70 | Claims paid by units |
| `Lib.lean` | 19 | HeapLang: the libraries paid by units, each the twin of a library of `Lantana/HeapLang/Lib` |
| `Examples.lean` | 22 | HeapLang: closed programs paid by units |

### `Lantana/HeapLang/Lib/TicketLock/` (5 files, 1780 lines)

| File | Lines | Contents |
|---|--:|---|
| `Common.lean` | 62 | The ticket locks: what both locks use |
| `Invariant.lean` | 470 | The ticket lock: program, ghost state and invariant |
| `Guarantee.lean` | 273 | The ticket lock: guarantees and runs |
| `Specs.lean` | 386 | The ticket lock: `init`, `release` and `delete` |
| `Acquire.lean` | 589 | The ticket lock: `acquire` |

### `Lantana/HeapLang/Lib/` (11 files, 2525 lines)

| File | Lines | Contents |
|---|--:|---|
| `ExtendedInt.lean` | 124 | Integers extended with `±∞` |
| `Flag.lean` | 404 | The flag |
| `Task.lean` | 207 | Stored tasks |
| `FlagStable.lean` | 388 | The stable flag |
| `Handoff.lean` | 329 | The hand-off cell |
| `FlagSpec.lean` | 139 | What a client knows of a flag |
| `TicketLock2.lean` | 19 | A starvation-free ticket lock |
| `TicketLock.lean` | 16 | The ticket lock |
| `TicketLockMono.lean` | 515 | The ticket lock whose guarantee records that `next` never decreases |
| `Queue.lean` | 16 | The queue |
| `TaskQueue.lean` | 368 | The task queue |

### `Lantana/HeapLang/Examples/` (13 files, 3154 lines)

| File | Lines | Contents |
|---|--:|---|
| `Callback.lean` | 253 | A callback that stores itself |
| `CertDischarge.lean` | 263 | A discharge before a store, with temporal formulas nested in the content |
| `FlagFork.lean` | 256 | A flag set by a forked thread |
| `Nondet.lean` | 290 | Nested waits to a nondeterministic depth |
| `FlagClient.lean` | 287 | A client of the flag: one thread sets it, another waits for it |
| `HandoffClient.lean` | 375 | A client of the hand-off |
| `TicketLock2Client.lean` | 288 | A client of the starvation-free ticket lock |
| `Coin.lean` | 266 | A thread that waits for a fair coin |
| `FlagStableClient.lean` | 78 | A client of the stable flag: one thread sets it, another waits for it |
| `HandoffFlagStableClient.lean` | 76 | A client of the hand-off over the stable flag |
| `TicketLock2Contended.lean` | 221 | A contended client of the starvation-free ticket lock |
| `TaskQueueClient.lean` | 422 | A client of the task queue: a reentrant task |
| `TaskQueueFlagStableClient.lean` | 79 | A client of the task queue over the stable flag |

### `Lantana/HeapLang/Lib/TicketLock2/` (4 files, 1019 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 310 | The starvation-free ticket lock: program, ghost state and invariant |
| `Acquire.lean` | 288 | The starvation-free ticket lock: `acquire` |
| `Guarantee.lean` | 185 | The starvation-free ticket lock: guarantees and runs |
| `Specs.lean` | 236 | The starvation-free ticket lock: `init` and `release` |

### `Lantana/Budget/HeapLang/Lib/` (11 files, 1903 lines)

| File | Lines | Contents |
|---|--:|---|
| `ExtendedInt.lean` | 53 | Integers extended with `±∞`, paid by units |
| `Flag.lean` | 249 | The flag, paid by units |
| `Task.lean` | 141 | Stored tasks, paid by units |
| `FlagStable.lean` | 242 | The stable flag, paid by units |
| `Handoff.lean` | 217 | The hand-off cell, paid by units |
| `FlagSpec.lean` | 98 | What a client knows of a flag, paid by units |
| `TicketLock.lean` | 18 | The ticket lock, paid by units |
| `TicketLock2.lean` | 17 | The starvation-free ticket lock, paid by units |
| `TicketLockMono.lean` | 106 | The ticket lock with a monotone `next`, paid by units |
| `Queue.lean` | 411 | The queue, paid by units |
| `TaskQueue.lean` | 351 | The task queue, paid by units |

### `Lantana/Budget/HeapLang/Examples/` (12 files, 2371 lines)

| File | Lines | Contents |
|---|--:|---|
| `CertDischarge.lean` | 186 | A discharge before a store, with temporal formulas nested in the content, paid by units |
| `FlagFork.lean` | 214 | A flag set by a forked thread, paid by units |
| `Nondet.lean` | 268 | Nested waits to a nondeterministic depth, paid by units |
| `FlagClient.lean` | 255 | A client of the flag, paid by units |
| `HandoffClient.lean` | 319 | A client of the hand-off, paid by units |
| `Coin.lean` | 233 | A thread that waits for a fair coin, paid by units |
| `FlagStableClient.lean` | 67 | A client of the stable flag, paid by units |
| `HandoffFlagStableClient.lean` | 62 | A client of the hand-off over the stable flag, paid by units |
| `TicketLock2Client.lean` | 175 | A client of the starvation-free ticket lock, paid by units |
| `TicketLock2Contended.lean` | 209 | A contended client of the starvation-free ticket lock, paid by units |
| `TaskQueueClient.lean` | 319 | A client of the task queue: a reentrant task, paid by units |
| `TaskQueueFlagStableClient.lean` | 64 | A client of the task queue over the stable flag, paid by units |

### `Lantana/HeapLang/Lib/Queue/` (3 files, 948 lines)

| File | Lines | Contents |
|---|--:|---|
| `Invariant.lean` | 490 | The queue: program, ghost state and invariant |
| `Guarantee.lean` | 89 | The queue: guarantees and runs |
| `Specs.lean` | 369 | The queue: specifications |

### `Lantana/Budget/HeapLang/Lib/TicketLock/` (2 files, 930 lines)

| File | Lines | Contents |
|---|--:|---|
| `Specs.lean` | 375 | The ticket lock paid by units: `init`, `release` and `delete` |
| `Acquire.lean` | 555 | The ticket lock paid by units: `acquire` |

### `Lantana/Budget/HeapLang/Lib/TicketLock2/` (2 files, 556 lines)

| File | Lines | Contents |
|---|--:|---|
| `Specs.lean` | 250 | The starvation-free ticket lock paid by units: `init` and `release` |
| `Acquire.lean` | 306 | The starvation-free ticket lock paid by units: `acquire` |

### `Lantana/` (1 file, 35 lines)

| File | Lines | Contents |
|---|--:|---|
| `HeapLang.lean` | 35 | HeapLang: Iris-Lean's HeapLang with labels and `chooseNat` |

## `ToyMach` (39 files, 10074 lines)

<!-- prose -->
The toy machine: its language, its rules and its signature, then its verified system in
`Lantana/ToyMach/System/`, and the same with units in `Lantana/Budget/ToyMach/`
(`docs/toymach.md`).
<!-- end prose -->

### `Lantana/ToyMach/` (20 files, 6594 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 226 | ToyMach: the language |
| `Prog.lean` | 106 | ToyMach: the order on programs |
| `Step.lean` | 321 | ToyMach: the steps |
| `Shape.lean` | 232 | ToyMach: the shape of the pool |
| `Crash.lean` | 217 | ToyMach: crashed threads |
| `Spec.lean` | 280 | ToyMach: the trace properties |
| `Fairness.lean` | 388 | ToyMach: the declared fairness assumptions |
| `Runs.lean` | 177 | ToyMach: facts of the runs |
| `BytesLive.lean` | 101 | ToyMach: `bytesLive` on traces |
| `Resources.lean` | 861 | ToyMach: the ghost state |
| `Readings.lean` | 61 | ToyMach: the readings of the system's formulas |
| `Safety.lean` | 36 | ToyMach: the safety half of the theorem |
| `Liveness.lean` | 117 | ToyMach: the two liveness properties |
| `Ledger.lean` | 941 | ToyMach: the ledger and the state interpretation |
| `Init.lean` | 178 | ToyMach: the initial resources |
| `BaseLemmas.lean` | 958 | ToyMach: the weakest preconditions and the base lemmas |
| `RulesAt.lean` | 834 | ToyMach: the rules at exact counts and a bill |
| `Rules.lean` | 294 | ToyMach: the rules for single instructions |
| `Sig.lean` | 243 | The signature of a ToyMach user, and its words |
| `System.lean` | 23 | The verified system of ToyMach |

### `Lantana/Budget/ToyMach/` (2 files, 215 lines)

| File | Lines | Contents |
|---|--:|---|
| `Rules.lean` | 196 | ToyMach with units: the rules |
| `System.lean` | 19 | The verified system of ToyMach with units |

### `Lantana/ToyMach/System/` (9 files, 2478 lines)

| File | Lines | Contents |
|---|--:|---|
| `EraRegistry.lean` | 572 | ToyMach: the crash registry of an era |
| `World.lean` | 142 | ToyMach: the start, adequacy and the closed signature |
| `Invariants.lean` | 385 | ToyMach: the invariants of the safety properties |
| `EraCut.lean` | 142 | ToyMach: the power cut on the crash registry of an era |
| `Wait.lean` | 160 | ToyMach: the secondary's wait for the flag |
| `Device.lean` | 268 | ToyMach: the device with its standing promise |
| `Harts.lean` | 543 | ToyMach: the two harts with their promises |
| `Programs.lean` | 189 | ToyMach: the power thread and the start |
| `Liveness.lean` | 77 | ToyMach: the toy's theorem |

### `Lantana/Budget/ToyMach/System/` (6 files, 738 lines)

| File | Lines | Contents |
|---|--:|---|
| `EraRegistry.lean` | 99 | ToyMach with units: a thread's promise |
| `Wait.lean` | 145 | ToyMach with units: the secondary's wait for the flag |
| `Device.lean` | 139 | ToyMach with units: the device with its standing promise |
| `Harts.lean` | 247 | ToyMach with units: the two harts with their promises |
| `Programs.lean` | 47 | ToyMach with units: the power thread and the start |
| `Liveness.lean` | 61 | ToyMach with units: the toy's theorem |

### `Lantana/` (1 file, 34 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 34 | ToyMach: a machine whose threads crash together at a power cut |

### `Lantana/Budget/` (1 file, 15 lines)

| File | Lines | Contents |
|---|--:|---|
| `ToyMach.lean` | 15 | The budget framework for ToyMach |

## `Budget` (1 file, 24 lines)

<!-- prose -->
The entry of the budget tree.
<!-- end prose -->

### `Lantana/` (1 file, 24 lines)

| File | Lines | Contents |
|---|--:|---|
| `Budget.lean` | 24 | The budget framework |

## `Examples` (20 files, 3773 lines)

<!-- prose -->
Small languages over the general layer, each closed at the standard core: a language whose steps
emit events, a worker that crashes and is revived, and a group of workers that crash together.
<!-- end prose -->

### `Lantana/Examples/CrashGroup/` (6 files, 1658 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 271 | A group of workers crashed together: the language, its ghost state, its state interpretation |
| `Step.lean` | 245 | A group of workers crashed together: the step rule and the facts about the pool |
| `Group.lean` | 311 | A group of workers crashed together: the group and its membership |
| `Killer.lean` | 200 | A group of workers crashed together: the killer |
| `Worker.lean` | 377 | A group of workers crashed together: a worker |
| `Adequacy.lean` | 254 | A group of workers crashed together: the closed system and its liveness |

### `Lantana/Examples/Events/` (4 files, 478 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 114 | A language whose steps emit events: the language and its state interpretation |
| `Run.lean` | 94 | A language whose steps emit events: runs |
| `Step.lean` | 110 | A language whose steps emit events: the step rule and the counter |
| `Adequacy.lean` | 160 | A language whose steps emit events: the property and the end-to-end theorem |

### `Lantana/Examples/CrashWorker/` (6 files, 1567 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 201 | A language whose threads crash: the language, its ghost state, its state interpretation |
| `Step.lean` | 188 | A language whose threads crash: the step rule and the facts about the pool |
| `Kill.lean` | 422 | A language whose threads crash: the shared invariant and the killer |
| `Reviver.lean` | 117 | A language whose threads crash: the reviver |
| `Worker.lean` | 256 | A language whose threads crash: the worker |
| `Adequacy.lean` | 383 | A language whose threads crash: the closed systems and their liveness |

### `Lantana/Examples/` (3 files, 54 lines)

| File | Lines | Contents |
|---|--:|---|
| `CrashGroup.lean` | 19 | A group of workers that crash together |
| `CrashWorker.lean` | 19 | A worker that crashes |
| `Events.lean` | 16 | A language whose steps emit events |

### `Lantana/` (1 file, 16 lines)

| File | Lines | Contents |
|---|--:|---|
| `Examples.lean` | 16 | Examples of small languages |

## `LantanaTest` (167 files, 24689 lines)

<!-- prose -->
The tests, whose directories follow those of the library; `Limits/` states limits of the logic as
closed theorems.
<!-- end prose -->

### `LantanaTest/Algebra/` (1 file, 49 lines)

| File | Lines | Contents |
|---|--:|---|
| `Measure.lean` | 49 | Tests of the measures |

### `LantanaTest/Budget/Core/` (4 files, 462 lines)

| File | Lines | Contents |
|---|--:|---|
| `Layer.lean` | 74 | Tests of the layer tactics |
| `Depth.lean` | 24 | Tests of the depth tactics |
| `Fund.lean` | 215 | Tests of units and funds |
| `Gas.lean` | 149 | Tests of gas and clocks |

### `LantanaTest/ProofMode/` (5 files, 1284 lines)

| File | Lines | Contents |
|---|--:|---|
| `CodeBinders.lean` | 210 | The binders of codes over data at Lantana's universes |
| `Cofix.lean` | 248 | Tests of coinduction |
| `CofixLifting.lean` | 227 | Tests of coinduction with the lifting lemmas |
| `Guarantee.lean` | 476 | Tests of the inference of guarantees |
| `Temporal.lean` | 123 | Tests of `iinv` on the temporal formulas over codes |

### `LantanaTest/` (3 files, 276 lines)

| File | Lines | Contents |
|---|--:|---|
| `Algebra.lean` | 156 | Tests of the cameras at fuel and layers |
| `Prelude.lean` | 31 | Tests of the prelude |
| `Temporal.lean` | 89 | Tests of the temporal layer |

### `LantanaTest/HeapLang/` (9 files, 2705 lines)

| File | Lines | Contents |
|---|--:|---|
| `Instances.lean` | 95 | Tests of HeapLang's notation and instances |
| `Fairness.lean` | 138 | Tests of HeapLang's declared fairness assumptions |
| `State.lean` | 169 | Tests of HeapLang's state |
| `PrimitiveLaws.lean` | 249 | Tests of HeapLang's primitive laws |
| `Tactics.lean` | 609 | Tests of HeapLang's step tactics |
| `Laws.lean` | 237 | Tests of HeapLang's laws and step tactics |
| `Loops.lean` | 303 | Tests of HeapLang's laws and step tactics at coinduction hypotheses |
| `SpecRules.lean` | 93 | Tests of HeapLang's laws and tactics at a call specification |
| `TacticsHeap.lean` | 812 | Tests of HeapLang's tactics of the heap, fork, calls and values |

### `LantanaTest/Lib/` (4 files, 644 lines)

| File | Lines | Contents |
|---|--:|---|
| `GhostMapAt.lean` | 27 | Tests of the ghost maps at a component |
| `GhostVarAt.lean` | 53 | Tests of the ghost variables at a component |
| `MonoNatAt.lean` | 37 | Tests of the monotone numbers at a component |
| `Libraries.lean` | 527 | The ghost libraries and the masked update at Lantana's universes |

### `LantanaTest/Model/Obligations/` (4 files, 152 lines)

| File | Lines | Contents |
|---|--:|---|
| `Obligation.lean` | 36 | Tests of obligations |
| `Witness.lean` | 24 | Tests of witnesses |
| `ModelRel.lean` | 36 | Tests of the round relations |
| `Forest.lean` | 56 | Tests of the forest of obligations |

### `LantanaTest/Temporal/` (4 files, 246 lines)

| File | Lines | Contents |
|---|--:|---|
| `TracePropRules.lean` | 34 | Tests of the rules of trace properties |
| `LeadsTo.lean` | 115 | Tests of leads-to |
| `Fairness.lean` | 68 | Tests of the attempt–grant theory of fairness |
| `Trace.lean` | 29 | Tests of trace properties |

### `LantanaTest/Model/` (5 files, 491 lines)

| File | Lines | Contents |
|---|--:|---|
| `World.lean` | 84 | The base of the tests of the model |
| `Preds.lean` | 88 | Tests of the predicates of obligations and witnesses |
| `Update.lean` | 80 | Tests of the model interpretation and of the model update |
| `Inv.lean` | 85 | Tests of the invariants over obligations |
| `Rounds.lean` | 154 | Tests of the rounds of the forest |

### `LantanaTest/Model/Ghost/` (4 files, 408 lines)

| File | Lines | Contents |
|---|--:|---|
| `OFair.lean` | 159 | Tests of the ghost state of fairness witnesses |
| `OSat.lean` | 73 | Tests of the ghost state of obligations |
| `OWit.lean` | 53 | Tests of the ghost state of witnesses |
| `OForest.lean` | 123 | Tests of the obligation forest |

### `LantanaTest/ProgramLogic/WeakestPre/` (12 files, 2345 lines)

| File | Lines | Contents |
|---|--:|---|
| `CallSpec.lean` | 164 | Tests of the parameters of a program and of call specifications |
| `Lang.lean` | 142 | The language and the base of the tests of the weakest precondition |
| `Call.lean` | 201 | Tests of calls and closing |
| `Fits.lean` | 120 | Tests of the fitting of the weakest precondition |
| `Rules.lean` | 131 | Tests of the custody of the state interpretation |
| `Simulation.lean` | 65 | Tests of a persistent frame |
| `WeakestPre.lean` | 174 | Tests of the weakest precondition |
| `Lifting.lean` | 466 | Tests of the lifting lemmas with the bill presented after the step |
| `Steps.lean` | 160 | Tests of the steps of the workers |
| `OwnedActions.lean` | 590 | Tests of fairness assumptions owned by threads |
| `PureSteps.lean` | 70 | Tests of the pure steps |
| `EctxLifting.lean` | 62 | Tests of the lifting lemmas for languages with evaluation contexts |

### `LantanaTest/ProgramLogic/` (12 files, 1285 lines)

| File | Lines | Contents |
|---|--:|---|
| `TraceCells.lean` | 94 | The base of the tests of the trace layer |
| `History.lean` | 69 | Tests of the history of configurations |
| `Record.lean` | 95 | Tests of records and guarantees |
| `Registry.lean` | 96 | Tests of the temporal registry |
| `GuaranteeRules.lean` | 108 | Tests of the rules of guarantees |
| `Temporal.lean` | 118 | Tests of the temporal interpretation and the tokens |
| `RecordFits.lean` | 94 | Tests of the fitting of records, guarantees and the temporal interpretation |
| `ModelUpdate.lean` | 101 | Tests of the masked model update |
| `TemporalRules.lean` | 157 | Tests of the rules of the temporal tokens |
| `TemporalRun.lean` | 88 | Tests of the run and of the guarantees of the tokens |
| `TemporalRulesSet.lean` | 106 | Tests of the rules of sets and forests of untils |
| `Adequacy.lean` | 159 | Tests of adequacy |

### `LantanaTest/ProgramLogic/Obligations/` (4 files, 721 lines)

| File | Lines | Contents |
|---|--:|---|
| `Defs.lean` | 106 | Tests of the predicates of the interface of obligations |
| `Predicates.lean` | 38 | Tests of the predicates of obligations and witnesses |
| `Forest.lean` | 310 | Tests of the rules of the obligation forest |
| `ForestRules.lean` | 267 | Tests of the derived rules of the obligation forest |

### `LantanaTest/ToyMach/` (16 files, 2511 lines)

| File | Lines | Contents |
|---|--:|---|
| `Resources.lean` | 101 | Tests of the toy's ghost state and of the mirrors |
| `Runs.lean` | 143 | Tests of the facts of the toy machine's runs and of item 5 on traces |
| `Ledger.lean` | 177 | Tests of the toy's ledger, state interpretation and initial resources |
| `Halted.lean` | 87 | Tests of the mirror of a halted hart |
| `Rules.lean` | 295 | Tests of the toy machine's rules for single instructions |
| `Out.lean` | 133 | Tests of the bytes an era has emitted |
| `Sig.lean` | 215 | Tests of the signature of a ToyMach user |
| `World.lean` | 118 | Tests of the toy's trace properties, adequacy and closed signature |
| `Bill.lean` | 305 | Tests of the bill and its fuel |
| `Era.lean` | 212 | Tests of the crash registry of an era |
| `Fair.lean` | 130 | Tests of the rules at exact counts |
| `Device.lean` | 118 | Tests of the device's standing promise |
| `Harts.lean` | 75 | Tests of the two harts with their promises |
| `Liveness.lean` | 123 | Tests of the liveness items and the toy's theorem |
| `Safety.lean` | 35 | Tests of the safety half of the toy's theorem |
| `Lang.lean` | 244 | Tests of the toy machine's language |

### `LantanaTest/Extensions/` (2 files, 169 lines)

| File | Lines | Contents |
|---|--:|---|
| `GuaranteeRec.lean` | 65 | Tests of the guarantees of fixed points |
| `GuaranteeSaved.lean` | 104 | Tests of the guarantees in ghost state |

### `LantanaTest/ProgramLogic/Formula/` (4 files, 942 lines)

| File | Lines | Contents |
|---|--:|---|
| `Temporal.lean` | 119 | Tests of the temporal formulas over codes |
| `Lang.lean` | 266 | The language and the base of the tests of the formula layer |
| `TemporalRules.lean` | 293 | Tests of the rules of the temporal formulas over codes |
| `Callback.lean` | 264 | A callback that stores itself, at the general layer |

### `LantanaTest/Extensions/ProgramLogic/WeakestPre/` (1 file, 123 lines)

| File | Lines | Contents |
|---|--:|---|
| `Link.lean` | 123 | Tests of linking |

### `LantanaTest/ProgramLogic/Knowledge/` (2 files, 410 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lang.lean` | 129 | The language and the base of the tests of claims |
| `Claims.lean` | 281 | Tests of claims: a loop stored in the invariant it opens |

### `LantanaTest/Budget/ToyMach/` (6 files, 504 lines)

| File | Lines | Contents |
|---|--:|---|
| `Rules.lean` | 114 | Tests of the rules of ToyMach with units |
| `EraRegistry.lean` | 113 | Tests of a thread's promise with a unit |
| `Wait.lean` | 66 | Tests of the secondary's wait with units |
| `Device.lean` | 96 | Tests of the device with units |
| `Harts.lean` | 76 | Tests of the two harts with units |
| `Liveness.lean` | 39 | Tests of the toy's theorem with units |

### `LantanaTest/Extensions/CrashRegistry/` (3 files, 533 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 147 | Tests of the crash registry's foundation |
| `Crash.lean` | 159 | Tests of the crash of a crash registry |
| `Operations.lean` | 227 | Tests of the members' operations of the crash registry |

### `LantanaTest/Examples/` (3 files, 146 lines)

| File | Lines | Contents |
|---|--:|---|
| `CrashGroup.lean` | 50 | Tests of the group of workers crashed together |
| `CrashWorker.lean` | 47 | Tests of the language whose threads crash |
| `Events.lean` | 49 | Tests of the language whose steps emit events |

### `LantanaTest/Budget/HeapLang/` (1 file, 601 lines)

| File | Lines | Contents |
|---|--:|---|
| `Tactics.lean` | 601 | Tests of the gas tactics |

### `LantanaTest/Limits/ProgramLogic/` (1 file, 211 lines)

| File | Lines | Contents |
|---|--:|---|
| `NonstrictMove.lean` | 211 | A move below an obligation of the same layer is unsound |

### `LantanaTest/HeapLang/Examples/` (13 files, 792 lines)

| File | Lines | Contents |
|---|--:|---|
| `Callback.lean` | 84 | Tests of the callback that stores itself |
| `CertDischarge.lean` | 79 | Tests of the discharge before a store |
| `FlagFork.lean` | 38 | Tests of the flag set by a forked thread |
| `Nondet.lean` | 81 | Tests of the nested waits |
| `FlagClient.lean` | 64 | Tests of the client of the flag |
| `HandoffClient.lean` | 67 | Tests of the client of the hand-off |
| `TicketLock2Client.lean` | 45 | Tests of the client of the starvation-free ticket lock |
| `Coin.lean` | 65 | Tests of the thread that waits for a fair coin |
| `FlagStableClient.lean` | 58 | Tests of the client of the stable flag |
| `HandoffFlagStableClient.lean` | 49 | Tests of the client of the hand-off over the stable flag |
| `TicketLock2Contended.lean` | 47 | Tests of the contended client of the starvation-free ticket lock |
| `TaskQueueClient.lean` | 66 | Tests of the client of the task queue |
| `TaskQueueFlagStableClient.lean` | 49 | Tests of the client of the task queue over the stable flag |

### `LantanaTest/HeapLang/Lib/` (11 files, 1661 lines)

| File | Lines | Contents |
|---|--:|---|
| `ExtendedInt.lean` | 71 | Tests of the extended integers |
| `Flag.lean` | 144 | Tests of the flag |
| `Task.lean` | 102 | Tests of stored tasks |
| `FlagStable.lean` | 121 | Tests of the stable flag |
| `Handoff.lean` | 110 | Tests of the hand-off cell |
| `FlagSpec.lean` | 140 | Tests of the specification of a flag |
| `TicketLock2.lean` | 166 | Tests of the starvation-free ticket lock |
| `TicketLock.lean` | 180 | Tests of the ticket lock |
| `TicketLockMono.lean` | 195 | Tests of the ticket lock with a monotone `next` |
| `Queue.lean` | 192 | Tests of the queue |
| `TaskQueue.lean` | 240 | Tests of the task queue |

### `LantanaTest/HeapLang/Sig/` (10 files, 3094 lines)

| File | Lines | Contents |
|---|--:|---|
| `Basic.lean` | 258 | Tests of the signature of a HeapLang user |
| `Claims.lean` | 238 | Tests of the claims of a signature |
| `Invariants.lean` | 174 | Tests of the invariants, saved propositions and stored updates of a signature |
| `Rules.lean` | 122 | Tests of the weakest precondition at a signature |
| `Temporal.lean` | 233 | Tests of the temporal formulas of a signature |
| `Adequacy.lean` | 231 | Tests of adequacy at a signature |
| `Notation.lean` | 321 | Tests of the notation of a signature |
| `Triple.lean` | 524 | Tests of the triple of a signature |
| `CallSpec.lean` | 174 | A library as a call specification, above the interface |
| `Printing.lean` | 819 | Tests of the printing of HeapLang's signature |

### `LantanaTest/Budget/HeapLang/Examples/` (12 files, 544 lines)

| File | Lines | Contents |
|---|--:|---|
| `CertDischarge.lean` | 38 | Tests of the discharge before a store, paid by units |
| `FlagFork.lean` | 38 | Tests of the flag set by a forked thread, paid by units |
| `Nondet.lean` | 31 | Tests of the nested waits to a nondeterministic depth, paid by units |
| `FlagClient.lean` | 52 | Tests of the client of the flag, paid by units |
| `HandoffClient.lean` | 64 | Tests of the client of the hand-off, paid by units |
| `Coin.lean` | 24 | Tests of the thread that waits for a fair coin, paid by units |
| `FlagStableClient.lean` | 52 | Tests of the client of the stable flag, paid by units |
| `HandoffFlagStableClient.lean` | 45 | Tests of the client of the hand-off over the stable flag, paid by units |
| `TicketLock2Client.lean` | 38 | Tests of the client of the starvation-free ticket lock, paid by units |
| `TicketLock2Contended.lean` | 38 | Tests of the contended client of the starvation-free ticket lock, paid by units |
| `TaskQueueClient.lean` | 77 | Tests of the client of the task queue, paid by units |
| `TaskQueueFlagStableClient.lean` | 47 | Tests of the client of the task queue over the stable flag, paid by units |

### `LantanaTest/Budget/HeapLang/Lib/` (11 files, 1380 lines)

| File | Lines | Contents |
|---|--:|---|
| `ExtendedInt.lean` | 53 | Tests of the extended integers paid by units |
| `Flag.lean` | 175 | Tests of the flag paid by units |
| `Task.lean` | 133 | Tests of stored tasks paid by units |
| `FlagStable.lean` | 148 | Tests of the stable flag paid by units |
| `Handoff.lean` | 85 | Tests of the hand-off cell paid by units |
| `FlagSpec.lean` | 148 | Tests of the specification of a flag paid by units |
| `TicketLock.lean` | 178 | Tests of the ticket lock paid by units |
| `TicketLock2.lean` | 102 | Tests of the starvation-free ticket lock paid by units |
| `TicketLockMono.lean` | 118 | Tests of the ticket lock with a monotone `next`, paid by units |
| `Queue.lean` | 114 | Tests of the queue paid by units |
| `TaskQueue.lean` | 126 | Tests of the task queue paid by units |

## The roots (2 files, 204 lines)

| File | Lines | Contents |
|---|--:|---|
| `Lantana.lean` | 28 | Lantana: a separation logic for liveness, with its languages, examples and budgets |
| `LantanaTest.lean` | 176 | The tests of Lantana: one test file for each library file or directory of `Lantana/` |
