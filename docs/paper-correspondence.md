# From the paper to Lean

This document relates *Decoupling Liveness Obligations from Threads in the Lantana Concurrent
Separation Logic* (POPL 2027) to Lantana-Lean. It follows
[PAPER.md](https://github.com/dongjaelee1/liveness/blob/main/PAPER.md) of the Rocq development,
section by section and row by row, and gives the Lean name of each item. Lean names are
relative to the namespace `Lantana`, and files to `Lantana/`.

1. [Results](#1-results)
2. [Differences from the paper](#2-differences-from-the-paper)
3. [Predicates](#3-predicates-fig-1-35)
4. [Rules](#4-rules-figs-36-5)
5. [Traces, temporal properties and adequacy](#5-traces-temporal-properties-and-adequacy-6-fig-7)
6. [Case studies](#6-case-studies-27)
7. [Checking the results](#7-checking-the-results)

## 1. Results

| Result | Paper | Lean |
|---|---|---|
| The logic: the predicates and the rules the paper displays, as lemmas about `lWP` and the model update `\|={E}=>m`; the carrier rules become rules of the obligation forest | §1–§5, Figs. 1, 3–6 | `Lantana/` |
| Adequacy: `lwp_adequacy_temporal` (Theorem 1), and Iris-style safety `lwp_adequacy_safety`, at a world; their general forms over the interface, `lwp_adequacy_temporal_gen` and `lwp_adequacy_safety_gen` | §6 | `Trace/Ranks/Adequacy.lean`; `Trace/Adequacy/Temporal.lean`, `Trace/Adequacy/Safety.lean` |
| The case studies, with end-to-end liveness and safety theorems for the client programs | §2, §4.3, §5, §7 | `HeapLang/Examples/` |
| The pure-step rule that burns no fuel of the counterexample, as the class `LwpNoLc`, with its two loops; no theorem assumes it ([§6](#6-case-studies-27)) | end of §6.2 | `HeapLang/Examples/Paradox.lean` |
| Nothing is admitted, and the results assume only Lean's standard axioms | — | [§7](#7-checking-the-results) |

## 2. Differences from the paper

The differences that PAPER.md describes hold for Lean as well, but for its trace specifications:
the weakest precondition `lWP` replaces the fuel-burning triple, obligations form a forest
without carriers, and temporal formulas are propositions with guarantees `P ⊨ₜ G`. In Lean:

- The triple is a texan `lWP` triple whose superscripts are assertions `thCarriers i G`,
  the bill of the thread: what a step pays for.
  ```
  l{{{ threadExpr i C e ∗ thCarriers i G ∗ P }}} e @ i; E
  l{{{ v, RET v; threadExpr i C (.val v) ∗ thCarriers i G' ∗ Q v }}}
  ```
  The rules of the triple are `lwp_*` lemmas or entailments and model updates `|={E}=>m`, usable
  at any point of an `lWP` proof (`mupd_lwp`, `lwp_mupd`).
- The obligation forest: parents are `Parent.thread i` and `Parent.obl k`, and
  `Par.kids p K` says that the children of `p` are `K`. A thread `i` also has its bill
  `thCarriers i B`, an upper bound of its children (creating a child under the thread adds it
  to the bill, a discharge leaves the bill to be brought down), and its running handle
  `thActive i`, by which it ends. The interface is
  `ProgramLogic/OblForest.lean`, sealed: its predicates are irreducible definitions over the
  model `Model.OPreds`, unfolded only in that file, rather than a class with one instance.
  Derived rules are in `ProgramLogic/OblPredicates.lean` (fuel and credits),
  `ProgramLogic/OblWitness.lean` (witness induction), `ProgramLogic/ModelUpdate.lean` (the model
  updates) and `ProgramLogic/OblForestRules.lean` (allocation, moves and discharges).
- Temporal formulas `alwaysI`, `untilI`, `finallyI` are propositions with ranks; a guarantee
  `P ⊨ₜ[s] G` (`guarAt s P G`, at a level `s`, which in the tower is a rank; `P ⊨ₜ G` at the
  rank found for `P`) concludes a trace property `G`, inferred by `GuarOfAt` and checked by
  `IntoGuarAt` instances, and adequacy concludes `G` (`Trace/Guarantee.lean`,
  `Trace/Ranks/Guarantee.lean`, `Trace/GuaranteeInfer.lean`).
- Trace properties, no trace specifications: the entailment of trace properties `G ⊆ H` is
  LTL on traces (`Temporal/TracePropRules.lean`), and it transports guarantees
  (`guarAt_weaken`).
- No step-indexing: the propositions are predicates on a tower of resource worlds indexed
  by ranks (`no-step-index/`, `BaseLogic/Ranks/World.lean`), with no later modality and no later
  credits, so `£ α`, LC-SPEND and LÖB have no counterpart. An invariant has the rank of its body
  and its handle is one rank above, and the fancy update may open every invariant. `lWP` is a
  greatest fixpoint, and loops are proved by coinduction, with coinduction hypotheses usable
  after a step (`lwp_coind`).
- Stored tasks: the handoff stores a task as the runs of its judgment `taskAt`, claims at the
  decoder of the world known at the task rank `rt` (`Task.isKnownTask`, `Task.knownRuns`,
  `HeapLang/Examples/TaskClaims.lean`): they are known from a capture that fits at `rt`, and
  they give the judgment back by the consistency of what is known. The task queue stores a task
  as the floor at `rt` of its judgment in a family of judgments (`Task.isTask`), and its tasks
  are client code against the specification of its own `putTask` (`TaskQueue.putSpec`,
  `TaskQueue.taskQ`). The reentrant client of §7.3 puts its successor into the queue that stores
  it, and is client code by coinduction, where the paper uses LÖB (`docs/program-logic.md`,
  §2.3).

Lean adds what neither the paper nor the Rocq development has: crashed threads
(`docs/activity.md`), and fairness assumptions that a language declares, with fairness witnesses
by which a thread waits for a grant of its environment (`docs/fairness.md`).

Lean also departs from the Rocq development in its implementation ([`rocq.md`](rocq.md)): one
language per world with thread ids as positions in the pool, no observations or prophecies, a
fixed fair-scheduler bound and fuel type, and ghost names exposed by allocation.

## 3. Predicates (Fig. 1, §3–§5)

| Paper | Lean | File |
|---|---|---|
| `{P}^G_i e {Q}^G'_E` (fuel-burning triple) | the texan `lWP` triple of §2 (persistent, as the `□`-specifications of §3.4) | `ProgramLogic/Notation.lean`, `ProgramLogic/WeakestPre.lean` |
| carrier superscripts / `carriers_i G` (Thm 1) | no carriers: `thCarriers i G`, the bill of thread `i`, an upper bound of its children `thKids i K`; every initial thread starts with `thActive i ∗ thKids i ∅ ∗ thCarriers i ∅` | `ProgramLogic/OblForest.lean` |
| `Fuel^ℓ_G μ` | no carrier fuel: `Obl.fuel k ℓ μ` of each obligation `k` of the bill; for a set, `Obl.fuels K μ` | `ProgramLogic/OblForest.lean` |
| `obls^ℓ_g K` | `Par.kids p K` (`thKids i K` at a thread, `oblKids k K` at an obligation); below an obligation the layer bound is its witness layer (`Par.below`, `Par.le`) | `ProgramLogic/OblForest.lean` |
| `Φ until^k_q Ψ` | `untilI N k q P Q` (variant `untilIGuar` with given readings); guarantee `guarAt_untilI`. A discharged until is `untilIDone k Q` (`untilI_discharge_done`, or `untilIDone_init` for an until fulfilled at its allocation); guarantee `guarAt_untilIDone` | `Trace/TemporalFormula.lean` (`untilIGuar`), `Trace/Ranks/TemporalFormula.lean`, `Trace/Ranks/TemporalFormulaRules.lean`, `Trace/Ranks/TemporalFormulaRun.lean` |
| `finally^k Φ` | `finallyI N k q Q`, the until with left formula `True` | `Trace/Ranks/TemporalFormula.lean` |
| `obl∎ k` (discharged) | `Obl.discharged k` | `ProgramLogic/OblForest.lean` |
| `tr$^ℓ_k m` (transfer credit) | `Obl.fuel k ℓ m` (the only kind of fuel) | `ProgramLogic/OblForest.lean` |
| `wit^ℓ k` (witness) | `Wit.layer k ℓ` | `ProgramLogic/OblForest.lean` |
| `wit€ k` (witness credit, §4.1) | `Wit.cred k a` (`a : Fuel`, an ordinal amount; a step gives `Wit.cred k 1`) | `ProgramLogic/OblForest.lean` |
| `∎ i` (thread finished, Thm 1) | `Th.done i` | `ProgramLogic/OblForest.lean` |
| `always I` | `alwaysI N I` (variants `alwaysIAs`, `alwaysIGuar`); guarantee `guarAt_alwaysI` | `Trace/Ranks/TemporalFormula.lean`, `Trace/Ranks/TemporalFormulaRun.lean` |
| `£ α` (transfinite later credits) | none: the logic has no later and no later credits ([§2](#2-differences-from-the-paper)) | — |
| `Measure` (with extension measure `∇`, §3.2) | inductive `Measure`; `∇` is `Measure.extend`; the interpretation into ordinals is `Measure.rep` | `Algebra/Measure.lean` |
| layers `ℓ` (ordinals) | `Layer := Ordinal.{0}`, from the `Ordinals` package of Iris-Lean (one copy of the ordinals) | `Prelude/Ordinal.lean` |

## 4. Rules (Figs. 3–6, §5)

| Paper rule | Lean | File |
|---|---|---|
| STEP-PURE, STEP-PURE-LC, STEP-PURE-WIT | `lwp_pure_step`, with no later credit; HeapLang instance `HeapLang.lwp_pure_step` | `ProgramLogic/PureSteps.lean`, `HeapLang/PrimitiveLaws.lean` |
| STEP-REF / STEP-STORE / STEP-LOAD | `HeapLang.lwp_alloc` / `HeapLang.lwp_store` / `HeapLang.lwp_load` | `HeapLang/PrimitiveLaws.lean` |
| FORK* | `HeapLang.lwp_fork` (the children `K ⊆ G` given to the new thread move with one unit of fuel each; the new thread starts with `thActive j ∗ thKids j K ∗ thCarriers j K`) | `HeapLang/PrimitiveLaws.lean` |
| EXIT | `lwp_value`; `Th.terminate` turns `thActive i` and `thKids i ∅` into `Th.done i`, which forked threads owe in their postcondition (`lwp.liftTerm`) | `ProgramLogic/WeakestPreRules.lean`, `ProgramLogic/OblForest.lean`, `ProgramLogic/WeakestPreStep.lean` |
| FINALLY-EXIT* | `HeapLang.Examples.threadExpr_terminate_finally` | `HeapLang/Examples/Lib.lean` |
| FINALLY-ALLOC* | `finallyI_alloc` (or `Obl.new`, then `finallyI_init`) | `Trace/Ranks/TemporalFormulaRules.lean` |
| BIND | `lwp_bind` | `ProgramLogic/WeakestPreRules.lean` |
| FRAME, UPD-ELIM | `lwp_strong_mono`, `fupd_lwp` / `lwp_fupd` / `mupd_lwp` / `lwp_mupd` | `ProgramLogic/WeakestPreRules.lean` |
| CARRIER-ALLOC | no carriers: `Obl.new` creates an obligation below a parent | `ProgramLogic/OblForest.lean` |
| CARRIER-DELETE | no carriers: `Obl.discharge_leaf` discharges a childless obligation; its children can first move up for free (`Obl.move_up`; both: `Obl.discharge_lift_kids`) | `ProgramLogic/OblForest.lean`, `ProgramLogic/OblForestRules.lean` |
| FUELS-ADD / FUELS-UNION / FUELS-EMPTY | `Obl.fuel_add`, `Obl.fuels_union` / `Obl.fuels_diff`; FUELS-EMPTY is the empty big-op | `ProgramLogic/OblForest.lean`, `ProgramLogic/OblPredicates.lean` |
| FUELS-LAYER | `Obl.fuel_extend` (and `Obl.fuel_extend_set`) | `ProgramLogic/OblForest.lean`, `ProgramLogic/OblPredicates.lean` |
| ALWAYS-ALLOC / ALWAYS-ACC | `alwaysI_alloc` / `alwaysI_acc`; guarantee `guarAt_alwaysI` | `Trace/Ranks/TemporalFormulaRules.lean`, `Trace/Ranks/TemporalFormulaRun.lean` |
| LÖB | none; loops are proved by coinduction: `lwp_coind` and the tactic `lwp_coind`, with coinduction hypotheses usable after a step | `ProgramLogic/WeakestPre.lean`, `ProgramLogic/Coind.lean` |
| LC-SPEND | none ([§2](#2-differences-from-the-paper)) | — |
| UNTIL-ALLOC | `untilI_alloc` (or `Obl.new`, then `untilI_init`) | `Trace/Ranks/TemporalFormulaRules.lean` |
| UNTIL-ACC | `untilI_acc` | `Trace/Ranks/TemporalFormulaRules.lean` |
| UNTIL-DISCHARGE | `untilI_discharge`, `finallyI_discharge` (`untilI_discharge_done` gives the done until) | `Trace/Ranks/TemporalFormulaRules.lean` |
| UNTIL-DONE-FALSE | `untilI_discharged_false` | `Trace/Ranks/TemporalFormulaRules.lean` |
| UNTIL-SPLIT | `untilI_frac_split`, `untilI_frac_add` | `Trace/Ranks/TemporalFormulaRules.lean` |
| WIT-IND | `Wit.layer_ind` | `ProgramLogic/OblWitness.lean` |
| OBLS-OFFLOAD | `Obl.move` (an obligation moves with its subtree, burning one unit of its own fuel above the new parent's witness layer, `Par.below`); set versions `Obl.move_set` / `Obl.move_thread_set` / `Obl.move_obl_set` | `ProgramLogic/OblForest.lean`, `ProgramLogic/OblForestRules.lean` |

## 5. Traces, temporal properties and adequacy (§6, Fig. 7)

| Paper | Lean | File |
|---|---|---|
| `Cfg`, `TPool`, THREAD-STEP/THREAD-DONE, `Trace`, `Behavior` | `Cfg`, `ThreadPool` (a list; thread ids are positions), `ThreadStep` / `ThreadDone`, `Trace C` (traces of any configuration type; adequacy reads traces of `EventCfg Expr State Event`, a configuration with the events of the step that reached it), `isBehavior` over a thread system `ThreadSystem C`; no observations. Additionally `ThreadStuck`: a stuck thread stutters, so stuck executions are behaviors too. Traces carry no scheduled-thread label: a behavior is a run in which some thread takes a trace step (`TraceStep i`) at every position, and the adequacy proof chooses the schedule | `Temporal/Trace.lean`, `Temporal/ThreadSystem.lean`, `ProgramLogic/Configuration.lean` |
| temporal properties `Φ, Ψ` and `⟦·⟧_t` | trace properties `TrProp` with `□ₜ`, `Uₜ`, `◇ₜ`: Always is `TrProp.always`, Until is `TrProp.strongUntil`, Finally is `TrProp.eventually`; a guarantee concludes one, with no internal reading | `Temporal/Trace.lean`, `Trace/StateAtom.lean` (rules: `Temporal/TracePropRules.lean`, `Trace/StateAtom.lean`) |
| `Fair` (fair scheduling) | `fairScheduling`: the strong fairness `Fairness.Sched.strongFair` of every thread's scheduling action (enabled where the thread is active, granted at its trace step); equal to weak fairness where activity is convex, for a thread that stays crashed once crashed (`Cfg.sched_strongFair_iff_weakFair`) | `Temporal/Fairness/Scheduling.lean`, `ProgramLogic/Configuration.lean` |
| logical assertions `φ` and `⟦·⟧_l` | no syntax: temporal formulas are propositions; guarantee `P ⊨ₜ[s] G` (`guarAt s P G`) at a level `s`, and `P ⊨ₜ G` (`guar P G`) at the rank found for `P`, inferred by `GuarOfAt` and checked by `IntoGuarAt` | `Trace/Guarantee.lean`, `Trace/Ranks/Guarantee.lean`, `Trace/GuaranteeRules.lean`, `Trace/GuaranteeInfer.lean` |
| `lift` | `TrProp.canon P`, the canonical trace property guaranteed by `P` at the rank found for it (`guar_canon`), and `TrProp.canonAt s P` at the level `s`; the one inferred from the shape of `P` is the output of `GuarOfAt` (`TrProp.inferredAt`) | `Trace/Guarantee.lean`, `Trace/Ranks/Guarantee.lean`, `Trace/Ranks/GuaranteeRules.lean`, `Trace/GuaranteeInfer.lean` |
| `Label s e`, `ChooseNat`, atomic property `label_i "s" v` | `HeapLang.Exp.label`, `HeapLang.Exp.chooseNat`; atomic properties are state predicates `HeapLang.PointsToSat` / `HeapLang.ThreadExprSat`, read as `TrProp.state`; `l ↦ some v` and `threadExpr i C e` (`exits v @ i`) determine them through the state interpretation (`StateFact` instances, `HeapLang/TemporalLaws.lean`), so they guarantee them (`guarAt_stateFact`) | `HeapLang/Syntax.lean`, `HeapLang/Semantics.lean`, `Trace/GuaranteeRules.lean` |
| `lwp` | `Lwp.lwp`, notation `lWP e @ s; i; E {{ Φ }}`, with coinduction hypotheses `lWP⟨r, g⟩ e @ s; i; E {{ Φ }}`; one step `lwp.step` | `ProgramLogic/Notation.lean`, `ProgramLogic/WeakestPre.lean`, `ProgramLogic/WeakestPreStep.lean` |
| obligation state `Ω`, witness state `W` | `Model.Obligations`, `Model.Witnesses`; the forest is kept by `Model.oforest` | `BaseLogic/Obligations/Obligation.lean`, `BaseLogic/Obligations/Witness.lean`, `BaseLogic/Obligations/OForest.lean` |
| model interpretation `M` | `Model.modelInterp` (with the forest invariant and the model history `Model.modelHistoryInterp`) | `BaseLogic/Obligations/MUpd.lean`, `BaseLogic/Obligations/ModelHistory.lean` |
| model update modality | `mupdBase` / `mupdFancy`; the `lWP`-facing form is `mupd` (`\|={E}=>m`), and the step modalities are `mprog` / `mphys` | `ProgramLogic/OblForest.lean`, `BaseLogic/Obligations/MUpd.lean` |
| fair-scheduler invariant `H` | `Model.OWitInv` | `BaseLogic/Obligations/ModelRel.lean` |
| state interpretation `S` | `HeapLang.stateInterp` (HeapLang) and `historyInterp` (its wrapper for the adequacy proof) | `HeapLang/PrimitiveLaws.lean`, `ProgramLogic/HistoryInterp.lean` |
| Theorem 1 (Adequacy) | `lwp_adequacy_temporal`: if the initial resources give a resource `P` of some rank that guarantees `G` at its rank (`P ⊨ₜ G`), every fair behavior from the initial configuration on which the declared fairness assumptions hold satisfies `G`; the weakest preconditions are `NotStuck`, which refutes the stuck behaviors. Over the interface, `lwp_adequacy_temporal_gen` takes a guarantee `P ⊨ₜ[s] G` at a level `s`, in its premise `AdequacyPremise`. Iris-style safety `lwp_adequacy_safety` (`lwp_adequacy_safety_gen`): on the same fair behaviors no thread of the pool is ever stuck, and whenever the chosen initial thread is a value, its postcondition holds (`safetyIris`) | `Trace/Ranks/Adequacy.lean`, `Trace/Adequacy/Temporal.lean`, `Trace/Adequacy/Safety.lean` |

A guarantee turns its formula into a *record* (`record`) of what the formula holds
at each position, and before every step the proof of Theorem 1 certifies every registered
temporal formula, by induction on the levels of the registered formulas (`reg_check`,
`Trace/TemporalFormulaRun.lean`).

## 6. Case studies (§2–§7)

All in `HeapLang/Examples/`; each file's names are in `HeapLang.Examples.<File>`.

| Paper | Lean | File |
|---|---|---|
| Flag module: `init`/`set`/`wait`; `isFlag`; `FlagObl`; SPEC-INIT/SPEC-SET/SPEC-WAIT | `init`/`set`/`wait`; `isFlag` (guarantee `guar_isFlag`, trace specification `flagTrSpec`); `flagTk`; `init_spec` / `set_spec` / `wait_spec` | `Flag.lean` |
| `main` (§2) and its trace property | `main`, `main_spec`, end-to-end `main_adequacy` | `FlagFork.lean` |
| `nest` / `nondet` (§4.3); SPEC-NEST/SPEC-NONDET | `nest` / `nondet`; `Nondet.nest_spec` / `Nondet.nondet_spec` | `Nondet.lean` |
| Handoff: `send`/`receive`; `HandoffBuf`; `isHandoff`; `TaskSpec`; SPEC-SEND/SPEC-RECEIVE | `send`/`receive`; `handoffInv`; `isHandoff`; `Task.isKnownTask`, the runs of the judgment `Task.taskAt` known at the task rank `rt` ([§2](#2-differences-from-the-paper)); `send_spec` / `receive_spec` | `Handoff.lean`, `TaskClaims.lean`, `Task.lean` |
| `handoffMain` (§5.2); SPEC-HANDOFF-MAIN | `main`, `main_spec`, `adequacy` | `HandoffClient.lean` |
| Ticket lock (§7.1): `TLInv`; `TLObl`; SPEC-ACQUIRE/SPEC-RELEASE | `isFairLock`; `lockToken`; `init_spec` / `acquire_spec` / `release_spec` (and `delete_spec`) | `TicketLock/Invariant.lean`, `TicketLock/Specs.lean`, `TicketLock/Acquire.lean` |
| Queue (§7.2): `QInv`; SPEC-ENQUEUE/SPEC-DEQUEUE | `isQueue` (with `worker` for the primary); `init_spec` / `enqueue_spec` / `dequeue_spec` | `Queue/Defs.lean`, `Queue/Specs.lean` |
| Task queue (§7.3): `TQInv`; SPEC-PUT-TASK/SPEC-WORKER | `isTaskQueue`; `init_spec` / `putTask_spec` / `runTask_spec` / `worker_spec` | `TaskQueue.lean` |
| Reentrant client `decr` / `clientMain` (§7.3); SPEC-DECR/SPEC-DECR-CLIENTMAIN | `decrReentrant` / `main`; `decrReentrant_putSpec` (client code against the specification of the queue's `putTask`, by coinduction), `decrReentrant_spec` / `main_spec`; `adequacy` | `TaskQueueClient.lean` |

Each specification states its cost as `∃ μ : Measure, …`, the fuel it asks of each obligation
of the caller's bill. The measure is the witness that the proof chooses (for the ticket locks in
`TicketLock/Specs.lean`, `TicketLock/Acquire.lean` and `TicketLock2/Specs.lean`, for the queue in
`Queue/Specs.lean`); a client is proved against the statement, whatever the measure is.

End-to-end theorems. Each client program has three, over all fair behaviors from its initial
configuration:

- `*_adequacy` instantiates `lwp_adequacy_temporal`: `FlagFork.main_adequacy`,
  `FlagClient.adequacy`, `HandoffClient.adequacy`, `TaskQueueClient.adequacy`, and beyond the
  paper
  `TicketLock2Client.ticketLockClient_adequacy` and `CertDischarge.adequacy`;
- `*_safety_adequacy` instantiates `lwp_adequacy_safety` (for example
  `FlagFork.main_safety_adequacy`);
- `*_liveness_safety` states both (for example `FlagFork.main_liveness_safety`).

The counterexample of §6.2. `Paradox` states the HeapLang rule for one pure step without
fuel as the class `LwpNoLc`, with the two loops of the counterexample. No theorem assumes the
rule: thread `0`'s loop by the rule would need the coinduction hypothesis after a step whose
continuation is a plain `lWP`.

Beyond the paper:

- `NonstrictMove.absurd`: moving an obligation below one of the same layer is unsound.
- `TicketLock2.fairLock_starvationFree` and `TicketLock2Client.ticketLockClient_adequacy`: a
  starvation-free ticket lock, independent of `TicketLock`; `TicketLock2Iface` gives it as a
  library of call specifications (`docs/program-logic.md`, §2.4).
- `TicketLockMono.aliveFairLock_starvationFree`: the lock of `TicketLock` whose invariant keeps
  `next` by the cell `TicketLockMono.monoCell` (a `TicketLock.NextCell`), so that its guarantee
  records that `next` never decreases, and a lock that cannot be deleted is starvation free.
- `CertDischarge.adequacy`: a discharge in the pre-step model update.
- `FlagStable.flagTrSpec_stays`: a flag that stays set. The clients of the flag are stated over
  any flag (`FlagSpec`, with the values `Flag.spec` and `FlagStable.spec`): `FlagClient`,
  `HandoffClient` and `TaskQueueClient` are proved once, and `FlagStableClient`,
  `HandoffFlagStableClient` and `TaskQueueFlagStableClient` are the same clients at the stable
  flag.
- `QueueClient`, `QueueClaimsClient` and `QueueProviders`: the reentrant client of the task
  queue, with the same end-to-end theorems, by captures, by known claims and by providers that
  only submit (`docs/program-logic.md`, §2.6).

## 7. Checking the results

`scripts/check-all.sh` runs every check (`README.md`, "Build and check"). The build checks every
proof; `scripts/audit.sh` checks that no `sorry`, `admit`, `axiom` or `native_decide` occurs in
`Lantana/`, `LantanaTest/` and `no-step-index/`; `scripts/Axioms.lean` checks that no
declaration of `Lantana` or `LantanaTest` depends on an axiom other than Lean's three standard
axioms, `propext`, `Classical.choice` and `Quot.sound`, and prints the axioms of the main
theorems. To read a statement, open a file with the Lean language server, or run, after
`lake build`:

```
lake env lean --stdin <<'EOF2'
import Lantana
#check @Lantana.lwp_adequacy_temporal
#print axioms Lantana.lwp_adequacy_temporal
EOF2
```
