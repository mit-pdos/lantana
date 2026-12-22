# From the paper to Lean

This document relates *Decoupling Liveness Obligations from Threads in the Lantana Concurrent
Separation Logic* (POPL 2027) to Lantana-Lean. It follows
[PAPER.md](https://github.com/dongjaelee1/liveness/blob/main/PAPER.md) of the Rocq development,
section by section and row by row, and gives the Lean name of each item. Lean names are
relative to the namespace `Lantana`, but those of a level (`Level.…`) and of a theory
(`Theory.…`), which are relative to `NoStepIndex.Formula`; the names of a library of HeapLang are
in `HeapLang.<Library>`, those of an example in `HeapLang.Examples.<File>`. Files are relative to
`Lantana/`.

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
| The logic: the predicates and the rules the paper displays, as laws of the judgment `glwp` and of the model update `mupd`, and at a signature of HeapLang as triples; the carrier rules become rules of the obligation forest | §1–§5, Figs. 1, 3–6 | `Lantana/` |
| Adequacy: `plwp_adequacy_temporal` (Theorem 1), and Iris-style safety `plwp_adequacy_safety`; their forms at a theory (`Theory.plwp_adequacy_temporal`, `Theory.plwp_adequacy_safety`) and at a signature of HeapLang (`HeapLang.Sig.plwp_adequacy_temporal`, `HeapLang.Sig.plwp_adequacy_safety`) | §6 | `ProgramLogic/Adequacy/Temporal.lean`, `ProgramLogic/Adequacy/Safety.lean`, `ProgramLogic/Formula/Adequacy.lean`, `HeapLang/Sig/Adequacy.lean` |
| The case studies, with end-to-end liveness and safety theorems for the client programs | §2, §4.3, §5, §7 | `HeapLang/Lib/`, `HeapLang/Examples/` |
| The pure-step rule that burns no fuel of the counterexample | end of §6.2 | none: Lean states the limits of its logic as closed theorems (`LantanaTest/Limits/`), and states none for this rule |
| Nothing is admitted, and the results assume only Lean's standard axioms | — | [§7](#7-checking-the-results) |

## 2. Differences from the paper

The differences that PAPER.md describes hold for Lean as well, but for its trace specifications:
the weakest precondition replaces the fuel-burning triple, obligations form a forest without
carriers, and temporal formulas are propositions with guarantees `P ⊨ₜ[s] T`. In Lean:

- The triple is a statement at a signature `S` of HeapLang (`docs/interface.md`, §5), whose
  pre- and postcondition hold the bill of the thread, `thCarriers i D`: what a step pays for.
  ```
  l{{ thCarriers i D ∗ P }} e @ i ; E l{{ v, RET v; thCarriers i D' ∗ Q v }}
  ```
  It states the judgment `S.glwpAt G r g i E e Φ` at every knowledge `G`, at all hypotheses of
  coinduction `r g` and at every evaluation context of the token of the thread. The rules of the
  triple are laws of the judgment, entailments and model updates `|={E}=>m`, usable at any point
  of a proof (`mupd_glwp`, `glwp_mupd`).
- The obligation forest: parents are `Parent.thread i` and `Parent.obl k`, and
  `Par.kids p K` says that the children of `p` are `K`. A thread `i` also has its bill
  `thCarriers i D`, an upper bound of its children (creating a child under the thread adds it
  to the bill, a discharge leaves the bill to be brought down), and its running handle
  `thActive i`, by which it ends. The interface is `ProgramLogic/Obligations/Defs.lean`: its
  predicates are irreducible definitions over the model's (`Model.OPreds`), so that a user
  reasons with their rules alone. The rules are in the same directory: `Forest.lean` (the logical
  rules, allocation, moves and discharges), `Predicates.lean` (fuel and credits), `Witness.lean`
  (witness induction and fairness witnesses) and `ForestRules.lean` (the model updates in the
  shapes a proof uses).
- Temporal formulas `alwaysI`, `untilI`, `finallyI` are propositions over codes, at a level
  `s : Ordinal.{0}`, an index of its own, not a rank (`docs/interface.md`, §7); a guarantee
  `P ⊨ₜ[s] T` (`HeapLang.Sig.guar`, `guarAt` in general) concludes a trace property `T`,
  inferred by `GuarOfAt` and checked by `IntoGuarAt` instances, and adequacy concludes `T`
  (`ProgramLogic/Record.lean`, `ProgramLogic/GuaranteeRules.lean`, `ProofMode/Guarantee.lean`).
- Trace properties, no trace specifications: the entailment of trace properties `T ⊆ T'` is
  LTL on traces (`Temporal/TracePropRules.lean`), and it transports guarantees
  (`guarAt_weaken`).
- No step-indexing: the propositions are the package's, `iProp B GF` (`IProp.lean`,
  `no-step-index/`), with ranks and with no later modality and no later credits, so `£ α`,
  LC-SPEND and LÖB have no counterpart (`docs/program-logic.md`, §2.2; `docs/model.md`, §9). The
  masked update opens the invariants whose names are in its mask among the cells that its bound
  admits. The judgment is a greatest fixed point, and loops are proved by coinduction, with
  hypotheses of coinduction usable after a step (`glwp_cofix`, the tactic `lwp_cofix`).
- Stored tasks: the judgment of a signature fits at the rank of its bound and at no smaller rank,
  so it is not stored in a code, and stored code is a claim (`docs/program-logic.md`, §2.3). The
  hand-off and the task queue store a task as the code of the triple claims of its runs at the
  knowledge of the thread that runs it (`Task.knownRuns`, `Task.knownRunsCode`, `Task.isTask`,
  `Task.taskCode`), known from the first step of the task (`Task.knownRuns_intro`) or by
  coinduction (`Task.knownRuns_cofix`). The reentrant client of §7.3 puts its successor into the
  queue that stores it, and the runs of the task at every argument are known together by
  coinduction (`TaskQueueClient.decrReentrant_spec`), where the paper uses LÖB.

Lean adds what neither the paper nor the Rocq development has: crashed threads
(`docs/activity.md`), and fairness assumptions that a language declares, with fairness witnesses
by which a thread waits for a grant of its environment (`docs/fairness.md`).

Lean also departs from the Rocq development in its implementation ([`rocq.md`](rocq.md)): thread
ids as positions in the pool, events in the place of observations and no prophecies, a fixed
fair-scheduler bound and fuel type, and the cells of the model and of the trace layer at
components of the base, owned from their initial elements.

## 3. Predicates (Fig. 1, §3–§5)

| Paper | Lean | File |
|---|---|---|
| `{P}^G_i e {Q}^G'_E` (fuel-burning triple) | the triple of a signature of §2, a statement; in a proposition it is persistent, as the `□`-specifications of §3.4 | `HeapLang/Sig/Triple.lean`, `HeapLang/Sig/Notation.lean` |
| carrier superscripts / `carriers_i G` (Thm 1) | no carriers: `thCarriers i D`, the bill of thread `i`, an upper bound of its children `thKids i K`; every initial thread starts with `thActive i ∗ thKids i ∅ ∗ thCarriers i ∅` (`HeapLang.Sig.initRes`) | `ProgramLogic/Obligations/Defs.lean` |
| `Fuel^ℓ_G μ` | no carrier fuel: `Obl.fuel k ℓ μ` of each obligation `k` of the bill; for a set, `Obl.fuels K μ` | `ProgramLogic/Obligations/Defs.lean` |
| `obls^ℓ_g K` | `Par.kids p K` (`thKids i K` at a thread, `oblKids k K` at an obligation); below an obligation the layer bound is its witness layer (`Par.below`, `Par.le`) | `ProgramLogic/Obligations/Defs.lean` |
| `Φ until^k_q Ψ` | `untilI s N k q p p'` over the codes `p` and `p'`, with its persistent part `untilIPers`; guarantee `Level.guar_untilI`. A discharged until is `untilIDone k Q` (`Level.untilI_discharge_done`, or `untilIDone_init` for an until fulfilled at its allocation); guarantee `Level.guar_untilIDone` | `HeapLang/Sig/Temporal.lean`, `ProgramLogic/Formula/Temporal.lean`, `ProgramLogic/Formula/TemporalRules.lean`, `ProgramLogic/Temporal.lean` |
| `finally^k Φ` | `finallyI s N k q p'`, the until with left formula `True` | `ProgramLogic/Formula/Temporal.lean` |
| `obl∎ k` (discharged) | `Obl.discharged k` | `ProgramLogic/Obligations/Defs.lean` |
| `tr$^ℓ_k m` (transfer credit) | `Obl.fuel k ℓ m` (the only kind of fuel) | `ProgramLogic/Obligations/Defs.lean` |
| `wit^ℓ k` (witness) | `Wit.layer k ℓ` | `ProgramLogic/Obligations/Defs.lean` |
| `wit€ k` (witness credit, §4.1) | `Wit.cred k a` (`a : Fuel`, an ordinal amount; a step gives `Wit.cred k 1`) | `ProgramLogic/Obligations/Defs.lean` |
| `∎ i` (thread finished, Thm 1) | `Th.done i` | `ProgramLogic/Obligations/Defs.lean` |
| `always I` | `alwaysI s N p` over the code `p`, and `alwaysIAs s N p T`, registered with a chosen trace property `T`; guarantee `Level.guar_alwaysI` | `HeapLang/Sig/Temporal.lean`, `ProgramLogic/Formula/Temporal.lean`, `ProgramLogic/Formula/TemporalRules.lean` |
| `£ α` (transfinite later credits) | none: the logic has no later and no later credits ([§2](#2-differences-from-the-paper)) | — |
| `Measure` (with extension measure `∇`, §3.2) | inductive `Measure`; `∇` is `Measure.extend`; the interpretation into ordinals is `Measure.rep` | `Algebra/Measure.lean` |
| layers `ℓ` (ordinals) | `Layer := Ordinal.{0}`, from the `Ordinals` package of Iris-Lean (one copy of the ordinals) | `Prelude/Ordinal.lean` |

## 4. Rules (Figs. 3–6, §5)

| Paper rule | Lean | File |
|---|---|---|
| STEP-PURE, STEP-PURE-LC, STEP-PURE-WIT | `glwp_pure_step`, with no later credit, and `glwp_pure_step_simple`, which pays several steps at once; HeapLang's `HeapLang.glwp_pure_step`; the tactics `lwp_pure` and `lwp_pures` | `ProgramLogic/WeakestPre/PureSteps.lean`, `HeapLang/PrimitiveLaws.lean` |
| STEP-REF / STEP-STORE / STEP-LOAD | `HeapLang.glwp_alloc` / `HeapLang.glwp_store` / `HeapLang.glwp_load` | `HeapLang/PrimitiveLaws.lean` |
| FORK* | `HeapLang.glwp_fork` (the children `K ⊆ D` given to the new thread move with one unit of fuel each; the new thread starts with `thActive j ∗ thKids j K ∗ thCarriers j K`) | `HeapLang/PrimitiveLaws.lean` |
| EXIT | `glwp_value`; `Th.terminate` turns `thActive i` and `thKids i ∅` into `Th.done i`, which forked threads owe in their postcondition (`lwp.liftTerm`) | `ProgramLogic/WeakestPre/WeakestPre.lean`, `ProgramLogic/Obligations/Forest.lean`, `ProgramLogic/WeakestPre/Core.lean` |
| FINALLY-EXIT* | `HeapLang.Sig.terminate_finally` | `HeapLang/Sig/Adequacy.lean` |
| FINALLY-ALLOC* | `Level.finallyI_alloc` (or `Obl.new`, then `Level.finallyI_init`) | `ProgramLogic/Formula/TemporalRules.lean` |
| BIND | `glwp_bind` | `ProgramLogic/WeakestPre/WeakestPre.lean` |
| FRAME, UPD-ELIM | `glwp_wand`, `glwp_frame_left`; `fupd_glwp` / `glwp_fupd` / `mupd_glwp` / `glwp_mupd` | `ProgramLogic/WeakestPre/WeakestPre.lean` |
| CARRIER-ALLOC | no carriers: `Obl.new` creates an obligation below a parent | `ProgramLogic/Obligations/Forest.lean` |
| CARRIER-DELETE | no carriers: `Obl.discharge_leaf` discharges a childless obligation; its children can first move up for free (`Obl.move_up`; both: `Obl.discharge_lift_kids`) | `ProgramLogic/Obligations/Forest.lean`, `ProgramLogic/Obligations/ForestRules.lean` |
| FUELS-ADD / FUELS-UNION / FUELS-EMPTY | `Obl.fuel_add`, `Obl.fuels_union` / `Obl.fuels_diff`; FUELS-EMPTY is the empty big-op | `ProgramLogic/Obligations/Forest.lean`, `ProgramLogic/Obligations/Predicates.lean` |
| FUELS-LAYER | `Obl.fuel_extend` (and `Obl.fuel_extend_set`) | `ProgramLogic/Obligations/Forest.lean`, `ProgramLogic/Obligations/Predicates.lean` |
| ALWAYS-ALLOC / ALWAYS-ACC | `Level.alwaysI_alloc` / `Level.alwaysI_acc`, and the tactic `iinv`; guarantee `Level.guar_alwaysI` | `ProgramLogic/Formula/TemporalRules.lean`, `ProofMode/Temporal.lean` |
| LÖB | none; loops are proved by coinduction: `glwp_cofix` and the tactic `lwp_cofix`, with hypotheses of coinduction usable after a step | `ProgramLogic/WeakestPre/WeakestPre.lean`, `ProofMode/Cofix.lean` |
| LC-SPEND | none ([§2](#2-differences-from-the-paper)) | — |
| UNTIL-ALLOC | `Level.untilI_alloc` (or `Obl.new`, then `Level.untilI_init`) | `ProgramLogic/Formula/TemporalRules.lean` |
| UNTIL-ACC | `Level.untilI_acc` | `ProgramLogic/Formula/TemporalRules.lean` |
| UNTIL-DISCHARGE | `Level.untilI_discharge`, `Level.finallyI_discharge` (`Level.untilI_discharge_done` gives the done until) | `ProgramLogic/Formula/TemporalRules.lean` |
| UNTIL-DONE-FALSE | `Level.untilI_discharged_false` | `ProgramLogic/Formula/TemporalRules.lean` |
| UNTIL-SPLIT | `Level.untilI_frac_split`, `Level.untilI_frac_add` | `ProgramLogic/Formula/TemporalRules.lean` |
| WIT-IND | `Wit.layer_ind` | `ProgramLogic/Obligations/Witness.lean` |
| OBLS-OFFLOAD | `Obl.move` (an obligation moves with its subtree, burning one unit of its own fuel above the new parent's witness layer, `Par.below`); set versions `Obl.move_set` / `Obl.move_thread_set` / `Obl.move_obl_set` | `ProgramLogic/Obligations/Forest.lean`, `ProgramLogic/Obligations/ForestRules.lean` |

## 5. Traces, temporal properties and adequacy (§6, Fig. 7)

| Paper | Lean | File |
|---|---|---|
| `Cfg`, `TPool`, THREAD-STEP/THREAD-DONE, `Trace`, `Behavior` | `Cfg`, `ThreadPool` (a list; thread ids are positions), `ThreadStep` / `ThreadDone`, `Trace C` (traces of any configuration type; adequacy reads traces of `EventCfg Expr State Event`, a configuration with the events of the step that reached it), `isBehavior` over a thread system `ThreadSystem C`; no observations. Additionally `ThreadStuck`: a stuck thread stutters, so stuck executions are behaviors too. Traces carry no scheduled-thread label: a behavior is a run in which some thread takes a trace step (`TraceStep i`) at every position, and the adequacy proof chooses the schedule | `Temporal/Trace.lean`, `Temporal/ThreadSystem.lean`, `ProgramLogic/Configuration.lean` |
| temporal properties `Φ, Ψ` and `⟦·⟧_t` | trace properties `TrProp` with `□ₜ`, `Uₜ`, `◇ₜ`: Always is `TrProp.always`, Until is `TrProp.strongUntil`, Finally is `TrProp.eventually`; a guarantee concludes one, with no internal reading | `Temporal/Trace.lean`, `ProgramLogic/StateAtom.lean` (rules: `Temporal/TracePropRules.lean`, `ProgramLogic/StateAtom.lean`) |
| `Fair` (fair scheduling) | `fairScheduling`: the strong fairness `Fairness.Sched.strongFair` of every thread's scheduling action (enabled where the thread is active, granted at its trace step); equal to weak fairness where activity is convex, for a thread that stays crashed once crashed (`Cfg.sched_strongFair_iff_weakFair`) | `Temporal/Fairness/Scheduling.lean`, `ProgramLogic/Configuration.lean` |
| logical assertions `φ` and `⟦·⟧_l` | no syntax: temporal formulas are propositions; guarantee `P ⊨ₜ[s] T` at a level `s` (`HeapLang.Sig.guar`, and `guarAt β d s P T` under a bound `β` at a decoder `d`), inferred by `GuarOfAt` and checked by `IntoGuarAt` | `ProgramLogic/Record.lean`, `ProgramLogic/GuaranteeRules.lean`, `ProofMode/Guarantee.lean`, `HeapLang/Sig/Temporal.lean` |
| `lift` | `TrProp.canonAt β d s P`, the canonical trace property guaranteed by `P` at the level `s` (`guarAt_canon`), and at a signature `HeapLang.Sig.canon` of a code; the one inferred from the shape of `P` is the output of `GuarOfAt` (`TrProp.inferredAt`) | `ProgramLogic/GuaranteeRules.lean`, `HeapLang/Sig/Temporal.lean`, `ProofMode/Guarantee.lean` |
| `Label s e`, `ChooseNat`, atomic property `label_i "s" v` | `HeapLang.Exp.label`, `HeapLang.Exp.chooseNat`; atomic properties are state predicates `HeapLang.PointsToSat` / `HeapLang.ThreadExprSat`, read as `TrProp.state`; `l ↦{dq} v` and `threadExpr i C e` (`exits v @ i`) determine them through the state interpretation (`StateFact` instances, `HeapLang/TemporalLaws.lean`), so they guarantee them (`guarAt_stateFact`) | `HeapLang/Syntax.lean`, `HeapLang/Semantics.lean`, `ProgramLogic/GuaranteeRules.lean` |
| `lwp` | `glwp β d J r g i E e Φ`, with the call specification `J` and the hypotheses of coinduction `r g`, and `plwp` at the empty hypothesis; at a signature `HeapLang.Sig.lwp`, notation `LWP e @ i ; E {{ Φ }}`, with hypotheses of coinduction `LWP[r, g] e @ G ; i ; E {{ Φ }}`; one step `lwp.step` | `ProgramLogic/WeakestPre/WeakestPre.lean`, `ProgramLogic/WeakestPre/Core.lean`, `HeapLang/Sig/Basic.lean`, `HeapLang/Sig/Notation.lean` |
| obligation state `Ω`, witness state `W` | `Model.Obligations`, `Model.Witnesses`; the forest is kept by `Model.oforest` | `Model/Obligations/Obligation.lean`, `Model/Obligations/Witness.lean`, `Model/Ghost/OForest.lean` |
| model interpretation `M` | `Model.modelInterp` (with the forest invariant and the model history `Model.modelHistoryInterp`) | `Model/Update.lean`, `Model/Ghost/ModelHistory.lean` |
| model update modality | `Model.mupdBase`, the rounds against the model, and `mupdFancy`; the form the judgment takes is `mupd`, `\|={E}=>m` at a signature, and the rounds of a physical step are `Model.mprog` / `Model.mphys` | `Model/Update.lean`, `ProgramLogic/ModelUpdate/Defs.lean` |
| fair-scheduler invariant `H` | `Model.OWitInv` | `Model/Obligations/ModelRel.lean` |
| state interpretation `S` | the field `LProgramG.stateInterp` of the program parameters, for HeapLang `heapLangLProgramG` (the heap with the authority of the thread map), and `historyInterp` (its wrapper with the history, for the adequacy proof) | `HeapLang/State.lean`, `ProgramLogic/History.lean` |
| Theorem 1 (Adequacy) | `plwp_adequacy_temporal`: if, from the initial resources, the updates give the state interpretation, a resource `P` that guarantees `T` at a level `s` and, from `P`, the judgments of the threads, then every fair run from the initial configuration (`FairFrom`: a behavior, fairly scheduled, on which the declared fairness assumptions hold) satisfies `T`. At a theory `Theory.plwp_adequacy_temporal`, at a signature of HeapLang `HeapLang.Sig.plwp_adequacy_temporal`, with a form for one main thread (`HeapLang.Sig.plwp_adequacy_temporal_main`). Iris-style safety `plwp_adequacy_safety`: on the same runs no thread of the pool is ever stuck, and whenever the chosen thread is a value, its postcondition holds (`safetyIris`); `plwp_adequacy_temporal_safety` gives both | `ProgramLogic/Adequacy/Temporal.lean`, `ProgramLogic/Adequacy/Safety.lean`, `ProgramLogic/Formula/Adequacy.lean`, `HeapLang/Sig/Adequacy.lean` |

A guarantee turns its formula into a *record* (`record`) of what the formula holds at each
position, and before every step the proof of Theorem 1 certifies every registered entry, by
induction on the levels (`reg_check`, `sysStep_sysOf`, `ProgramLogic/TemporalRun.lean`;
`docs/adequacy.md`, §3).

## 6. Case studies (§2–§7)

The libraries are in `HeapLang/Lib/` and the client programs in `HeapLang/Examples/`.

| Paper | Lean | File |
|---|---|---|
| Flag module: `init`/`set`/`wait`; `isFlag`; `FlagObl`; SPEC-INIT/SPEC-SET/SPEC-WAIT | `init`/`set`/`wait`; `isFlag` (guarantee `Flag.guar_isFlag`, trace property `flagTrSpec`); `flagTk`; `init_spec` / `set_spec` / `wait_spec` | `HeapLang/Lib/Flag.lean` |
| `main` (§2) and its trace property | `main`, `main_spec`, end-to-end `main_adequacy` | `HeapLang/Examples/FlagFork.lean` |
| `nest` / `nondet` (§4.3); SPEC-NEST/SPEC-NONDET | `nest` / `nondet`; `Nondet.nest_spec` / `Nondet.nondet_spec` | `HeapLang/Examples/Nondet.lean` |
| Handoff: `send`/`receive`; `HandoffBuf`; `isHandoff`; `TaskSpec`; SPEC-SEND/SPEC-RECEIVE | `send`/`receive`; `handoffInv`; `isHandoff`; a task is the triple claims of its runs, `Task.knownRuns`, stored as the code `Task.knownRunsCode` ([§2](#2-differences-from-the-paper)); `send_spec` / `receive_spec` | `HeapLang/Lib/Handoff.lean`, `HeapLang/Lib/Task.lean` |
| `handoffMain` (§5.2); SPEC-HANDOFF-MAIN | `main`, `main_spec`, `adequacy` | `HeapLang/Examples/HandoffClient.lean` |
| Ticket lock (§7.1): `TLInv`; `TLObl`; SPEC-ACQUIRE/SPEC-RELEASE | `isFairLock`; `lockToken`; `init_spec` / `acquire_spec` / `release_spec` (and `delete_spec`) | `HeapLang/Lib/TicketLock/Invariant.lean`, `HeapLang/Lib/TicketLock/Specs.lean`, `HeapLang/Lib/TicketLock/Acquire.lean` |
| Queue (§7.2): `QInv`; SPEC-ENQUEUE/SPEC-DEQUEUE | `isQueue` (with `worker` for the primary); `init_spec` / `enqueue_spec` / `dequeue_spec` | `HeapLang/Lib/Queue/Invariant.lean`, `HeapLang/Lib/Queue/Specs.lean` |
| Task queue (§7.3): `TQInv`; SPEC-PUT-TASK/SPEC-WORKER | `isTaskQueue`; `init_spec` / `putTask_spec` / `runTask_spec` / `worker_spec` | `HeapLang/Lib/TaskQueue.lean` |
| Reentrant client `decr` / `clientMain` (§7.3); SPEC-DECR/SPEC-DECR-CLIENTMAIN | `decrReentrant` / `main`; `decrReentrant_spec` (the runs of the task at every argument, known together by coinduction) / `main_spec`; `adequacy` | `HeapLang/Examples/TaskQueueClient.lean` |

Each specification states its cost as `∃ μ : Measure, …`, the fuel it asks of each obligation
of the caller's bill. The measure is the witness that the proof chooses (for the ticket locks in
`HeapLang/Lib/TicketLock/Specs.lean`, `HeapLang/Lib/TicketLock/Acquire.lean` and
`HeapLang/Lib/TicketLock2/Specs.lean`, for the queue in `HeapLang/Lib/Queue/Specs.lean`); a client
is proved against the statement, whatever the measure is.

End-to-end theorems. Each client program of the paper has three, over all fair behaviors from
its initial configuration, each an application of a theorem at a signature to the closing
signature `heapSig`:

- `*_adequacy` applies `HeapLang.Sig.plwp_adequacy_temporal_main`: `FlagFork.main_adequacy`,
  `FlagClient.adequacy`, `HandoffClient.adequacy`, `TaskQueueClient.adequacy`, and beyond the
  paper `TicketLock2Client.ticketLockClient_adequacy` and `CertDischarge.adequacy`;
- `*_safety_adequacy` applies `HeapLang.Sig.plwp_adequacy_temporal_safety_main` (for example
  `FlagFork.main_safety_adequacy`);
- `*_liveness_safety` states both (for example `FlagFork.main_liveness_safety`).

The counterexample of §6.2 has no counterpart ([§1](#1-results)).

Beyond the paper:

- `LantanaTest.Limits.NonstrictMove.absurd`: moving an obligation below one of the same layer is
  unsound (`README.md`, "Limits").
- `TicketLock2.fairLock_starvationFree` and `TicketLock2Client.ticketLockClient_adequacy`: a
  starvation-free ticket lock, independent of `TicketLock`;
  `TicketLock2Contended.contendedClient_liveness_safety`: the same with a forked worker that
  contends for the lock.
- `TicketLockMono.aliveFairLock_starvationFree`: the lock of `TicketLock` whose invariant keeps
  `next` by the cell `TicketLockMono.monoCell` (a `TicketLock.NextCell`), so that its guarantee
  records that `next` never decreases, and a lock that cannot be deleted is starvation free.
- `CertDischarge.adequacy`: a discharge in the pre-step model update.
- `FlagStable.flagTrSpec_stays`: a flag that stays set. The clients of the flag are stated over
  any flag (`FlagSpec`, with the values `Flag.spec` and `FlagStable.spec`): `FlagClient`,
  `HandoffClient` and `TaskQueueClient` are proved once, and `FlagStableClient`,
  `HandoffFlagStableClient` and `TaskQueueFlagStableClient` are the same clients at the stable
  flag.
- `Coin.adequacy`: the flag client whose writer waits for a fair coin, under the coin's strong
  fairness, a fairness assumption of the closing signature (`docs/fairness.md`).
- `Callback.liveness_safety`: a callback stored in the cell that it reads, whose calls are known
  claims, returns `()`.

## 7. Checking the results

`scripts/check-all.sh` runs every check (`README.md`, "Build and check"). The build checks every
proof; `scripts/audit.sh` checks that no `sorry`, `admit`, `axiom` or `native_decide` occurs in
`Lantana/` and `LantanaTest/`; `scripts/Axioms.lean` checks that no declaration of `Lantana` or
`LantanaTest` depends on an axiom other than Lean's three standard axioms, `propext`,
`Classical.choice` and `Quot.sound`, and prints the axioms of the main theorems; with
`--package`, the package's checks (`no-step-index/scripts/check-all.sh`) check that it declares
no axiom and uses no `sorry`. To read a statement, open a file with the Lean language server, or
run, after `lake build`:

```
lake env lean --stdin <<'EOF2'
import Lantana
#check @Lantana.HeapLang.Sig.plwp_adequacy_temporal
#print axioms Lantana.HeapLang.Sig.plwp_adequacy_temporal
EOF2
```
