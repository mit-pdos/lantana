# Lantana-Lean and the Rocq development

Lantana-Lean began as a reimplementation of the Rocq development of Lantana,
[dongjaelee1/liveness](https://github.com/dongjaelee1/liveness) (branch `main`, commit
`08838e2`), and has diverged from it.  The two share the logic of the paper; they do not share
statements declaration by declaration, and no Lean declaration is tied to a Rocq name.  The
common reference is the paper: [`paper-correspondence.md`](paper-correspondence.md) gives the
Lean name of each of its items.  This document says what the two developments share (§1), what
only Lean has (§2), where the shared parts differ (§3), and where a correspondence of names can
still be found (§4).

## 1. What is shared

The logic of the paper: obligations in a forest with layers and ordinal fuel, witnesses and
their credits, the model update, the thread-local weakest precondition, guarantees and the
temporal formulas, the two adequacy theorems, HeapLang, and the case studies of the paper, in
the logic without step-indexing of §3.1.  By directory:

| Lean | Contents | Rocq |
|---|---|---|
| `Lantana/Prelude` | ids, parents, layers and fuel | `prelude/` |
| `Lantana/Temporal` | traces, trace properties and their rules, fair scheduling | the trace part of `program_logic/language.v`, `trace/trace_prop*.v`, `trace/fair_scheduling.v` |
| `Lantana/Algebra` | measures, ordered commutative monoids, the bank and bounded-credit cameras | `algebra/` |
| `Lantana/BaseLogic` | the fancy update, invariants, ghost state, the obligation model | `base_logic/` |
| `Lantana/ProgramLogic` | languages, the obligation-forest interface, `lWP` and the lifting lemmas | `program_logic/` |
| `Lantana/Trace` | guarantees, temporal formulas, adequacy | `trace/` |
| `Lantana/HeapLang` | the language, its laws and tactics | `lantana_heap_lang/` |
| `Lantana/HeapLang/Examples` | the case studies | `lantana_heap_lang/examples/` |

The case studies of `Lantana/HeapLang/Examples/` are the programs of the Rocq development, with
end-to-end theorems of the same shape, but for those that only Lean has (§2).

## 2. What only Lean has

- A language-independent temporal layer (`docs/temporal.md`): traces of any configuration
  type, thread systems, the attempt–grant theory of fairness, fair scheduling as the strong
  fairness of each thread's scheduling action, and the fair-labelling theorem.  Traces carry no
  thread label; the adequacy proof chooses the schedule.
- Crashed threads (`docs/activity.md`): a language declares them, the model has a crash
  map, the node of a thread is in three pieces (children, bill, running handle), and a step
  that crashes a thread hands its node in.
- Declared fairness assumptions and fairness witnesses (`docs/fairness.md`).
- Rules that discharge a set or a forest of obligations in one step (`docs/adequacy.md`,
  §4).
- Iris-Lean's language classes, used directly, with declared evaluation contexts
  (`docs/program-logic.md`, §2.1).
- Call specifications, by which a library is client code's interface, and claims, by which
  stored code holds the handle of its store (`docs/program-logic.md`, §2.4 and §2.5).
- Two more developments on the logic: ToyMach, a machine whose threads crash together when the
  power is cut (`Lantana/ToyMach/`, `docs/toymach.md`), and the budget framework, whose
  specifications name no measure (`Lantana/Budget/`, `docs/budget.md`).
- The case studies of `Lantana/Examples/`: the two foundations apart and together, a language
  whose steps emit events, a worker that crashes and a group of workers that crash together.
  Among those of HeapLang: `Coin.lean` (a fair coin); `FlagSpec.lean`, a flag as its clients use
  it, over which the clients are proved once; `TaskClaims.lean`, stored tasks as known claims,
  and the other routes of the reentrant client (`QueueEnvelope.lean`, `QueueClaims.lean`,
  `QueueClient.lean`, `QueueClaimsClient.lean`, `QueueProviders.lean`); `TicketLock2Iface.lean`,
  the starvation-free lock as call specifications, with its two clients.

## 3. Where the shared parts differ

### 3.1 Design

- No step-indexing.  The propositions are predicates on a tower of resource worlds indexed by
  ranks (`no-step-index/`, `Lantana/BaseLogic/Ranks/World.lean`), with no later modality and no
  later credits, where Rocq's are Transfinite Iris's step-indexed propositions with later
  credits.  The library is stated over an interface of which the tower is a model
  (`docs/interface.md`, §1), and a development works at one world of the tower
  (`docs/interface.md`, §4).  An invariant has the rank of its body and its handle is one rank
  above (`HasRank.inv`), and the fancy update may open every invariant.  `lWP` is a greatest
  fixpoint, and loops are proved by coinduction with hypotheses usable after a step
  (`lwp_coind`), where Rocq proves them by Löb induction with the later credit of a step
  (`docs/program-logic.md`, §2).
- Stored tasks.  Rocq stores the weakest precondition of a task in an invariant.  The handoff
  stores the runs of the task's judgment as claims known at the task rank (`Task.isKnownTask`,
  `HeapLang/Examples/TaskClaims.lean`; `docs/program-logic.md`, §2.5), which have that rank
  whatever the judgment opens or registers.  The task queue stores the floor of the judgment at
  the task rank, in a family of judgments (`Task.isTask`, `HeapLang/Examples/Task.lean`;
  `docs/program-logic.md`, §2.3), and its tasks are client code against the call specification
  of its `putTask` (`docs/program-logic.md`, §2.4).
- One language per world: languages are Iris-Lean's (`Language Expr State Event Val`, at
  `Type`), with the evaluation contexts of `lWP` an Iris-Lean `EvContext Expr Ectx`, and the
  temporal ghost state determines the language; thread ids are list positions and pools are
  `List Expr`, so forked threads get fresh ids by construction; the observations of a step are
  its events, which the runs carry (`EventCfg`; `docs/program-logic.md`, §1), and there are no
  prophecies.
- Evaluation contexts are declared: a step of `lWP` quantifies over the contexts `K : Ectx`
  of the `EvContext` that the language declares, as a Rocq language carries its type of
  contexts (`ctx`, `LanguageCtxMixin`).  Every language has one to declare (`Ectx := Unit` for a
  language without contexts), so the logic does not need an `EctxLanguage`.
- The obligation model keeps the rules of the paper but not Rocq's ghost layout (§3.3).  The
  interface `ProgramLogic/OblForest.lean` seals the model: its predicates are irreducible
  definitions, unfolded only in that file.  Rocq states the interface as a class with an
  instance by the model.
- Fixed concrete choices: the fair-scheduler bound `η a := ω ×ⱼ a +ₕ ω` (`fairMeasureUb`) and
  fuel `Ordinal.{1}` instead of classes; layers and fuel come from one copy of the ordinals, where
  Rocq needs two; fairness counters are an explicit sequence instead of a coinductive
  predicate, read under a schedule the adequacy proof chooses; `always` reads a single formula
  and safety is derived from the generalised single step `run_step`.
- Allocation exposes ghost names: allocation lemmas return records of names from which the
  instances are rebuilt inside the derivation (`adequacy_alloc_names`, which every adequacy
  theorem uses through `AdequacyPremise.run`).
- Guarantee inference is split into inference (`GuarOfAt`, an output parameter) and checking
  (`IntoGuarAt`) by instance search, at the level of the goal; existentials are ghost or
  trace-visible by their type.
- Axioms: the results depend only on `propext`, `Classical.choice` and `Quot.sound`; the
  Rocq development lists seven axioms of Rocq's standard library.

### 3.2 Algebra and pure definitions

- Ordered commutative monoids.  Rocq's `OCM.t` is a total preorder whose monoid laws hold up
  to the preorder, and its modules `quotient` and `partition` quotient it to get Leibniz
  equality for the cameras.  Here the order is linear with Leibniz equality and the laws hold
  for `=`, so the cameras are defined on the carrier: `quotient.join` and `quotient.meet` are
  `max` and `min`; a bound of `BCred` is `Option α` with `none` as the top, where Rocq has a
  down-closed set of which only principal ones and the top are built; the bank's carrier is the
  monoid itself.
- `AuthMra`.  Rocq's class `auth_mra_class` is the side conditions `Std.Refl`, `Trans` and
  `Antisymmetric (· = ·)` of each lemma, and `lex_R EA RA RB` is `AuthMra.Lex` with
  `EA := Eq`.
- Lists of sets.  Rocq defines disjointness by lookups, which is the lemma
  `disjointList_iff_lookup` here; its lemmas about lists updated at an index are not
  reimplemented.
- Measures.  The encoding unfolds by `WellFounded.fix_eq`, which makes Rocq's
  proof-irrelevance lemmas unnecessary.
- Finite maps.  Rocq states the pointwise relations on maps once for obligations and once
  for witnesses, and transfers big conjunctions along them by an induction in each proof; here
  they are stated once (`Prelude/NatMap.lean`), with one transfer lemma
  (`bigSepM_mapForall2`, `BaseLogic/BigOp.lean`).
- The forest.  Rocq defines the subtree of an obligation by iteration; here it is the
  obligation with those that reach it by the transitive closure of the child relation
  (`Forest.subtree`).
- Two lemmas are more general: `Witnesses.noDischarge_insert_mono` has no freshness
  hypothesis, and `Witnesses.stayOrStep_discharge_mono` does not ask that `k` be assigned.

### 3.3 The obligation model

- Ghost layout.  Rocq keeps owner ghost state, a boolean state flag (with a third branch of
  the obligation invariant that its predicates set to `False`), reservation maps for the
  ordinal-valued cells and, per thread, maps of owned obligations, sets of obligations and pool
  membership tokens (`othread`).  Here the
  owner is read from the obligation map `Ω`, the owned obligations are the pure `Forest.owned`,
  the thread statuses are a ghost map inside `oforest`, and the threads of the pool are
  `i < tc`.  The forest nodes carry no owner and no per-thread token, and `oforest_step` does
  not hand out and take back the running status and the obligations of the thread.  Rocq's
  owner tokens forced a progress round to keep the owners; here nothing does, so the round says
  so (`osat_progress_owner`) and `oforest_step` closes only after such a round.  Ordinal-valued
  cells live under per-obligation ghost names, since Iris-Lean's ghost maps store `Type`-valued
  data only.  Rocq's lookups and discharge in the obligation state (`osat_lookup_*`,
  `osat_discharge`) also take the element token of the obligation and its owner, and its
  monotonicity of a witness's bound (`witG_bound_mon`) is under an update.
- Children.  Rocq's children map `Kids` is defined from `Par` here (`Forest.kids`), so its
  conditions `fwf_kids_dom` and `fwf_par_kids` hold by definition.
- The thread's predicates.  In Rocq the children predicate of a thread also holds half of
  its running status and is what a step pays for.  Here these are the children, the running
  handle and the bill (`docs/model.md`, §2).
- The view.  Rocq's rounds take the pool `Θ`; here they take a thread count and the crash
  map (`docs/model.md`, §4), and the progress round takes the moves of the declared fairness
  assumptions.
- Moves.  In Rocq `oforest_move_same` takes a piece `π` with
  `obl_fuel_of Ω q < π ≤ obl_fuel_of Ω k`; here it takes the forest's condition
  `Ω.fuelOf q < Ω.fuelOf k` and a `OForest.oblPiece`.
- One layer in `Obl.fuel_eq_of_rep`.  Rocq's `oblP_fuel_proper` takes two layers and
  `ℓ1 == ℓ2`; `Obl.fuel_eq_of_rep` takes one layer.  Without the equality it would be unsound:
  `rep ℓ 1 = rep ℓ' 1`, while the model fuels differ by the `▽` of the encoding, and
  `Obl.fuel_extend` with `Obl.fuel_add` would duplicate fuel.
- Finite maps and sets.  The union of `OblMap = Std.ExtTreeMap` takes the values of its
  right argument, so Rocq's `G ∪ F` is `F ∪ G` here (`Wit.fuels_union`,
  `embedFuels_add_map`).  Rocq's `{[k]} ∪ K` and `K ∖ {[k]}` are `K.insert k` and `K.erase k`;
  sets moved at once use `∪` and `\`.
- Except-0.  The logic has no later, so the model update has no `◇` to absorb; Rocq's
  requires `IsExcept0 P`.
- The layer of collected fuels.  Rocq's `wit_fuels_witP_layer` gives the layer under an
  update, `wit_fuels k ℓ α F ==∗ witP_layer k ℓ`, which consumes the package.  `Wit.fuels_layer`
  has no update: the layer is persistent, so the package of collected fuels is kept.

### 3.4 The program logic and HeapLang

- The step of `lWP` passes the crash map and the moves of the declared fairness assumptions to
  the rounds, and the lifting lemmas ask that a step keep the crashed threads and say what it
  grants (`docs/program-logic.md`, §2 and §3; `docs/fairness.md`, §4).
- `lWP` has no `Proper` or `NonExpansive` instance; Rocq's `sfmupd` is `mupd`.
- The pure lifting lemmas take the safety condition as `Stuckness.PureSafe`, which Rocq writes
  inline.
- HeapLang's language instance has as fields what Rocq states as separate lemmas and packages
  into `heap_lang_mixin`; `atomic_of_baseStep_ofVal` is a theorem where Rocq has a
  `Hint Extern`; a freed location is `l ↦{q} none`, Rocq's `freed l q`.
- `chooseNat` has a rule for a thread with no fair choice and rules for a fair choice
  (`docs/fairness.md`, §4).
- The state interpretation has no auxiliary part (Rocq's `state_interp_aux`): HeapLang keeps a
  ghost map of the threads' expressions.
- HeapLang's syntax and semantics are a fork of Iris-Lean's.  Countability of the syntax is
  proved directly, where Rocq goes through `gen_tree`; the fresh location is computed from the
  list of the heap's keys, where Rocq folds over a set of locations.
- The step tactics find the redex and its context by instance search (`PureExecCtx`, `InCtx`),
  where Rocq uses `reshape_expr`; `lwp_expr_simp` is Rocq's `lwp_expr_simpl`.

### 3.5 Guarantees and adequacy

- Traces carry no thread label: the adequacy proof chooses the schedule, and the fairness
  counters are an explicit sequence read under it.  So `Cfg.NotStuck` is about every thread of
  the pool, where Rocq's `not_stuck` is about the scheduled thread, and safety holds for every
  thread of the pool, which is stronger.
- The theorems assume that the declared fairness assumptions hold, beside fair scheduling, and
  a thread is active when it is in the pool, not finished and not crashed.
- `run_step` also gives the pure facts of the step that safety needs, so safety is an
  induction on the number of steps over it (`threadsRun_safety`), not a second copy of the
  simulation.
- `safetyIris` is an always of one formula: Rocq's second formula is only used with `True`.
- Guarantees conclude trace properties: the logic has no trace specification, the internal,
  step-indexed reading of Rocq's `trSpec`.  A guarantee is at a level, in the tower the rank of
  its proposition, and the one-step property is proved by induction on the levels of the
  registered formulas (`docs/adequacy.md`, §3).
- The postconditions are a function of the thread id.  Where Rocq requires the postcondition of
  `j` to be given (`Ψs !! j = Some Q`), `lwp_adequacy_safety` takes `j < tp.length`; a thread
  forked later gets `forkPost`, about which nothing is assumed.
- `untilIGuar_discharge` gives the left formula `P` out with the discharge.  Rocq's
  `untilI_guar_discharge_lc` gives only `Q`, and the `P` that the until held is lost.
- The trace property that a proposition guarantees is found by instance search (`GuarOfAt`),
  where Rocq has the tactics `trSpec_of` and `tr_of`; the instances that Rocq gives priority 5
  are `priority := high`.

### 3.6 The case studies

- Thread ids are positions in the pool, so Rocq's threads `i`, `j` are `0`, `1`.
- Inductions.  Where Rocq uses Löb induction on a whole statement or `iInduction` on an
  ordinal, the Lean proofs use the rules of the logic: `Wit.fuels_ind`, `embedFuels`, the
  witness-layer induction, or an induction on a layer (`Nondet.nest_spec`); a loop is proved by
  coinduction (`lwp_coind`).  The spin loop of `TicketLock2` is a separate lemma.
- Forks.  Rocq forks with `lwp_fork_step` and creates the inbox of the forked thread in
  that thread (`HandoffClient`, `TaskQueue`); here the inbox is created below the main thread
  just before the fork and moved by `lwp_fork`.
- Constants.  The numbers of steps and the fuel constants of the specs differ.  Rocq's
  `ℓ ⊕ 1` and `ℓ ⊕ 2` are `ℓ.succ` and `ℓ.succ.succ`.  Rocq's large layer `ℵ` (`ord.large`) of
  `TicketLock2` has no counterpart among the layers `Ordinal.{0}`: `aleph := succ ω` is used,
  as the proof only needs a layer above `ω`.
- Maps.  The domain conditions of the ticket maps are stated with `get?`, where Rocq uses
  `dom`, and the big conjunctions range over the map, where Rocq's range over its domain.
- Guarantees.  Rocq writes the guarantees of the ticket lock with a `trSpec_true` for each
  ghost conjunct, to match its inference syntactically; here the ghost conjuncts are dropped.
- The unsoundness examples.  `NonstrictMove` assumes its rule over the closed world `ExGF`
  only, where Rocq assumes it over every `Σ` with `heapGS Σ`, which makes the Lean theorem
  stronger.  `Paradox` states its rule as the class `LwpNoLc`, has two mono-nat ghost names
  where Rocq has one map camera with fresh keys, and proves no theorem from the rule: its loop
  by the rule would need the coinduction hypothesis after a step whose continuation is a plain
  `lWP`.
- Stored tasks.  The tasks of `Handoff` are stored as claims known at the task rank `rt`
  (§3.1).  The tasks of `TaskQueue` are client code against the specification of
  `putTask`, whose precondition does not hold the queue's handle.  The reentrant task of
  `TaskQueueClient` (and of its variant over the stable flag) is client code by coinduction
  (`decrReentrant_putSpec`), where Rocq strips the later of the induction hypothesis with a later
  credit carried by the task's resource.
- Smaller points.  `Queue.dequeueRes` names what Rocq writes as a `match` in a
  postcondition; Rocq's `R_queue` has two unused existentials.  `taskQueueClient_flag_stays`
  exists only in Lean.

### 3.7 Names

Lean names follow Iris-Lean's conventions (`docs/naming.md`), not Rocq's: definitions are
lowerCamelCase, types and Prop-valued definitions UpperCamelCase, and lemmas snake_case over the
Lean names.  Rocq's families of predicates become namespaces, and a case study's names are in
`Lantana.HeapLang.Examples.<File>`, without Rocq's module prefix.  The regular patterns:

| Rocq | Lean |
|---|---|
| `oblP_*`, `witP_*`, `thP_*`, `parP_*` | `Obl.*`, `Wit.*`, `Th.*`, `Par.*` |
| `oblP_fuel` | `Obl.fuel` |
| `thP_kids i K`, `oblP_kids k K` | the notations `thKids i K`, `oblKids k K` |
| `oid`, `oids` | `OblId`, `OblIds` |
| `untilI_done` | `untilIDone` |
| `obl_step` | `Model.Obligation.Step` |
| `guar_untilI_done` | `guarAt_untilIDone` |
| `tr_*`, `tr_exist` | `TrProp.*`, `TrProp.exists` |
| `trSpec_*`, `trI_*` | none (§3.5) |
| `Flag_set_spec` | `HeapLang.Examples.Flag.set_spec` |
| `flag_client_adequacy` | `HeapLang.Examples.FlagClient.adequacy` |

## 4. A correspondence of names

Commit `6b89584` of this repository is the last one that relates declarations to Rocq names.
There each Lean declaration that reimplements a Rocq declaration carries
`@[lantana_alias rocqName]`, `#check RocqLantana.rocqName` finds it, Rocq declarations that are
not reimplemented are recorded with a reason, and `6b89584:docs/rocq-correspondence.md` lists both
(2196 Rocq names related, 596 recorded as not reimplemented).  That record is of names: it does
not say that a statement is the Rocq one, and many are not.
