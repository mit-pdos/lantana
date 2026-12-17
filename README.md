# Lantana in Lean

A Lean 4 reimplementation of *Lantana*, a concurrent separation logic for liveness
("Decoupling Liveness Obligations from Threads in the Lantana Concurrent Separation Logic",
POPL 2027), in a separation logic without step-indexing and without a later modality. The
logic is stated over an interface (`Lantana/BaseLogic/Logic.lean`): a type `PROP` of
propositions with ghost state, a registry of invariants whose contents are labels read by the
decoder of a development, and soundness of the fancy update. It has two models, both from the
package `NoStepIndex` in `no-step-index/`
(see [`no-step-index/README.md`](no-step-index/README.md)): the tower of resource worlds indexed
by ranks, which stores propositions at their ranks, and a flat world with no rank. Like the
package, Lantana keeps two foundations apart, stratification by ranks and consistent knowledge
(`docs/history/lantana/port-without-step-indexing.md`, §9).
[`docs/paper-correspondence.md`](docs/paper-correspondence.md) gives the Lean name of each item of
the paper.

- Lean `v4.34.1`; depends on the `Iris/` package of
  [dongjaelee1/iris-lean](https://github.com/dongjaelee1/iris-lean), branch `transfinite`
  (step index `Iris.SI := Ordinal.{3}`), for its resource algebras, the `BI` interface and the
  proof mode, none of its step-indexed models, and through it on its `Ordinals` package.  The
  library `NoStepIndex` is in the same package.
- Lantana-Lean began as a reimplementation of the Rocq development of Lantana,
  [dongjaelee1/liveness](https://github.com/dongjaelee1/liveness) (branch `main`, commit
  `08838e2`), and has diverged from it: the two share the logic of the paper, not their
  statements. [`docs/rocq.md`](docs/rocq.md) says what is shared and what differs.
- The development is free of `sorry`, `admit` and `axiom`; its theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`.

## Build and check

    scripts/check-all.sh [threads]

runs every check of the repository on the tree, in this order, and stops at the first that
fails (`threads` sets `LEAN_NUM_THREADS`, by default 8):

1. `lake build --wfail Lantana NoStepIndex LantanaTest`: the library, the package and the tests
   (`LantanaTest/`: unit tests, closed-world instances, the tests of the two foundations), with
   warnings, Iris-Lean's linters among them, as errors;
2. `scripts/audit.sh`: no `sorry`, `admit`, `axiom` or `native_decide`, no disabled kernel check
   and no unlimited heartbeats in `Lantana/`, `LantanaTest/` and the package;
3. `scripts/check-imports.sh`: the layering, NoStepIndex < Init < Prelude < Temporal < Algebra <
   BaseLogic < ProgramLogic < Trace < Budget.Core, then the languages HeapLang and ToyMach; no
   module imports a later layer or the other language;
4. `scripts/check-foundations.py --strict`: the two foundations, by directory (`Ranks/`,
   `Knowledge/`, `Combined/` and the common part; see "Layout");
5. `scripts/check-surface.py`: a development at one world states and proves at that world (see
   "Writing a development at one world");
6. `lake env lean no-step-index/scripts/Axioms.lean`: the axioms of the package's theorems;
7. `lake env lean --run scripts/Axioms.lean`: no declaration of `Lantana` or `LantanaTest` is an
   axiom, uses `sorry`, or depends on an axiom other than `propext`, `Classical.choice` and
   `Quot.sound`; it prints the axioms of the main theorems;
8. the main theorems: the list `mainTheorems` of `scripts/Axioms.lean` is that of "Main
   theorems";
9. `scripts/naming/lint.sh`: the naming conventions of `docs/naming.md`.

The other tools under `scripts/`:

- `scripts/check-citations.py`: the paths, Lean names and sections that `README.md`, the
  documents of `docs/` and the comments cite exist; `scripts/citations-allow.txt` lists the
  words it does not read as names. It is not a step of `scripts/check-all.sh`.
- `scripts/gen-guide.py` writes the file map `docs/review-guide.md`; `scripts/check-guide.py`
  checks that the map lists every Lean file of `Lantana/` and `LantanaTest/` once, with its
  length.
- `scripts/profile.py`: the elaboration time of each module of the library and of the package,
  with the totals per layer, the critical path and the slowest declarations.
- `scripts/naming/`: the naming lint (`lint.sh`, `lint.py`, `Dump.lean`) and the tools for
  renaming (`rename.py`, `captures.py`); `docs/naming.md` describes them.
- `scripts/no-step-index/`: `modulize.py` makes the files of `no-step-index/` Lean modules and
  `fix-style.py` makes the mechanical changes that the root's style linters ask of them, both
  after a merge of the package's branch.
- `scripts/layers.py`: the layers of `scripts/check-imports.sh`, for `gen-guide.py` and
  `profile.py`.

## The logic

A liveness obligation is a resource that must eventually be discharged. Obligations form a
forest: every live obligation has a parent, which is a thread or another obligation. Each step of
a thread burns a unit of fuel of every obligation in its tree, and fuel is an ordinal measure, so
on a fair behavior no obligation stays assigned forever. Temporal formulas are tied to
obligations: `untilI N k q P Q` says that `P` holds until `Q`, and `Q` comes because `k` must be
discharged. Lean names are in the namespace `Lantana`, and files in `Lantana/`.

| Concept | Lean | File |
|---|---|---|
| The logic as an interface, with no later modality: propositions with ghost state and a basic update, a registry of invariants with `CoPset` masks, the decoder of a development, which reads the labels of the registry, and the soundness of the fancy update; the fancy update; invariants, whose content is stored under a label | `PROP`, `LogicG PROP G Nm K`, `DecGS PROP K`, `Stored P c`, `SoundG PROP`, `\|={E₁,E₂}=> P`, `inv N P`, `invL N c` | `Lantana/BaseLogic/Logic.lean`, `Lantana/BaseLogic/FUpd.lean`, `Lantana/BaseLogic/Invariants.lean` |
| The tower of resource worlds indexed by ranks, a model of the interface: propositions of a world signature, whose ranks are the ordinals, the decoder of its labels, among which a native label for every proposition, the ranks of propositions, invariants whose content is stored at its rank (the handle is one rank above), and the floor of a proposition at a rank, which is how code is stored in an invariant | `IProp GF`, `WorldSig`, `InvGS GF`, `HasRank P r`, `IPropAt GF r`, `Stored.native`, `floor s P` | `Lantana/BaseLogic/Ranks/IProp.lean`, `Lantana/BaseLogic/Ranks/Floor.lean`, `Lantana/BaseLogic/Ranks/Logic.lean`, `Lantana/BaseLogic/Ranks/Mask/FUpd.lean`, `Lantana/BaseLogic/Ranks/Mask/Invariants.lean`, `no-step-index/` |
| Thread-local weakest precondition, a greatest fixpoint; loops are proved by coinduction, with coinduction hypotheses usable after a step; one step is a model update, the physical step with its progress update, and a model update | `lWP e @ s; i; E {{ Φ }}` (`Lwp.lwp`), against a call specification `J` and with coinduction hypotheses `lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`, coinduction `lwp_cofix` and the tactic `lwp_coind`, texan triples `l{{{ P }}} e @ i; E l{{{ v, RET v; Q }}}`, one step `lwp.step` | `Lantana/ProgramLogic/WeakestPre.lean`, `Lantana/ProgramLogic/Coind.lean`, `Lantana/ProgramLogic/Notation.lean` |
| Libraries as call specifications: a step of `lWP[J]` may be a call of `J`, given by its specification; client code, the call of an operation given by a triple, and the closing of a specification by its implementation | `lwp.CallSpec_gen`, `lwp.CallSpec_gen.triples`, `lwp.client s J`, `lwp_call`, `lwp.CallSpec_gen.lwp_call_triples`; `lwp.CallSpec_gen.Implemented`, `lwp.CallSpec_gen.ImplementedBy`, `lwp.CallSpec_gen.lwp_close_guarded` | `Lantana/ProgramLogic/CallSpec.lean`, `Lantana/ProgramLogic/Call.lean`, `Lantana/ProgramLogic/Closing.lean` |
| Claims about code: a judgment kept in an invariant that may use that invariant, as the knowledge of a family of claims; at a rank, the claims stored below a floor; the claims of a world, declared once; the claims of a world whose labels are formulas | `lwp.Claims`, `lwp.Claims.valid`, `lwp.Claims.known`, `lwp.Claims.known_lwp`; `lwp.Claims.validAt`, `lwp.Claims.knownAt`; `lwp.WorldClaims`; `WorldSig.formulas`, `Formula.worldClaims` | `Lantana/ProgramLogic/Knowledge/Claims.lean`, `Lantana/ProgramLogic/Combined/Claims.lean`, `Lantana/ProgramLogic/Combined/WorldClaims.lean`, `Lantana/ProgramLogic/Combined/Formula.lean` |
| The obligation predicates and their rules, as a sealed interface that the program logic uses | obligations `Obl.*`, witnesses `Wit.*`, threads `Th.*`, the children `Par.kids p K` of a parent `p` (`thKids i K`, `oblKids k K`), the bill `thCarriers i B` that a step of thread `i` pays for, its running handle `thActive i` | `Lantana/ProgramLogic/OblForest.lean`, `Lantana/ProgramLogic/OblForestRules.lean` |
| The model update, which changes obligations and witnesses | `\|={E₁,E₂}=>m P` (`mupd`) | `Lantana/ProgramLogic/OblForest.lean` |
| The model of the interface | `Model.OPreds`, over the obligation model (`ModelGS_gen`) | `Lantana/BaseLogic/Model/OPreds.lean` |
| Declared fairness assumptions, and fairness witnesses with which a thread waits for a grant of its environment | `Fairness.Assumptions`, `Fair.count f e`, `Fair.granted f e`, `Fair.wit k f e`, `Fair.wit_alloc`, `step_progress`; in HeapLang `FairChoices`, `lwp_chooseNat_fair` | `Lantana/ProgramLogic/Fairness.lean`, `Lantana/ProgramLogic/OblForest.lean`, `Lantana/BaseLogic/Model/OFair.lean`, `Lantana/HeapLang/Fairness.lean` |
| Trace properties, with LTL on traces; the attempt–grant theory of fairness over them, and fair scheduling as the strong fairness of each thread's scheduling action | `TrProp`, `□ₜ` `◇ₜ` `○ₜ` `Uₜ`, entailment `R ⊆ S`; `Fairness.Action.strongFair`, `Fairness.Sched.strongFair`, `fairScheduling` | `Lantana/Temporal/Trace.lean`, `Lantana/Temporal/TracePropRules.lean`, `Lantana/Temporal/Fairness/` (fair scheduling in `Lantana/Temporal/Fairness/Scheduling.lean`) |
| Guarantees: whenever `P` holds, the rest of the execution satisfies the trace property `G`; the evidence is ordered by levels (`Level`), which restrict no resource | `P ⊨ₜ[s] G` (`guarAt s P G`, at the level `s`), inferred by `GuarOfAt` and checked by `IntoGuarAt`; in the tower `P ⊨ₜ G` (`guar P G`, at the rank of `P`) | `Lantana/Prelude/Level.lean`, `Lantana/Trace/Guarantee.lean`, `Lantana/Trace/GuaranteeRules.lean`, `Lantana/Trace/GuaranteeInfer.lean`, `Lantana/Trace/Ranks/Guarantee.lean` |
| Temporal formulas, which are propositions with guarantees: at an explicit level, and in the tower at the rank of their content | `alwaysIGuarAt s N P G`, `untilIGuar s N k q P Q G₁ G₂`; `alwaysI N P`, `untilI N k q P Q`, `finallyI N k q Q` | `Lantana/Trace/TemporalFormula.lean`, `Lantana/Trace/TemporalFormulaRules.lean`, `Lantana/Trace/Ranks/TemporalFormula.lean`, `Lantana/Trace/Ranks/TemporalFormulaRules.lean` |
| Adequacy, in any model of the interface (each theorem also with the decoder chosen after the ghost names are allocated), in the tower, and at a world | `lwp_adequacy_temporal_at`, `lwp_adequacy_safety_gen`, `lwp_adequacy_safety_dec_late_gen`, …; `lwp_adequacy_temporal`, `lwp_adequacy_temporal_dec_late`; `lwp_adequacy_safety (GF := W)`, `lwp_adequacy_safety_dec_late (GF := W)` | `Lantana/Trace/Adequacy/Temporal.lean`, `Lantana/Trace/Adequacy/Safety.lean`, `Lantana/Trace/Ranks/Adequacy/Temporal.lean`, `Lantana/Trace/Ranks/AtWorld.lean` |
| The classes at a world: each class of the library that a user names, at one world `GF`, the form at the world of a general class `X_gen` | `HeapGS GF`, `ModelGS Idx GF`, `GhostVarG GF A`, `LantanaGS Expr State Event Val GF`, …; over the interface `HeapGS_gen`, `ModelGS_gen`, … | the modules `AtWorld.lean` of `Lantana/BaseLogic/Ranks/`, `Lantana/ProgramLogic/Ranks/`, `Lantana/Trace/Ranks/`, `Lantana/HeapLang/Ranks/`, `Lantana/ToyMach/Ranks/` |
| HeapLang: the language, its `lWP` laws, and points-to and thread termination as trace atoms | `HeapLang.lwp_load`, `HeapLang.lwp_store`, `HeapLang.lwp_fork`, …; `l ↦ some v`, `exits v @ i` | `Lantana/HeapLang/PrimitiveLaws.lean`, `Lantana/HeapLang/TemporalLaws.lean` |

The two adequacy theorems:

- `lwp_adequacy_temporal_at`: in any model of the interface with `SoundG PROP`, if the initial
  threads have `lWP`s and a resource `P` guarantees a trace property `G` at some level `s`
  (`P ⊨ₜ[s] G`), then every behavior with fair scheduling from the initial configuration (a run
  records, at each position, the configuration and the events of the step into it;
  `fairScheduling`: the strong fairness of each thread's scheduling action, enabled where the
  thread is active and granted at its step; traces carry no scheduled-thread label, the adequacy
  proof chooses the schedule) and on which the declared fairness assumptions hold satisfies `G`.
  A thread is active when it is in the pool, not finished and not crashed; a language declares
  its crashed threads (`Crash`, see `docs/activity.md`), and HeapLang has none.  A language
  instance declares its fairness assumptions (`Fairness.Assumptions`, see `docs/fairness.md`);
  with none declared, the hypothesis is trivial. In the tower, `lwp_adequacy_temporal` takes a
  resource of some rank with the guarantee at its rank, `P ⊨ₜ G`.
- `lwp_adequacy_safety_gen`: on such behaviors no thread is ever stuck and a terminated initial
  thread satisfies its postcondition. Its form at a world is `lwp_adequacy_safety`.

## Using Lantana

What a proof needs, where to start, and the shortest example that does it. The names of the case
studies are in `Lantana.HeapLang.Examples` (`Flag.set_spec` is
`Lantana.HeapLang.Examples.Flag.set_spec`), and the paths of the examples are under
`Lantana/HeapLang/Examples/` unless given in full.

| What the proof needs | Start with | Shortest example |
|---|---|---|
| A liveness triple of ordinary code | `lWP e @ i; E {{ Φ }}` and texan triples, the bill `thCarriers i B` and fuel `Obl.fuel g ℓ μ`; HeapLang's laws (`HeapLang.lwp_load`, …) and tactics (`lwp_pures`, `lwp_bind`, `lwp_step`) | `Flag.set_spec` (`Flag.lean`) |
| Creating, passing on and discharging obligations; waiting for one | `Obl.new` and the children `Par.kids p K` in a model update `\|={E}=>m`; the witnesses `Wit.*` and their induction on layers `Wit.layer_ind` | `Flag.wait_spec`; `FlagFork.lean` |
| A loop that never ends | the tactic `lwp_coind`, or the lemmas `lwp_cofix` and `lwp_coind`; the coinduction hypotheses of `lWP[J]⟨r, g⟩` | `LantanaTest/HeapLang/Loops.lean`; `Handoff.receive_spec` |
| Temporal formulas | `alwaysI_alloc`, `untilI_alloc`, `untilI_discharge`, `finallyI_discharge` | `Flag.lean`, `FlagFork.lean` |
| A trace property of the initial resources | `P ⊨ₜ G`, from the instances of `IntoGuarAt` | `FlagFork.guar_mainRes` |
| The closed theorem | `lwp_adequacy_temporal` and `lwp_adequacy_safety` at a closed world (`ExFairGF Idx`) | `FlagFork.main_liveness_safety` |
| Storing a proposition that fits at its rank | `inv N P` with an instance `HasRank P r`, usually by unfolding and `infer_instance`; `rank_decide` | `Flag.flagInv_hasRank`; `Lantana/Examples/Foundations/Storage.lean` |
| Storing code that does not hold the handle of its store | a claim known at a rank, `Task.isKnownTask` (the normal form); a floored task `Task.isTask`, for client code against a library (below, "Stored code") | `Handoff.lean`; `TaskQueue.lean` |
| Storing code that holds the handle of its store | the claims of a world, `lwp.WorldClaims` at `WorldSig.closedWith G N`, or `Formula.worldClaims` at `WorldSig.formulas`; the adequacy theorems `_dec_late` | `Lantana/Examples/Foundations/CallbackTower.lean`, `Lantana/Examples/Foundations/FormulaCallback.lean` |
| A library as a call specification, and its closing | `lwp.CallSpec_gen.triples`, `lwp.CallSpec_gen.lwp_call_triples`, `lwp.CallSpec_gen.Implemented` (below, "Closing against a call specification") | `LantanaTest/HeapLang/Examples/Flag.lean`; `TicketLock2Iface.lockSpec_implemented`, `TicketLock2IfaceClient.lean` |
| A reentrant task in the task queue, as client code against the queue | the queue created at the family of client code against its `putTask` (`TaskQueue.taskQ`), which runs with the queue's handle by `TaskQueue.putSpec_implementedBy`; the task by coinduction (`TaskQueueClient.decrReentrant_putSpec`) | `TaskQueueClient.liveness_safety` |
| The same, by the captures of its provider | the queue created at the family of the captures of the task's provider (`QueueEnvelope.taskFamily`), which runs by the provider's body proof (`QueueEnvelope.runs_of_lwp`); no knowledge, no coinduction | `QueueProviders.liveness_safety` |
| The same, by known claims | the queue created at the family of what is known of the claims of tasks (`QueueClaims.known`), the task's claim known by coinduction (`lwp.Claims.knownAt_coind`) and run by the consistency of what is known (`QueueClaims.known_lwp`) | `QueueClaimsClient.liveness_safety` |
| Fairness of the environment | `Fairness.Assumptions`, `Fair.wit_alloc`, `Fair.count`; in HeapLang `FairChoices` and `lwp_chooseNat_fair` | `Coin.adequacy` (`Coin.lean`) |
| Fairness owned by threads | `Fairness.OwnedActions` and the lifting lemmas `_owned` (`Lantana/ProgramLogic/OwnedActions.lean`) | `LantanaTest/ProgramLogic/OwnedActions.lean`; `Lantana/ToyMach/Fairness.lean` |
| Threads that crash, alone or together | a language's `Crash`, `lwp_lift_step_nodes_si`; the crash registry: `CrashRegistry.Spec`, `crash_open`, `crash_close` | `Lantana/Examples/CrashWorker/`; `Lantana/Examples/CrashGroup/` |
| Steps that emit events | the events so far in the state interpretation; `guarAt_stateEvents` or the class `StateEventsFact` | `Lantana/Examples/Events/` |
| A specification that names no measure | `Budget.unit G L d`, the tactics `gas_step`, `gas_pures`, `gas_fuel`, `gas_unit` | `Lantana/Budget/HeapLang/Examples/FlagFork.lean` |
| A new language | Iris-Lean's `Language` and `EvContext`, a `Crash` and a `Fairness.Assumptions` instance, the lifting lemmas | `Lantana/Examples/Events/Lang.lean`; with crashes `Lantana/Examples/CrashWorker/Lang.lean` |

Where the code has two ways:

- Measures and budgets. A specification of the case studies asks fuel of a measure that its
  proof chooses (`∃ μ : Measure, …`), as the paper does, and the main theorems are stated so. A
  budgeted specification asks one unit `Budget.unit G L d` in place of the measure, so that a
  caller never learns a measure and a proof never adds measures up (`docs/budget.md`). Every case
  study has a budgeted copy in `Lantana/Budget/HeapLang/Examples/`, except `NonstrictMove`,
  `Paradox` and the routes of the task queue by captures and by known claims.
- Stored code: below.
- The reentrant client of the task queue is proved three ways, with the same end-to-end
  statement: the three rows above. The first is the library's: the queue's tasks are client code
  against its call specification. The other two show that the queue's family may be anything
  that runs with its handle.

### Closing against a call specification

Client code against `C ∪ J` (a `lWP[C ∪ J]`, whose steps may be calls of `C`) becomes client code
against `J` by the rules of `Lantana/ProgramLogic/Closing.lean`. The rules are declared under
`lwp.CallSpec_gen`; on the user's side they are spelled under the namespace of the form at a
world, lwp.CallSpec (`docs/interface.md`, §2).

- `lwp.CallSpec_gen.Implemented s C`: a library states once that its code implements `C`, built
  from plain triples (`.triples`) and unions (`.union`); a client closes by `.close` (through a
  `lwp.CallSpec_gen.Sub` instance), by `.close_empty` at `J = ∅`, or by `iapply` on the goal at
  `J` (`TicketLock2IfaceClient.lean`). This is the normal form.
- `lwp.CallSpec_gen.ImplementedBy s R C`: the same, for an implementation that holds the
  persistent handle `R X` at the family `X` of client code (`.triples`, `.union`, `.close`,
  `.close_empty`; `TaskQueue.putSpec_implementedBy`, `TaskQueue.putSpec_close`).
- `lwp.CallSpec_gen.lwp_close_triples`: a specification by triples, closed by a plain triple
  against `J` for each operation; `lwp.CallSpec_gen.lwp_close_triples_frame` with a persistent
  frame `R` that the calls of `J` keep (`lwp.CallSpec_gen.Frames`).
- `lwp.CallSpec_gen.lwp_close_guarded`: each call of `C` is implemented by a judgment against
  `J` whose guarded coinduction hypothesis is client code against `C ∪ J`, so that the
  implementation may run callbacks or call `C` again; `lwp.CallSpec_gen.lwp_close` is the rule
  beneath it, whose implementation of a call is one step against `J`.
- `lwp.CallSpec_gen.lwp_close_union`: two specifications closed together, the second's
  implementation allowed to call the first; `lwp.CallSpec_gen.lwp_close_frame` with a
  persistent frame.

`LantanaTest/ProgramLogic/CallSpec.lean` tests each rule.

### Stored code

The judgment `lWP` takes its fancy updates over every name of the world, so it fits at no rank
and is not the content of an invariant (below, "Limits"). Code is stored in one of three forms.

1. A claim known at a rank, at the world's own decoder: the normal form.
   `Task.isKnownTask r ℓ f a K` (`Lantana/HeapLang/Examples/TaskClaims.lean`) stores the runs of
   a task as claims (`lwp.Claims`) known at the rank `r`. They are known from a capture that fits
   at `r` and entails the judgment of the task (`Task.knownRuns_intro`), and they give the
   judgment back by the consistency of what is known (`Task.knownRuns_taskAt`). The hand-off
   stores its tasks so (`Handoff.lean`). The claims are at the decoder of the world, because the
   task that `HandoffClient` sends captures the flag's temporal invariants (`Flag.flagTk`,
   `Flag.isFlag`), which read the decoder in scope.
   Limit: the capture fits at `r`, so the task cannot hold the handle of the store it sits in,
   which has the rank above (`Handoff.isHandoff`).
2. A floored task in a family, for client code against a library. `Task.isTask r X ℓ f a K`
   (`Lantana/HeapLang/Examples/Task.lean`) stores the judgment of a task in the family `X` (the
   plain judgment, or client code against a call specification) as its floor at the rank `r`.
   The floor is introduced by `imodintro`, which asks that every hypothesis fit below `r`, and
   removed by `imod` (`Lantana/BaseLogic/Ranks/Floor.lean`). The task queue stores its tasks so:
   they are client code against its `putTask` (`TaskQueue.putSpec`). Limit: the same as the
   first form; and the family is fixed when the queue is created (`TaskQueue.init_spec`).
3. The claims of a world, whose decoder reads what is known, for code that holds the handle of
   its store: `lwp.WorldClaims` at a closed world whose names are what is stored
   (`Lantana/Examples/Foundations/CallbackTower.lean`), or `Formula.worldClaims` at the world of
   formulas, whose stored propositions are codes
   (`Lantana/Examples/Foundations/FormulaCallback.lean`). Limit: the claims are proved at the
   decoder of every knowledge, so the stored code may capture only what reads no decoder: ghost
   state, points-to, plain invariants, obligations and fuel. A temporal invariant does read it,
   and none of the case studies stores code in this form (below, "Limits").

## Proving a liveness property

`Lantana/HeapLang/Examples/FlagFork.lean` follows these steps for the program `main` of the
paper's §2, which forks a thread that sets a flag and waits for the flag.

1. Specify each module with texan `lWP` triples. Their pre- and postconditions hold the
   thread-expression token `threadExpr i C e`, the bill `thCarriers i G` of the thread and fuel
   `Obl.fuel g ℓ μ` for each obligation `g` of the bill; a spec that creates or discharges a
   child of the thread also holds its children `thKids i G` (`init_spec`, `set_spec` and
   `wait_spec` in `Lantana/HeapLang/Examples/Flag.lean`).
2. In the proofs, create obligations (`Obl.new`) and temporal formulas (`alwaysI_alloc`,
   `untilI_alloc`) inside model updates `|={E}=>m`, and discharge an until once its right
   formula holds (`untilI_discharge`, `finallyI_discharge`).
3. Give the initial resources a proposition `P` with a guarantee `P ⊨ₜ G`, usually from the
   instances of `IntoGuarAt` (`IntoGuarAt.into_guar` in `guar_mainRes`).
4. Show that `G` implies the trace property of interest (`gMain_external_subset`), and
   apply `lwp_adequacy_temporal` (`main_adequacy`). `lwp_adequacy_safety` gives safety in the same
   way (`main_safety_adequacy`), and `main_liveness_safety` states both.

## Writing a development at one world

The library is stated over the interface of the logic, and a development states and proves at
one world `GF : WorldSig` of the tower, which carries both foundations. `docs/interface.md`, §4,
is the guide, with the code of the examples; in short:

- the classes that a user names are the forms at a world of the general classes `X_gen`
  (`HeapGS GF` is `HeapGS_gen GF.I GF.G`; `docs/interface.md`, §2), and a development's own
  cameras are a class at a world whose fields are classes at a world (`Handoff.HandoffG`);
- a user never names the type of propositions: the library elaborates at `IProp GF` by itself,
  and a statement in which nothing fixes the type is ascribed, `⊢@{IProp GF}`;
- the ranks of every world are the ordinals; instance search ranks a proposition (`HasRank`),
  and `rank_decide` compares ranks;
- the closing theorems are at a closed world (`WorldSig.closed G`; the examples' `ExFairGF Idx`)
  and apply the adequacy theorems at the world they name
  (`lwp_adequacy_temporal (GF := ExFairGF Unit)`); a development whose stored code holds the
  handle of its store declares the claims of its world (`lwp.WorldClaims`) and closes by the
  forms `_dec_late`;
- `scripts/check-surface.py` checks the files that a user writes (`docs/interface.md`, §4).

## Main theorems

The list `mainTheorems` of `scripts/Axioms.lean`, which prints the axioms of each (`propext`,
`Classical.choice` and `Quot.sound`); `scripts/check-all.sh` checks that the two lists are the
same. The names of the case studies are relative to `Lantana.HeapLang.Examples`, the others to
`Lantana`. The end-to-end theorems hold on every behavior from the initial configuration that is
fairly scheduled; the two theorems of release progress read a property off the guarantee of a
queue.

- `lwp_adequacy_temporal_gen`: in any model of the interface, under the premise of adequacy,
  every fair behavior on which the declared fairness assumptions hold satisfies the guarantee.
- `lwp_adequacy_safety_gen`: on the same behaviors, always, no thread is stuck and a terminated
  thread satisfies its postcondition.
- `lwp_adequacy_temporal`: at a world, from a resource of some rank that guarantees the trace
  property at its rank.
- `lwp_adequacy_safety`: safety at a world.
- `lwp_adequacy_temporal_dec_late`: at a world whose invariant state is chosen after the ghost
  names are allocated.
- `lwp_adequacy_safety_dec_late`: safety at such a world.
- `ToyMach.toy_theorem`: the toy machine is never stuck, its events are well formed, the primary
  never holds the reservation while the power is on, and each secondary halts and each byte sent
  is emitted unless the power goes off.
- `FlagFork.main_liveness_safety`: the main thread returns 42 and its flag is set; no thread is
  ever stuck.
- `FlagClient.liveness_safety`: the writer sets the flag and the reader returns 1.
- `FlagStableClient.flagClient_flag_stays`: the client's flag, once set, stays set.
- `HandoffClient.liveness_safety`: the task sent through a hand-off cell sets a flag.
- `HandoffFlagStableClient.handoffClient_flag_stays`: the same over the stable flag.
- `Coin.adequacy`: under the coin's strong fairness, a writer that waits twice for the coin sets
  the flag.
- `CertDischarge.liveness_safety`: a commitment discharged in a pre-step modality is kept.
- `NonstrictMove.unsound`: a variant of the move rule, assumed, proves `False` through adequacy.
- `TicketLock2Client.ticketLockClient_liveness_safety`: a starvation-free ticket lock.
- `TicketLock2IfaceClient.ticketLockClient_liveness_safety`: the same, against its specification.
- `TicketLock2IfaceContended.contendedClient_liveness_safety`: two threads contend for the lock.
- `Queue.release_progress`: every operation that takes the queue's lock releases it.
- `TaskQueue.release_progress`: the same for the task queue.
- `TaskQueueClient.liveness_safety`: a reentrant task in the task queue sets a flag.
- `TaskQueueFlagStableClient.taskQueueClient_flag_stays`: the same over the stable flag.
- `QueueProviders.liveness_safety`: the reentrant task, by the captures of its provider.
- `QueueClaimsClient.liveness_safety`: the reentrant task, by known claims.
- `Foundations.CallbackFlat.liveness_safety`: a reentrant callback, by knowledge alone.
- `Foundations.CallbackTower.liveness_safety`: the callback at a world of the tower.
- `Foundations.FormulaCallback.liveness_safety`: the callback at a world of formulas.
- `Events.adequacy`: the events so far of a counter whose steps emit events.
- `CrashWorker.adequacy`: a worker that a killer crashes eventually finishes or is crashed.
- `CrashWorker.revive_adequacy`: the same with a reviver.
- `CrashGroup.adequacy`: of two workers that one step crashes together, each eventually returns
  or the state is `false`.

## Limits

Each limit with its witness in the code. "Tested" means run in Lean outside the library;
"argued" means read off the definitions and not proved.

- The judgment fits at no rank, so stored code needs a floor. `lWP` takes its fancy updates over
  every name of the world (`DecGS.fupd`, `Lantana/BaseLogic/FUpd.lean`, is the package's masked
  update at `NSet.univ`), so a proposition that mentions it is the content of no invariant. The
  claims at a rank keep the floor of their validity (`lwp.Claims.validAt`, `lwp.Claims.knownAt`,
  `Lantana/ProgramLogic/Combined/Claims.lean`), and the task queue floors its tasks
  (`Task.isTask`); "Stored code" gives the forms. The package's judgment over the names below a
  rank does fit (`fits_pwp_of`). Tested: a copy of the step of `lWP` with every fancy update cut
  to a domain of names equals `lWP` at the full domain, and over the names below `r` it fits at
  `r` if the temporal interpretation does. Argued: the temporal interpretation, the registry of
  temporal formulas (`regStateFull`, `Lantana/Trace/TemporalFormula.lean`), has entries at every
  rank, and a record (`record`, `Lantana/Trace/Guarantee.lean`) ends in a fancy update over every
  name. The stored tasks of the case studies discharge an until, which registers a record, so
  they would gain nothing from a judgment with a domain.
- A temporal invariant is tied to one decoder. `alwaysI N P` and `untilI N k q P Q`
  (`Lantana/Trace/Ranks/TemporalFormula.lean`) carry the canonical trace property of their
  contents (`TrProp.canonAt`, `Lantana/Trace/Guarantee.lean`, the meet of the properties that a
  content guarantees), and a record ends in a fancy update, which reads the decoder in scope.
  Tested: `inv N P` at two decoders is one proposition by `rfl`; for `alwaysI N P`, `rfl` and
  `congr` time out, and the two sides, unfolded, differ in the invariant state. Not proved: that
  the two are unequal. Tested on the hand-off's sender: the claims of a world whose decoder reads
  what is known (`Formula.worldClaims`, `Formula.known_liveClaim_of_lwp`) are proved at the
  decoder of every knowledge, where the task's `Flag.flagTk` and `Flag.isFlag` do not unify with
  those built at the world's decoder. So stored code in that form captures only what reads no
  decoder: ghost state, points-to, plain invariants, obligations and fuel
  (`Lantana/Examples/Foundations/FormulaCallback.lean`). Argued, a second obstacle on that path:
  the measure of a specification (`∃ μ` in `Flag.set_spec`) is chosen per instance, while the key
  of a claim fixes it before the knowledge.
- No case study stores code of the formula language. It follows from the previous limit: every
  case study that stores code captures a flag or a lock, which hold temporal invariants. The
  hand-off stores claims at the world's own decoder (`Task.claims`,
  `Lantana/HeapLang/Examples/TaskClaims.lean`); the world of formulas is exercised by the
  examples of `Lantana/Examples/Foundations/`.
- The task queue keeps a floored task. Its tasks are client code against its call specification
  (`TaskQueue.putSpec`), stored as `Task.isTask r X …`, the floor of the judgment in the family
  `X`, introduced by `imodintro` and removed by `imod` (`Lantana/BaseLogic/Ranks/Floor.lean`).
  Argued: a queue of codes, as the package's
  (`no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Queue.lean`), would need temporal
  invariants over codes, while the ticket lock's `alwaysI` and `finallyI` take contents with an
  instance `HasRank`, and the call specification of `Formula.known` is fixed before a queue
  exists. The reentrant client is proved three ways,
  with the same statement ("Using Lantana").
- Limits of the logic, with witnesses: a non-strict variant of the move rule is unsound
  (`NonstrictMove.absurd`); the handle of an invariant does not fit at the rank of its content
  (`not_fits_inv`); a rule for a pure step that pays no fuel is stated as a class and assumed by
  no theorem (`Lantana/HeapLang/Examples/Paradox.lean`); a fairness assumption whose grants are a
  condition on the state is sound and not practical (`docs/fairness.md`, §7).

## Not done

- Two developments that store code at once, under one invariant state and one knowledge (the
  callback at a world of formulas and the queue's known claims in one world): not built.
- A judgment with a domain of names, and a registry of temporal formulas split by levels:
  studied (first limit), not built.
- A ticket lock and a queue generic in the labels of the world, which a queue of codes needs:
  not built.
- Families of call specifications over tokens close by `lwp.CallSpec_gen.lwp_close_family`, which
  no development uses.
- No check pins a theorem to fewer axioms than the three standard ones: `scripts/Axioms.lean`
  checks every declaration against the three.

## Layout

The library has the two foundations of the package as separate parts. A module under a directory
`Ranks/` uses the tower and its ranks, one under `Knowledge/` uses consistent knowledge, one under
`Combined/` uses both, and every other module of a layer is *common*: it is stated over the
interface and uses neither. The examples and ToyMach's verified system are written at one world
and may use both; the tests of `LantanaTest/Foundations/` each have a foundation of their own.
`scripts/check-foundations.py --strict` checks the separation. The forms of the classes and of
the entry points at a world are in the modules `AtWorld.lean` of the directories `Ranks/`, and
their general forms over the interface are named `X_gen`.
`docs/history/lantana/port-without-step-indexing.md`, §9, describes the four parts.

| Directory | Contents |
|---|---|
| `Lantana/Prelude` | thread and obligation ids, `Parent`; layers and fuel (ordinals); levels (`Level.lean`), the order along which temporal evidence is certified, and the ordinals as levels (`OrdinalLevel.lean`, not in the aggregator) |
| `Lantana/Temporal` | traces of a configuration type, trace properties with LTL and their rules, thread systems (`ThreadSystem.lean`) and their behaviors, the attempt–grant theory of fairness (`Fairness/`; `Fairness.FairnessAssumption` is the notion a language instance declares), fair scheduling as the strong fairness of each thread's scheduling action with the fairness counters (`Lantana/Temporal/Fairness/Scheduling.lean`) and the fair-labelling theorem (`Lantana/Temporal/Fairness/FairLabel.lean`); see `docs/temporal.md`; language-independent, Iris-free |
| `Lantana/Algebra` | measures `Measure.rep`, ordered commutative monoids, the bank and bounded-credit cameras, `AuthMra` |
| `no-step-index/` | the package `NoStepIndex`, a library of the same Lake package: the model without step-indexing (the logic, the tower of resource worlds over any ghost state at ranks, fitting and floors, labels and decoders, the registry of invariants, saved propositions, lattices, consistent knowledge and its regimes, their combination), a program logic over it with parameterized coinduction, HeapLang and examples; see `no-step-index/README.md` |
| `Lantana/BaseLogic` | the interface of the logic (`Logic.lean`: `GhostG`, `MaskG`, `LogicG`, `DecGS`, `Stored`, `SoundG`) and, over it, ownership of first-order ghost state and the ghost libraries (`Ghost/`), `CoPset` masks and the fancy update (`Mask/`, `FUpd.lean`), invariants whose content is a label (`Invariants.lean`), cancelable invariants (`CInvariants.lean`), ghost maps in any universe (`GhostMapP.lean`), lock levels (`LockLevel.lean`), the obligation model (`Model/`: `osat`, `owit`, `oforest`, the model history, `modelInterp`, the model update `mupd` as a least fixpoint, `mprog`/`mphys`, the user predicates); the flat model (`Flat.lean`); in `Ranks/`, the tower as a model (`WorldSig`, whose ranks are the ordinals, `IProp GF`, `InvGS GF`, native storage `Stored.native`), the floor in the proof mode (`Floor.lean`), the ranks of the assertions, numerals, `+`, `max` and `rank_decide` on the ranks of every world (`Lantana/BaseLogic/Ranks/OrdinalRank.lean`), ranks as levels, the names and labels of a world (`Lantana/BaseLogic/Ranks/Names.lean`), closed worlds with and without names (`Lantana/BaseLogic/Ranks/ClosedWorld.lean`), and the classes of the base logic at a world and soundness at a world (`Lantana/BaseLogic/Ranks/AtWorld.lean`) |
| `Lantana/ProgramLogic` | languages with thread pools, configurations and thread steps with the events they emit, runs (`EventCfg`, `Trace.events`), the crashed threads a language declares (`Crash`), Lantana's language as a thread system (`ThreadSystem`) and fair scheduling of Lantana's threads (`Configuration.lean`), the history and the state interpretation, which receives the events so far, the temporal registry, the sealed obligation-forest interface (`OblForest.lean`) and its derived rules, `lWP` (a greatest fixpoint with coinduction hypotheses) with its rules, the tactic `lwp_coind` and the lifting lemmas, call specifications, their order and their families (`CallSpec.lean`), their calls (`Call.lean`), their closing and implemented specifications (`Closing.lean`), the interpretation of the temporal layer at every decoder (`TemporalInterpDec`, `TemporalClass.lean`); in `Ranks/`, the ranks of the assertions and the classes at a world (`AtWorld.lean`); claims about code in `Lantana/ProgramLogic/Knowledge/Claims.lean` (read along a key in `Lantana/ProgramLogic/Knowledge/Along.lean`), claims at a rank in `Lantana/ProgramLogic/Combined/Claims.lean`, the claims of a world in `Lantana/ProgramLogic/Combined/WorldClaims.lean`, and the claims of a world whose labels are formulas in `Lantana/ProgramLogic/Combined/Formula.lean` |
| `Lantana/Trace` | the atoms of trace properties, which read the state and the events so far (`StateAtom.lean`), records and guarantees `⊨ₜ[s]` at a level, their rules and their inference (`GuaranteeInfer.lean`), the registry of temporal formulas, whose contents are labels, and the formulas at an explicit level, the adequacy theorems, each with a form that chooses the decoder after the ghost names are allocated (`_dec_late`), the crash registry for threads that crash together (`CrashRegistry/`); in `Ranks/`, the forms at the rank of a content (`⊨ₜ`, `alwaysI`/`untilI`/`finallyI`), saved guarantees, adequacy for a resource of a rank, the crash registry of a ranked group (`Ranks/CrashRegistry/`), and the classes and the safety theorems at a world (`AtWorld.lean`); in `Lantana/Trace/Knowledge/Record.lean`, the records as a stratified knowledge |
| `Lantana/Budget/Core` | budgets, generic in the language: specifications that ask one unit `Budget.unit G L d` of a depth at a layer in place of a measure; depths, costs, funds and seeds, gas and clocks; in `Ranks/`, their ranks; see `docs/budget.md` |
| `Lantana/Budget/HeapLang` | budgets for HeapLang: the size of code, the tactics `gas_step`, `gas_pures`, `gas_fuel` and `gas_unit`, and the case studies under budgets (`Examples/`, in the namespaces `Lantana.HeapLang.Examples.<File>.Budgeted`) |
| `Lantana/Budget/ToyMach` | budgets for ToyMach, in the namespace `Lantana.ToyMach.Budgeted`: the cost of an instruction, the rank of a label and the tactic `gas_jump`, over the interface (`Rules.lean`); in `Ranks/`, the verified system under budgets at one world: promises that carry a unit, the toy's four threads, and its theorem (`Lantana/Budget/ToyMach/Ranks/Liveness.lean`); see `docs/budget.md`, §10 |
| `Lantana/HeapLang` | HeapLang with labels and `chooseNat` (forked from Iris-Lean's), its laws, temporal laws and tactics (`lwp_pure`, `lwp_step`, `lwp_pures`, `lwp_bind`); in `Ranks/`, the ranks of its assertions |
| `Lantana/HeapLang/Examples` | HeapLang's case studies (below), their cameras (`Cameras.lean`) and the closed world `ExGF` of the end-to-end theorems (`World.lean`) |
| `Lantana/ToyMach` | a toy machine with a power thread, two harts and a device per era, whose threads crash together at a power cut and emit events: the language and its fairness assumptions, a state interpretation with a ledger of the threads' bills and their fuel, the base lemmas, the rules for single instructions, and the readings of the system's formulas on traces (`Readings.lean`), all stated over the interface; in `Ranks/`, the verified system, a development at one world: its classes at a world (`AtWorld.lean`), the ranks of its ghost state, each era as a group of the crash registry with the power-on and the power cut on it, the invariants, the two harts, the device and the power thread, its closed world `ToyGF`, and its end-to-end theorem with three safety items and two liveness items (`toy_theorem`, `toy_corollary`); see `docs/toymach.md` |
| `LantanaTest` | unit tests, the test languages `Events`, `Crash` and `CrashGroup`, the tests of HeapLang and ToyMach, the ranks of a world that is a variable (`Ranks.lean`), axiom checks, and the tests of the two foundations (`Foundations/`: a route by ranks alone, a route by knowledge alone to a closed theorem at the flat model, and their meeting on the tower; the reentrant callback at both models, with its liveness and its safety) |

`no-step-index/` is a separate package, a separation logic with no step index: see [its README](no-step-index/README.md).

## Case studies (`Lantana/HeapLang/Examples`)

All are proved; the clients have end-to-end corollaries through the adequacy theorems.

- `Flag`, `FlagStable` (the flag stays set), `Nondet` (nested waits to a nondeterministic depth);
- `FlagFork` (`main_liveness_safety`: `main` eventually exits with 42 and is safe), `FlagClient`,
  `FlagStableClient`, `Handoff` (a task stored in an invariant as the floor of its judgment at
  the task rank `rt`), `HandoffClient`, `HandoffFlagStableClient`;
- `Coin` (a writer that waits twice for a fair coin before it sets the flag: `Coin.adequacy`,
  under fair scheduling and the coin's strong fairness; see `docs/fairness.md`);
- `CertDischarge` (a commitment discharged in a pre-step modality), `NonstrictMove` (a rule
  variant shown unsound through adequacy, as a class hypothesis) and `Paradox` (a rule that pays
  no fuel, as a class, and two loops; no theorem assumes the rule);
- `TicketLock` (deletable, §7.1; release progress at trace level), `TicketLockMono` (starvation
  freedom with no hypothesis on `next`), `TicketLock2` and `TicketLock2Client`
  (starvation-free), `ExtendedInt`;
- `TicketLock2Iface` (the ticket lock's operations as a call specification, which the lock
  implements, `lockSpec_implemented`), `TicketLock2IfaceClient` (the client of
  `TicketLock2Client` proved against the specification and closed, with the same statements)
  and `TicketLock2IfaceContended` (two threads that contend for the lock;
  `contendedClient_liveness_safety`);
- `Queue` (§7.2: a queue protected by the ticket lock whose elements carry obligations;
  `release_progress`), `TaskQueue` (§7.3: a task queue run by a forked worker thread, which
  stores each task as the floor of its judgment, `Task`, and whose tasks are client code
  against the specification of its `putTask`; `release_progress`), `TaskQueueClient` (a
  reentrant task, client code against the queue by coinduction;
  `TaskQueueClient.liveness_safety`) and
  `TaskQueueFlagStableClient` (the same over the stable flag; `taskQueueClient_flag_stays`).

`Lib`, `Cameras` (the cameras `exG Idx` of the examples) and `World` (the closed world
`ExFairGF Idx` of these cameras, with `ExGF` at no fairness assumption) are shared
infrastructure.

## Naming

Names follow Iris-Lean's conventions (Mathlib's): `docs/naming.md` states them and
`scripts/naming/lint.sh` checks them.  Definitions are lowerCamelCase, types and Prop-valued
definitions UpperCamelCase, and lemmas snake_case over the names of the definitions.  The
assertion families of the logic have short namespaces: `Obl.*`, `Wit.*`, `Th.*`, `Par.*` and
`Fair.*`; a case study's names are in
`Lantana.HeapLang.Examples.<File>`.

## Documents

The documents of Lantana, in `docs/`, in reading order:

- [`docs/program-logic.md`](docs/program-logic.md): configurations, thread steps and activity,
  `lWP` and its step, the propositions and invariants, the floor, call specifications and their
  closing, claims about code, the lifting lemmas, HeapLang's laws and the step tactics.
- [`docs/model.md`](docs/model.md): the obligation model behind the sealed interface: the
  forest and its invariant, the node of a thread, the model update and the rounds of a step.
- [`docs/temporal.md`](docs/temporal.md): the temporal layer, traces and trace properties,
  thread systems, and the structure of the attempt–grant theory of fairness.
- [`docs/adequacy.md`](docs/adequacy.md): the registry and the temporal formulas, guarantees
  and records, the rules that discharge untils (one, a set, a forest), the structure of the
  adequacy proof, and the crash test.
- [`docs/crash-registry.md`](docs/crash-registry.md): the crash registry, a library for threads
  that one step crashes together: what a group fixes, the records, opening and starting a
  registry, the members' operations, the crash on a step, its guarantee, and the response
  properties that follow.
- [`docs/activity.md`](docs/activity.md): overview of crashed threads: how a language declares
  them, the node of a thread in three pieces, and what a step that crashes a thread must do.
- [`docs/fairness.md`](docs/fairness.md): declared fairness assumptions and fairness witnesses:
  the counts of the grants, the witnesses and their credits, what a step must say, adequacy
  under the assumptions, and the limits.
- [`docs/budget.md`](docs/budget.md): budgets: specifications that name no measure, the rules
  of the core, the size of HeapLang code and the gas tactics, how to port an example, and the
  toy machine under budgets.
- [`docs/toymach.md`](docs/toymach.md): the toy machine: a power thread, harts and a device
  whose threads crash together at a power cut; its theorem, with three safety items and two
  liveness items of the form "whenever triggered, eventually the goal or the power is off";
  its fairness assumptions, its state interpretation with bills and fuel, its base lemmas and
  rules, each era as a group of the crash registry, the power-on and the cut, and how the
  liveness items follow on traces.
- [`docs/review-guide.md`](docs/review-guide.md): every Lean file of `Lantana/` and
  `LantanaTest/` once, by layer and directory, with its length and what it contains; generated
  by `scripts/gen-guide.py` and checked by `scripts/check-guide.py`.
- [`docs/naming.md`](docs/naming.md): the naming conventions (Iris-Lean's, which are Mathlib's,
  and the choices specific to Lantana), the lint that checks them, and the tools for renaming.
- [`docs/paper-correspondence.md`](docs/paper-correspondence.md): the Lean name of each item of
  the paper.
- [`docs/rocq.md`](docs/rocq.md): the relation to the Rocq development: what is shared, what
  only Lean has, and where the shared parts differ.

The documents of the package `no-step-index/`, also in `docs/`:

- [`docs/two-foundations.md`](docs/two-foundations.md): the theory of the package, its two
  foundations and how they combine.
- [`docs/consistent-knowledge.md`](docs/consistent-knowledge.md): consistent knowledge in full,
  how a specification refers to itself without a step index.
- [`docs/no-step-index-review-guide.md`](docs/no-step-index-review-guide.md): every file of the
  package once, with its length and what it declares.
- [`docs/total-correctness-calls.md`](docs/total-correctness-calls.md): total correctness
  against a call specification, a design with its proofs in `docs/total-correctness-calls/`.
- [`docs/history/no-step-index/`](docs/history/no-step-index/README.md): the records of the
  package's theory.

[`docs/history/lantana/`](docs/history/lantana/README.md) holds the records of Lantana's port:
plans, proposals, studies, question lists and measurements of earlier states.

## Credits

Lantana-Lean reimplements the Rocq development, whose README credits the sources of some of its
parts; the Lean counterparts come from them through it:

- HeapLang from Iris's HeapLang, here through a fork of Iris-Lean's;
- the lifting lemmas and the `lWP` notations from Iris, here after Iris-Lean's (whose language
  interface Lantana uses directly), and `Lantana/ProgramLogic/WeakestPre.lean` follows the
  structure of Iris's weakest precondition;
- fancy updates, invariants and invariant locations from Transfinite Iris, here over the
  registry of invariants and the world satisfaction of `NoStepIndex`;
- ordered commutative monoids and the bank and bounded-credit cameras from the Lilo and FOS
  developments.

The files adapted from or based on Iris-Lean say so in their headers (see *License*).

## License

Lantana-Lean is licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)); [`NOTICE`](NOTICE)
gives the attributions. It reimplements the Rocq development of Lantana (3-clause BSD license),
whose notice `NOTICE` reproduces. Sixteen files are adapted from or based on files of Iris-Lean
(Apache 2.0): the header of each names the Iris-Lean file, reproduces its copyright notice and
authors, and says that the file was modified. To list them:

    grep -rlE "^(Adapted from|Based on|The section .* is adapted from) " Lantana
