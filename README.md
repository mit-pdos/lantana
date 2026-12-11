# Lantana in Lean

A Lean 4 reimplementation of *Lantana*, a concurrent separation logic for liveness
("Decoupling Liveness Obligations from Threads in the Lantana Concurrent Separation Logic",
POPL 2027), in a separation logic without step-indexing: its propositions are predicates on a
tower of resource worlds indexed by ranks, and there is no later modality (the library
`NoStepIndex` in `no-step-index/`, see [`no-step-index/README.md`](no-step-index/README.md)).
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

```
lake build --wfail    # Lantana and NoStepIndex, warnings (incl. the Iris-Lean linters) as errors
lake test             # LantanaTest: unit tests, closed-world instances, axiom checks
scripts/audit.sh      # no sorry / admit / axiom / native_decide in Lantana/ and no-step-index/
scripts/check-imports.sh  # layering: NoStepIndex < Init < Prelude < Temporal < Algebra
                          #   < BaseLogic < ProgramLogic < Trace < Budget.Core, then the languages
                          #   HeapLang and ToyMach; no module imports a later layer or the other
                          #   language
scripts/naming/lint.sh    # naming conventions (docs/naming.md), after lake build and lake test
scripts/profile.py        # build-time profile per layer, module and declaration (docs/performance.md)
```

## The logic

A liveness obligation is a resource that must eventually be discharged. Obligations form a
forest: every live obligation has a parent, which is a thread or another obligation. Each step of
a thread burns a unit of fuel of every obligation in its tree, and fuel is an ordinal measure, so
on a fair behavior no obligation stays assigned forever. Temporal formulas are tied to
obligations: `untilI N k q P Q` says that `P` holds until `Q`, and `Q` comes because `k` must be
discharged. Lean names are in the namespace `Lantana`, and files in `Lantana/`.

| Concept | Lean | File |
|---|---|---|
| Propositions on a tower of resource worlds indexed by ranks, with no later modality; invariants at a rank, whose handle is one rank above; the floor of a proposition at a rank, which is how code is stored in an invariant; the fancy update | `IProp GF`, `HasRank P r`, `IPropAt GF r`, `inv N P`, `floor s P`, `\|={E₁,E₂}=> P` | `BaseLogic/IProp.lean`, `BaseLogic/FUpd.lean`, `BaseLogic/Invariants.lean`, `no-step-index/` |
| Thread-local weakest precondition, a greatest fixpoint; loops are proved by coinduction, with coinduction hypotheses usable after a step; one step is a model update, the physical step with its progress update, and a model update | `lWP e @ s; i; E {{ Φ }}` (`Lwp.lwp`), with coinduction hypotheses `lWP⟨r, g⟩ e @ s; i; E {{ Φ }}`, coinduction `lwp_cofix` and the tactic `lwp_coind`, texan triples `l{{{ P }}} e @ i; E l{{{ v, RET v; Q }}}`, one step `lwp.step` | `ProgramLogic/WeakestPre.lean`, `ProgramLogic/Coind.lean`, `ProgramLogic/Notation.lean` |
| The judgment against an interface, whose steps may be operations given by their specifications; client code, the call of an operation, and linking with an implementation | `lwpI s J r g`, `lwp.client s J`, `lwpI_link`; `lwp.CallSpec`, `lwp_call`, `lwp.CallSpec.Implements.link` | `ProgramLogic/Interface.lean`, `ProgramLogic/Call.lean` |
| The obligation predicates and their rules, as a sealed interface that the program logic uses | obligations `Obl.*`, witnesses `Wit.*`, threads `Th.*`, the children `Par.kids p K` of a parent `p` (`thKids i K`, `oblKids k K`), the bill `thCarriers i B` that a step of thread `i` pays for, its running handle `thActive i` | `ProgramLogic/OblForest.lean`, `ProgramLogic/OblForestRules.lean` |
| The model update, which changes obligations and witnesses | `\|={E₁,E₂}=>m P` (`mupd`) | `ProgramLogic/OblForest.lean` |
| The model of the interface | `Model.OPreds`, over the obligation model (`ModelGS`) | `BaseLogic/Model/OPreds.lean` |
| Declared fairness assumptions, and fairness witnesses with which a thread waits for a grant of its environment | `Fairness.Assumptions`, `Fair.count f e`, `Fair.granted f e`, `Fair.wit k f e`, `Fair.wit_alloc`, `step_progress`; in HeapLang `FairChoices`, `lwp_chooseNat_fair` | `ProgramLogic/Fairness.lean`, `ProgramLogic/OblForest.lean`, `BaseLogic/Model/OFair.lean`, `HeapLang/Fairness.lean` |
| Trace properties, with LTL on traces; the attempt–grant theory of fairness over them, and fair scheduling as the strong fairness of each thread's scheduling action | `TrProp`, `□ₜ` `◇ₜ` `○ₜ` `Uₜ`, entailment `R ⊆ S`; `Fairness.Action.strongFair`, `Fairness.Sched.strongFair`, `fairScheduling` | `Temporal/Trace.lean`, `Temporal/TracePropRules.lean`, `Temporal/Fairness/` (fair scheduling in `Fairness/Scheduling.lean`) |
| Guarantees: whenever `P` holds, the rest of the execution satisfies the trace property `G` | `P ⊨ₜ[s] G` (`guarAt s P G`, at the rank `s`) and `P ⊨ₜ G` (`guar P G`, at the rank of `P`), inferred by `GuarOfAt` and checked by `IntoGuarAt` | `Trace/Guarantee.lean`, `Trace/GuaranteeRules.lean`, `Trace/GuaranteeAtInfer.lean` |
| Temporal formulas, which are propositions with guarantees | `alwaysI N P`, `untilI N k q P Q`, `finallyI N k q Q` | `Trace/TemporalFormula.lean`, `Trace/TemporalFormulaRules.lean` |
| Adequacy | `lwp_adequacy_temporal`, `lwp_adequacy_safety` | `Trace/Adequacy/Temporal.lean`, `Trace/Adequacy/Safety.lean` |
| HeapLang: the language, its `lWP` laws, and points-to and thread termination as trace atoms | `HeapLang.lwp_load`, `HeapLang.lwp_store`, `HeapLang.lwp_fork`, …; `l ↦ some v`, `exits v @ i` | `HeapLang/PrimitiveLaws.lean`, `HeapLang/TemporalLaws.lean` |

The two adequacy theorems:

- `lwp_adequacy_temporal`: if the initial threads have `lWP`s and a resource `P` of some rank
  guarantees a trace property `G` (`P ⊨ₜ G`), then every behavior with fair scheduling from the
  initial configuration (a run records, at each position, the configuration and the events of
  the step into it; `fairScheduling`: the strong fairness of each thread's scheduling action,
  enabled where the thread is active and granted at its step; traces carry no scheduled-thread
  label, the adequacy proof chooses the schedule) and on which the declared fairness assumptions
  hold satisfies `G`.  A thread is active when it is in the pool, not
  finished and not crashed; a language declares its crashed threads (`Crash`, see
  `docs/activity.md`), and HeapLang has none.  A language instance declares its fairness
  assumptions (`Fairness.Assumptions`, see `docs/fairness.md`); with none declared, the
  hypothesis is trivial. `lwp_adequacy_temporal_at` takes the guarantee at an explicit rank,
  `P ⊨ₜ[s] G`.
- `lwp_adequacy_safety`: on such behaviors no thread is ever stuck and a terminated initial
  thread satisfies its postcondition.

## Proving a liveness property

`HeapLang/Examples/FlagFork.lean` follows these steps for the program `main` of the paper's §2,
which forks a thread that sets a flag and waits for the flag.

1. Specify each module with texan `lWP` triples. Their pre- and postconditions hold the
   thread-expression token `threadExpr i C e`, the bill `thCarriers i G` of the thread and fuel
   `Obl.fuel g ℓ μ` for each obligation `g` of the bill; a spec that creates or discharges a
   child of the thread also holds its children `thKids i G` (`init_spec`, `set_spec` and
   `wait_spec` in `HeapLang/Examples/Flag.lean`).
2. In the proofs, create obligations (`Obl.new`) and temporal formulas (`alwaysI_alloc`,
   `untilI_alloc`) inside model updates `|={E}=>m`, and discharge an until once its right
   formula holds (`untilI_discharge`, `finallyI_discharge`).
3. Give the initial resources a proposition `P` with a guarantee `P ⊨ₜ G`, usually from the
   instances of `IntoGuarAt` (`IntoGuarAt.into_guar` in `guar_mainRes`).
4. Show that `G` implies the trace property of interest (`gMain_external_subset`), and
   apply `lwp_adequacy_temporal` (`main_adequacy`). `lwp_adequacy_safety` gives safety in the same
   way (`main_safety_adequacy`), and `main_liveness_safety` states both.

## Layout

| Directory | Contents |
|---|---|
| `Lantana/Prelude` | thread and obligation ids, `Parent`; layers and fuel (ordinals) |
| `Lantana/Temporal` | traces of a configuration type, trace properties with LTL and their rules, thread systems (`ThreadSystem.lean`) and their behaviors, the attempt–grant theory of fairness (`Fairness/`; `Fairness.FairnessAssumption` is the notion a language instance declares), fair scheduling as the strong fairness of each thread's scheduling action with the fairness counters (`Fairness/Scheduling.lean`) and the fair-labelling theorem (`Fairness/FairLabel.lean`); see `docs/temporal.md`; language-independent, Iris-free |
| `Lantana/Algebra` | measures `Measure.rep`, ordered commutative monoids, the bank and bounded-credit cameras, `AuthMra` |
| `no-step-index/` | the library `NoStepIndex`: the logic without step-indexing, the tower of resource worlds indexed by ranks, the floor of a proposition at a rank, invariants at ranks, the fancy update with `CoPset` masks, and the coinduction used by `lWP`; see `no-step-index/README.md` |
| `Lantana/BaseLogic` | the propositions `IProp GF` over the tower of `NoStepIndex`, their ranks and their floors (`IProp.lean`), the fancy update (`FUpd.lean`), invariants at a rank and cancelable invariants (`CInvariants.lean`), closed worlds, whose ranks are ordinals (`ClosedWorld.lean`), ghost maps in any universe (`GhostMapP.lean`), lock levels (`LockLevel.lean`); the obligation model (`Model/`: `osat`, `owit`, `oforest`, the model history, `modelInterp`, the model update `mupd` as a least fixpoint, `mprog`/`mphys`, the user predicates) |
| `Lantana/ProgramLogic` | languages with thread pools, configurations and thread steps with the events they emit, runs (`EventCfg`, `Trace.events`), the crashed threads a language declares (`Crash`), Lantana's language as a thread system (`ThreadSystem`) and fair scheduling of Lantana's threads (`Configuration.lean`), the history and the state interpretation, which receives the events so far, the temporal registry, the sealed obligation-forest interface (`OblForest.lean`) and its derived rules, `lWP` (a greatest fixpoint with coinduction hypotheses) with its rules, the tactic `lwp_coind` and the lifting lemmas, the judgment against an interface (`Interface.lean`) and the specifications of operations (`Call.lean`) |
| `Lantana/Trace` | the atoms of trace properties, which read the state and the events so far (`StateAtom.lean`), guarantees `⊨ₜ` at a rank, their rules and their inference (`GuaranteeAtInfer.lean`), the temporal formulas `alwaysI`/`untilI`/`finallyI` and the registry, the crash registry for threads that crash together (`CrashRegistry/`), the adequacy theorems |
| `Lantana/Budget/Core` | budgets, generic in the language: specifications that ask one unit `Budget.unit G L d` of a depth at a layer in place of a measure; depths, costs, funds and seeds, gas and clocks; see `docs/budget.md` |
| `Lantana/Budget/HeapLang` | budgets for HeapLang: the size of code, the tactics `gas_step`, `gas_pures`, `gas_fuel` and `gas_unit`, and the case studies under budgets (`Examples/`, in the namespaces `Lantana.HeapLang.Examples.<File>.Budgeted`) |
| `Lantana/Budget/ToyMach` | budgets for ToyMach: the cost of an instruction, the rank of a label and the tactic `gas_jump`, promises that carry a unit, and the toy's four threads and its theorem under budgets (in the namespace `Lantana.ToyMach.Budgeted`); see `docs/budget.md`, §10 |
| `Lantana/HeapLang` | HeapLang with labels and `chooseNat` (forked from Iris-Lean's), its laws, temporal laws and tactics (`lwp_pure`, `lwp_step`, `lwp_pures`, `lwp_bind`) |
| `Lantana/HeapLang/Examples` | HeapLang's case studies (below), a closed world `ExGF` for end-to-end theorems |
| `Lantana/ToyMach` | a toy machine with a power thread, two harts and a device per era, whose threads crash together at a power cut and emit events: the language and its fairness assumptions, a state interpretation with a ledger of the threads' bills and their fuel, the base lemmas, the rules for single instructions, each era as a group of the crash registry with the power-on and the power cut on it, and its end-to-end theorem with three safety items and two liveness items (`toy_theorem`, `toy_corollary`); see `docs/toymach.md` |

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
- `TicketLock2Iface` (the ticket lock's operations as an interface), `TicketLock2IfaceClient`
  (the client of `TicketLock2Client` proved against the interface and linked, with the same
  statements) and `TicketLock2IfaceContended` (two threads that contend for the lock;
  `contendedClient_liveness_safety`);
- `Queue` (§7.2: a queue protected by the ticket lock whose elements carry obligations;
  `release_progress`), `TaskQueue` (§7.3: a task queue run by a forked worker thread, which
  stores each task as the floor of its judgment, `Task`, and whose tasks are client code
  against its `putTask`; `release_progress`), `TaskQueueClient` (a reentrant task, client code
  against the queue by coinduction; `TaskQueueClient.liveness_safety`) and
  `TaskQueueFlagStableClient` (the same over the stable flag; `taskQueueClient_flag_stays`).

`Lib` and `World` (the closed world `ExFairGF Idx`, with `ExGF` at no fairness assumption) are
shared infrastructure.

## Naming

Names follow Iris-Lean's conventions (Mathlib's): `docs/naming.md` states them and
`scripts/naming/lint.sh` checks them.  Definitions are lowerCamelCase, types and Prop-valued
definitions UpperCamelCase, and lemmas snake_case over the names of the definitions.  The
assertion families of the logic have short namespaces: `Obl.*`, `Wit.*`, `Th.*`, `Par.*` and
`Fair.*`; a case study's names are in
`Lantana.HeapLang.Examples.<File>`.

## Documents

All documents live in `docs/`:

- [`docs/paper-correspondence.md`](docs/paper-correspondence.md): the Lean name of each item of
  the paper.
- [`docs/rocq.md`](docs/rocq.md): the relation to the Rocq development: what is shared, what
  only Lean has, and where the shared parts differ.
- [`docs/temporal.md`](docs/temporal.md): the temporal layer, traces and trace properties,
  thread systems, and the structure of the attempt–grant theory of fairness.
- [`docs/model.md`](docs/model.md): the obligation model behind the sealed interface: the
  forest and its invariant, the node of a thread, the model update and the rounds of a step.
- [`docs/program-logic.md`](docs/program-logic.md): configurations, thread steps and activity,
  `lWP` and its step, the lifting lemmas, HeapLang's laws and the step tactics.
- [`docs/adequacy.md`](docs/adequacy.md): the registry and the temporal formulas, guarantees
  and records, the rules that discharge untils (one, a set, a forest), the structure of the
  adequacy proof, and the crash test.
- [`docs/port-without-step-indexing.md`](docs/port-without-step-indexing.md): the port from the
  step-indexed development: the model as a user meets it, the decisions, the changes layer by
  layer, how proofs and the statements of the examples changed, what was not carried over, and
  the open decisions.
- [`docs/trace-without-step-indexing.md`](docs/trace-without-step-indexing.md): the design of
  records, guarantees and registered temporal formulas over ranks, which the trace layer
  follows.
- [`docs/crash-registry.md`](docs/crash-registry.md): the crash registry, a library for threads
  that one step crashes together: what a group fixes, the records, opening and starting a
  registry, the members' operations, the crash on a step, its guarantee, and the response
  properties that follow.
- [`docs/activity.md`](docs/activity.md): overview of crashed threads: how a language declares
  them, the node of a thread in three pieces, and what a step that crashes a thread must do.
- [`docs/fairness.md`](docs/fairness.md): declared fairness assumptions and fairness witnesses:
  the counts of the grants, the witnesses and their credits, what a step must say, adequacy
  under the assumptions, and the limits.
- [`docs/toymach.md`](docs/toymach.md): the toy machine: a power thread, harts and a device
  whose threads crash together at a power cut; its theorem, with three safety items and two
  liveness items of the form "whenever triggered, eventually the goal or the power is off";
  its fairness assumptions, its state interpretation with bills and fuel, its base lemmas and
  rules, each era as a group of the crash registry, the power-on and the cut, and how the
  liveness items follow on traces.
- [`docs/budget.md`](docs/budget.md): budgets: specifications that name no measure, the rules
  of the core, the size of HeapLang code and the gas tactics, how to port an example, and the
  toy machine under budgets; [`docs/budget-questions.md`](docs/budget-questions.md) lists the
  open questions, and [`docs/budget-machcsl.md`](docs/budget-machcsl.md) lists each budgeted
  rule of the toy machine with the declaration of MachCSL that it would replace.
- [`docs/performance.md`](docs/performance.md): where the build time goes, by layer, module and
  declaration, and how to measure it (`scripts/profile.py`).
- [`docs/iris-lean-proposal.md`](docs/iris-lean-proposal.md): changes to Iris-Lean that would
  remove code Lantana-Lean had to copy or work around.
- [`docs/naming.md`](docs/naming.md): the naming conventions (Iris-Lean's, which are Mathlib's,
  and the choices specific to Lantana), the lint that checks them, and the tools for renaming.

## Credits

Lantana-Lean reimplements the Rocq development, whose README credits the sources of some of its
parts; the Lean counterparts come from them through it:

- HeapLang from Iris's HeapLang, here through a fork of Iris-Lean's;
- the lifting lemmas and the `lWP` notations from Iris, here after Iris-Lean's (whose language
  interface Lantana uses directly), and `ProgramLogic/WeakestPre.lean` follows the structure of
  Iris's weakest precondition;
- fancy updates, invariants and invariant locations from Transfinite Iris, here over the tower
  of resource worlds of `NoStepIndex`;
- ordered commutative monoids and the bank and bounded-credit cameras from the Lilo and FOS
  developments.

The files adapted from or based on Iris-Lean say so in their headers (see *License*).

## License

Lantana-Lean is licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)); [`NOTICE`](NOTICE)
gives the attributions. It reimplements the Rocq development of Lantana (3-clause BSD license),
whose notice `NOTICE` reproduces. Thirteen files are adapted from or based on files of Iris-Lean
(Apache 2.0): the header of each names the Iris-Lean file, reproduces its copyright notice and
authors, and says that the file was modified. To list them:

```
grep -rlE "^(Adapted from|Based on|The section .* is adapted from) " Lantana
```
