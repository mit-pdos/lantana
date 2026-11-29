# Lantana in Lean

A Lean 4 reimplementation of *Lantana*, a concurrent separation logic for liveness
("Decoupling Liveness Obligations from Threads in the Lantana Concurrent Separation Logic",
POPL 2027), on top of Transfinite Iris-Lean.
[`docs/paper-correspondence.md`](docs/paper-correspondence.md) gives the Lean name of each item of
the paper.

- Lean `v4.34.1`; depends on the `Iris/` package of
  [dongjaelee1/iris-lean](https://github.com/dongjaelee1/iris-lean), branch `transfinite`
  (step index `Iris.SI := Ordinal.{3}`), and through it on its `Ordinals` package.
- Reference: the Rocq development of Lantana,
  [dongjaelee1/liveness](https://github.com/dongjaelee1/liveness) (branch `main`, commit
  `08838e2`). This is a reimplementation, not a line-by-line port: definitions, rules and
  theorem statements follow Rocq, the implementation is redesigned for Lean (see *Design*
  below).
- The development is free of `sorry`, `admit` and `axiom`; its theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`.

## Build and check

```
lake build --wfail    # the library, warnings (incl. the Iris-Lean linters) as errors
lake test             # LantanaTest: unit tests, closed-world instances, axiom checks
scripts/audit.sh      # no sorry / admit / axiom / native_decide in Lantana/ and LantanaTest/
scripts/check-imports.sh  # layering: Std, Init < Prelude < Temporal < Algebra < BaseLogic
                          #   < ProgramLogic < Trace < HeapLang < Examples; no module imports
                          #   a later layer
scripts/naming/lint.sh    # naming conventions (docs/naming.md), after lake build and lake test
scripts/rocq-table.sh     # regenerate docs/rocq-correspondence.md (see below)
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
| Thread-local weakest precondition, a least fixpoint; one step is a model update, the physical step with its progress update, and a model update | `lWP e @ s; i; E {{ Φ }}` (`Lwp.lwp`), texan triples `l{{{ P }}} e @ i; E l{{{ v, RET v; Q }}}`, one step `lwp.step` | `ProgramLogic/WeakestPre.lean`, `ProgramLogic/Notation.lean` |
| The obligation predicates and their rules, as a sealed interface that the program logic uses | obligations `Obl.*`, witnesses `Wit.*`, threads `Th.*`, the children `Par.kids p K` of a parent `p` (`thKids i K`, `oblKids k K`), the bill `thCarriers i B` that a step of thread `i` pays for, its running handle `thActive i` | `ProgramLogic/OblForest.lean`, `ProgramLogic/OblForestRules.lean` |
| The model update, which changes obligations and witnesses | `\|={E₁,E₂}=>m P` (`mupd`) | `ProgramLogic/OblForest.lean` |
| The model of the interface | `Model.OPreds`, over the obligation model (`ModelGS`) | `BaseLogic/Model/OPreds.lean` |
| Declared fairness assumptions, and fairness witnesses with which a thread waits for a grant of its environment | `Fairness.Assumptions`, `Fair.count f e`, `Fair.granted f e`, `Fair.wit k f e`, `Fair.wit_alloc`, `step_progress`; in HeapLang `FairChoices`, `lwp_chooseNat_fair` | `ProgramLogic/Fairness.lean`, `ProgramLogic/OblForest.lean`, `BaseLogic/Model/OFair.lean`, `HeapLang/Fairness.lean` |
| Trace properties, with LTL on traces; the attempt–grant theory of fairness over them, and fair scheduling as the strong fairness of each thread's scheduling action | `TrProp`, `□ₜ` `◇ₜ` `○ₜ` `Uₜ`, entailment `R ⊆ S`; `Fairness.Action.strongFair`, `Fairness.Sched.strongFair`, `fairScheduling` | `Temporal/Trace.lean`, `Temporal/TracePropRules.lean`, `Temporal/Fairness/` (fair scheduling in `Fairness/Scheduling.lean`) |
| Trace specifications: a trace property with an internal, step-indexed reading adequate for it | `TrSpec` (`TrSpec.external`, `TrSpec.internal`), entailment `G ⊑ₛ H` | `Trace/TrSpec.lean` |
| Guarantees: whenever `P` holds, the rest of the execution satisfies `G` | `P ⊨ₜ G` (`guar P G`), inferred by `IntoGuar` | `Trace/Guarantee.lean`, `Trace/GuaranteeInfer.lean` |
| Temporal formulas, which are `iProp`s with guarantees | `alwaysI N P`, `untilI N k q P Q`, `finallyI N k q Q` | `Trace/TemporalFormula.lean`, `Trace/TemporalFormulaRules.lean` |
| Adequacy | `lwp_adequacy_temporal`, `lwp_adequacy_safety` | `Trace/Adequacy/Temporal.lean`, `Trace/Adequacy/Safety.lean` |
| HeapLang: the language, its `lWP` laws, and points-to and thread termination as trace atoms | `HeapLang.lwp_load`, `HeapLang.lwp_store`, `HeapLang.lwp_fork`, …; `l ↦ some v`, `exits v @ i` | `HeapLang/PrimitiveLaws.lean`, `HeapLang/TemporalLaws.lean` |

The two adequacy theorems:

- `lwp_adequacy_temporal`: if the initial threads have `lWP`s and a resource `P` guarantees a
  trace specification `G` (`P ⊨ₜ G`), then every behavior with fair scheduling from the initial
  configuration (`fairScheduling`: the strong fairness of each thread's scheduling action,
  enabled where the thread is active and granted at its step; traces carry no scheduled-thread
  label, the adequacy proof chooses the schedule) and on which the declared fairness assumptions
  hold satisfies the trace reading of `G`.  A thread is active when it is in the pool, not
  finished and not crashed; a language declares its crashed threads (`Crash`, see
  `docs/activity.md`), and HeapLang has none.  A language instance declares its fairness
  assumptions (`Fairness.Assumptions`, see `docs/fairness.md`); with none declared, the
  hypothesis is trivial.
- `lwp_adequacy_safety`: on such behaviors no thread is ever stuck and a terminated initial
  thread satisfies its postcondition.

## Proving a liveness property

`Examples/FlagFork.lean` follows these steps for the program `main` of the paper's §2, which
forks a thread that sets a flag and waits for the flag.

1. Specify each module with texan `lWP` triples. Their pre- and postconditions hold the
   thread-expression token `threadExpr i C e`, the bill `thCarriers i G` of the thread and fuel
   `Obl.fuel g ℓ μ` for each obligation `g` of the bill; a spec that creates or discharges a
   child of the thread also holds its children `thKids i G` (`init_spec`, `set_spec` and
   `wait_spec` in `Examples/Flag.lean`).
2. In the proofs, create obligations (`Obl.new`) and temporal formulas (`alwaysI_alloc`,
   `untilI_alloc`) inside model updates `|={E}=>m`, and discharge an until once its right
   formula holds (`untilI_discharge`, `finallyI_discharge`).
3. Give the initial resources an `iProp` `P` with a guarantee `P ⊨ₜ G`, usually inferred by
   instance search (`IntoGuar.into_guar` in `guar_mainRes`).
4. Show that `G.external` implies the trace property of interest (`gMain_external_subset`), and
   apply `lwp_adequacy_temporal` (`main_adequacy`). `lwp_adequacy_safety` gives safety in the same
   way (`main_safety_adequacy`), and `main_liveness_safety` states both.

## Layout

| Directory | Contents | Rocq |
|---|---|---|
| `Lantana/Prelude` | thread and obligation ids, `Parent`; layers and fuel (ordinals) | `prelude/` |
| `Lantana/Temporal` | traces of a configuration type, trace properties with LTL and their rules, thread systems (`ThreadSystem.lean`) and their behaviors, the attempt–grant theory of fairness (`Fairness/`; `Fairness.FairnessAssumption` is the notion a language instance declares), fair scheduling as the strong fairness of each thread's scheduling action with the fairness counters (`Fairness/Scheduling.lean`) and the fair-labelling theorem (`Fairness/FairLabel.lean`); see `docs/temporal.md`; language-independent, Iris-free | the trace part of `program_logic/language.v`, `trace/trace_prop*.v` and `trace/fair_scheduling.v` |
| `Lantana/Algebra` | measures `Measure.rep`, ordered commutative monoids, the bank and bounded-credit cameras, `AuthMra` | `algebra/` |
| `Lantana/BaseLogic` | relational update `|==>r`, ordinal later credits `£ₒ α`, the fancy update, satisfiability, invariants; the obligation model (`Model/`: `osat`, `owit`, `oforest`, the model history, `modelInterp`, the model update `mupd` as a least fixpoint, `mprog`/`mphys`, the user predicates) | `base_logic/` |
| `Lantana/ProgramLogic` | languages with thread pools, configurations and thread steps, the crashed threads a language declares (`Crash`), Lantana's language as a thread system (`ThreadSystem`) and fair scheduling of Lantana's threads (`Configuration.lean`), the history, the temporal registry, the sealed obligation-forest interface (`OblForest.lean`) and its derived rules, `lWP` (a least fixpoint) with its rules and lifting lemmas | `program_logic/` |
| `Lantana/Trace` | the state atom of trace properties (`StateAtom.lean`), step-indexed trace predicates, trace specifications `TrSpec`, guarantees `⊨ₜ` and their inference, the temporal formulas `alwaysI`/`untilI`/`finallyI`, the adequacy theorems | `trace/` |
| `Lantana/HeapLang` | HeapLang with labels and `chooseNat` (forked from Iris-Lean's), its laws, temporal laws and tactics (`lwp_pure`, `lwp_step`, `lwp_pures`, `lwp_bind`) | `lantana_heap_lang/` |
| `Lantana/Examples` | the case studies (below), a closed world `ExGF` for end-to-end theorems | `lantana_heap_lang/examples/` |

## Case studies (`Lantana/Examples`)

All are proved; the clients have end-to-end corollaries through the adequacy theorems.

- `Flag`, `FlagStable` (the flag stays set), `Nondet` (nested waits to a nondeterministic depth);
- `FlagFork` (`main_liveness_safety`: `main` eventually exits with 42 and is safe), `FlagClient`,
  `FlagStableClient`, `Handoff`, `HandoffClient`, `HandoffFlagStableClient`;
- `Coin` (a writer that waits twice for a fair coin before it sets the flag: `Coin.adequacy`,
  under fair scheduling and the coin's strong fairness; see `docs/fairness.md`);
- `CertDischarge` (a commitment discharged in a pre-step modality), `NonstrictMove` and
  `Paradox` (two rule variants shown unsound through adequacy, as class hypotheses);
- `TicketLock` (deletable, §7.1; release progress at trace level), `TicketLockMono` (starvation
  freedom with no hypothesis on `next`), `TicketLock2` and `TicketLock2Client`
  (starvation-free), `ExtendedInt`;
- `Queue` (§7.2: a queue protected by the ticket lock whose elements carry obligations;
  `release_progress`), `TaskQueue` (§7.3: a task queue run by a forked worker thread;
  `release_progress`), `TaskQueueClient` (a reentrant task;
  `TaskQueueClient.liveness_safety`) and `TaskQueueFlagStableClient` (the same over the stable
  flag; `taskQueueClient_flag_stays`).

`Lib`, `GhostMapP`, `LockLevel` and `World` (the closed world `ExFairGF Idx`, with `ExGF` at
no fairness assumption) are shared infrastructure.

## Correspondence with Rocq

Lean declarations carry `@[lantana_alias rocqName]`, which also creates a deprecated alias
`RocqLantana.rocqName` (search for a Rocq name with `#check RocqLantana.rocqName`); Rocq
declarations deliberately not ported are recorded with `#lantana_ignore rocqName "reason"`
(`Lantana/Std/Porting.lean`). Example files prefix their aliases with the Rocq file name when
Rocq reuses short names across files.

The correspondence refers to the Rocq development at commit `08838e2`. Lantana-Lean diverges
from it from the temporal layer (`Lantana/Temporal`) on: material with no Rocq counterpart
carries no alias, and only ported declarations are annotated. The generated table
[`docs/rocq-correspondence.md`](docs/rocq-correspondence.md) lists every alias (Rocq name, Lean
declaration, Lean file) and every ignored Rocq name with its reason, grouped by Lean module, with
summary counts. Regenerate it with `scripts/rocq-table.sh ""` (`scripts/RocqTable.lean` walks the
environment of `import Lantana`); given a checkout of the Rocq development as its argument, the
script instead groups the tables by Rocq file and adds a coverage report, the Rocq declarations
that are neither aliased nor ignored, which is no longer maintained.

## Naming

- Rocq's `oblP_*`, `witP_*`, `thP_*` and `parP_*` are `Obl.*`, `Wit.*`, `Th.*` and `Par.*`
  (`oblP_fuel` is `Obl.fuel`); `thP_kids i K` and `oblP_kids k K` are the notations `thKids i K`
  and `oblKids k K`.
- Names follow Iris-Lean's conventions (Mathlib's), not Rocq's: `docs/naming.md` states them and
  `scripts/naming/lint.sh` checks them.  Definitions are lowerCamelCase, and types and
  Prop-valued definitions UpperCamelCase (`untilI_done` is `untilIDone`, `obl_step` is
  `Model.Obligation.Step`); lemmas are snake_case over the Lean names (`guar_untilI_done` is
  `guar_untilIDone`, `reg_check` stays `reg_check`).
- Rocq's `trSpec_*`, `trI_*` and `tr_*` are in the namespaces `TrSpec`, `TrIProp` and `TrProp`
  (`trSpec_always` is `TrSpec.always`, `tr_exist` is `TrProp.exists`).
- A case study's names are in `Lantana.Examples.<File>`, without Rocq's module prefix
  (`Flag_set_spec` is `Examples.Flag.set_spec`, `flag_client_adequacy` is
  `Examples.FlagClient.adequacy`).
- `docs/rocq-correspondence.md` maps every Rocq name to its Lean name.

## Design (the main departures from Rocq)

- **One language per world**: languages are Iris-Lean's (`Language Expr State Obs Val`, at
  `Type`), with the evaluation contexts of `lWP` an Iris-Lean `EvContext Expr Ectx`, and the
  temporal ghost state determines the language; thread ids are list positions and pools are
  `List Expr`; `lWP` and traces ignore observations, and prophecies are dropped.
- **Evaluation contexts are declared**: a step of `lWP` quantifies over the contexts `K : Ectx`
  of the `EvContext` that the language declares, as a Rocq language carries its type of
  contexts. Every language has one to declare (`Ectx := Unit` for a language without contexts),
  so the logic does not need an `EctxLanguage`. It does not quantify over every function with
  `Language.Context K`, the contexts of Iris-Lean's `wp_bind`: `docs/program-logic.md`, §2.1.
- **The obligation model** keeps Rocq's rules but not its ghost layout: owners are read from the
  obligation map (no owner ghost state), there is no boolean state flag, the per-thread maps are
  folded into the forest invariant, and ordinal-valued cells live under per-obligation ghost
  names (Iris-Lean's ghost maps store `Type`-valued data only). The interface
  `ProgramLogic/OblForest.lean` seals the model: its predicates are irreducible definitions with
  unfolding lemmas, and nothing outside the model unfolds them.
- **Fixed concrete choices**: the fair-scheduler bound `η a := ω ×ⱼ a +ₕ ω` and fuel `Ordinal.{1}`
  instead of classes; fairness counters are an explicit sequence instead of a coinductive
  predicate, read under a schedule the adequacy proof chooses by the fair-labelling theorem of
  `Lantana/Temporal/Fairness/FairLabel.lean`; `always` reads a single formula and safety is
  derived from the generalised single step `run_step`.
- **Allocation exposes ghost names**: the ghost-state classes are too large for the existential
  property of the step index, so allocation lemmas return records of names from which the
  instances are rebuilt (used by both adequacy theorems).
- **Guarantee inference** is split into inference (`GuarOf`, an output parameter) and checking
  (`IntoGuar`) by instance search; existentials are ghost or trace-visible by their type.

## Documents

All documents live in `docs/`:

- [`docs/paper-correspondence.md`](docs/paper-correspondence.md): the Lean name of each item of
  the paper, after the Rocq development's `PAPER.md`.
- [`docs/rocq-correspondence.md`](docs/rocq-correspondence.md): the generated Rocq↔Lean table
  (above).
- [`docs/temporal.md`](docs/temporal.md): the temporal layer, traces and trace properties,
  thread systems, and the structure of the attempt–grant theory of fairness.
- [`docs/model.md`](docs/model.md): the obligation model behind the sealed interface: the
  forest and its invariant, the node of a thread, the model update and the rounds of a step,
  and the differences with the Rocq development.
- [`docs/program-logic.md`](docs/program-logic.md): configurations, thread steps and activity,
  `lWP` and its step, the lifting lemmas, HeapLang's laws and the step tactics.
- [`docs/adequacy.md`](docs/adequacy.md): the registry and the temporal formulas, guarantees
  and records, the rules that discharge untils (one, a set, a forest), the structure of the
  adequacy proof, and the crash test.
- [`docs/activity.md`](docs/activity.md): overview of crashed threads: how a language declares
  them, the node of a thread in three pieces, and what a step that crashes a thread must do.
- [`docs/fairness.md`](docs/fairness.md): declared fairness assumptions and fairness witnesses:
  the counts of the grants, the witnesses and their credits, what a step must say, adequacy
  under the assumptions, and the limits.
- [`docs/performance.md`](docs/performance.md): where the build time goes, by layer, module and
  declaration, and how to measure it (`scripts/profile.py`).
- [`docs/iris-lean-proposal.md`](docs/iris-lean-proposal.md): changes to Iris-Lean that would
  remove code Lantana-Lean had to copy or work around.
- [`docs/naming.md`](docs/naming.md): the naming conventions (Iris-Lean's, which are Mathlib's,
  and the choices specific to Lantana), the lint that checks them, and the renaming that
  aligned the library with them.

## Credits

Lantana-Lean reimplements the Rocq development, whose README credits the sources of some of its
parts; the Lean counterparts come from them through it:

- HeapLang from Iris's HeapLang, here through a fork of Iris-Lean's;
- the lifting lemmas and the `lWP` notations from Iris, here after Iris-Lean's (whose language
  interface Lantana uses directly), and `ProgramLogic/WeakestPre.lean` follows the structure of
  Iris's weakest precondition;
- fancy updates, invariants, satisfiability and invariant locations from Transfinite Iris, and
  the relational updates and later credits from the artifact of *Later Credits* (Spies et al.,
  ICFP 2022);
- ordered commutative monoids and the bank and bounded-credit cameras from the Lilo and FOS
  developments.

The files adapted from or based on Iris-Lean say so in their headers (see *License*).

## License

Lantana-Lean is licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)); [`NOTICE`](NOTICE)
gives the attributions. It reimplements the Rocq development of Lantana (3-clause BSD license),
whose notice `NOTICE` reproduces. Twenty files are adapted from or based on files of Iris-Lean
(Apache 2.0): the header of each names the Iris-Lean file, reproduces its copyright notice and
authors, and says that the file was modified. To list them:

```
grep -rlE "^(Adapted from|Based on|The section .* is adapted from) " Lantana
```
