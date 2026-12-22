# Lantana in Lean

A Lean 4 reimplementation of *Lantana*, a concurrent separation logic for liveness
("Decoupling Liveness Obligations from Threads in the Lantana Concurrent Separation Logic",
POPL 2027), in a separation logic without step-indexing and without a later modality. Lantana
is built on the package `NoStepIndex` (`no-step-index/`, see
[`no-step-index/README.md`](no-step-index/README.md)): its propositions are the package's at
universes shifted by two (`Lantana/IProp.lean`), and its invariants, masked updates and codes
are the package's. A library of HeapLang is written at a *signature* `S : Sig`
(`Lantana.HeapLang.Sig`), which fixes the ghost state, the fair choices and the rank of a
development, with the signature's words and notation; a closed example instantiates it at a
closing signature such as `heapSig` ([`docs/interface.md`](docs/interface.md)).
[`docs/paper-correspondence.md`](docs/paper-correspondence.md) gives the Lean name of each item of
the paper.

- Lean `v4.34.1`; depends on the `Iris/` package of
  [dongjaelee1/iris-lean](https://github.com/dongjaelee1/iris-lean), branch `transfinite`
  (step index `Iris.SI := Ordinal.{3}`), for its resource algebras, the `BI` interface, the
  proof mode, HeapLang and the definition of a language, and through it on its `Ordinals`
  package. The library `NoStepIndex` is in the same Lake package.
- Lantana-Lean began as a reimplementation of the Rocq development of Lantana,
  [dongjaelee1/liveness](https://github.com/dongjaelee1/liveness), and has diverged from it: the
  two share the logic of the paper, not their statements. [`docs/rocq.md`](docs/rocq.md) names
  the revision and says what is shared and what differs.
- The development is free of `sorry`, `admit` and `axiom`; its theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`.

## Build and check

    scripts/check-all.sh [--package] [threads]

runs the checks of the code on the tree, in this order, and stops at the first that fails
(`threads` sets `LEAN_NUM_THREADS`, by default 8):

1. build: `lake build --wfail Lantana NoStepIndex LantanaTest`, the library with its examples,
   the package and the tests, with warnings, Iris-Lean's linters among them, as errors;
2. audit: `scripts/audit.sh`, no `sorry`, `admit`, `axiom` or `native_decide`, and no option
   outside the list of the audit;
3. layering: `scripts/check-imports.sh`, the layers in the order of "Layout", the two rules that
   bind Lantana to the package, and the root modules that list every file;
4. tests: `lake test`;
5. statements: `scripts/check-statements.sh`, the closed statements are those of the base
   `scripts/statements/` (`--update` rewrites the base, in the commit that changes a statement);
6. axioms: `lake env lean --run scripts/Axioms.lean`, no declaration of `Lantana` or
   `LantanaTest` is an axiom, uses `sorry`, or depends on an axiom other than `propext`,
   `Classical.choice` and `Quot.sound`; the main theorems exist, are listed in "Main theorems"
   in the same order, and each budgeted twin has its original's statement;
7. naming: `scripts/naming/lint.sh`, the conventions of `docs/naming.md`.

With `--package` it then runs the package's own checks, `no-step-index/scripts/check-all.sh`.
The other tools under `scripts/`:

- `scripts/check-guide.py`: the file map `docs/review-guide.md` lists every Lean file of
  `Lantana/` and `LantanaTest/` once, with its length; `scripts/gen-guide.py` writes the map,
  keeping the text written by hand between its markers.
- `scripts/check-citations.py`: the paths, Lean names and sections that `README.md`, the
  documents of `docs/` and the comments cite exist; `scripts/citations-allow.txt` lists the
  words it does not read as names, and `--comments` checks the names in the comments too.
- `scripts/profile.py`: the elaboration time of each module of the library and of the package,
  with the totals per layer, the critical path and the slowest declarations.
- `scripts/naming/`: the naming lint (`lint.sh`, `lint.py`, `Dump.lean`) and the tools for
  renaming (`rename.py`, `captures.py`); `docs/naming.md` describes them.
- `scripts/layers.py`: the layers of `scripts/check-imports.sh`, for `gen-guide.py` and
  `profile.py`.
- `scripts/Statements.lean`: the dump of the closed statements that `check-statements.sh`
  compares, and of what each reaches.

`check-all.sh` does not run `check-guide.py` and `check-citations.py`.

## The logic

A liveness obligation is a resource that must eventually be discharged. Obligations form a
forest: every live obligation has a parent, which is a thread or another obligation. Each step of
a thread burns a unit of fuel of every obligation in its bill, and fuel is an ordinal measure, so
on a fair behavior no obligation stays assigned forever. Temporal formulas are tied to
obligations: `untilI s N k q p p'` says that `p` holds until `p'`, and `p'` comes because `k`
must be discharged. Lean names are in the namespace `Lantana`, and files in `Lantana/`.

| Concept | Lean | File |
|---|---|---|
| Propositions with ghost state and a basic update, the masked update and invariants of the package, ranks `Ordinal.{2}`, no later modality | `iProp B GF`, `fupd`, `HasRank P r` | `Lantana/IProp.lean`, `no-step-index/` |
| The signature of a development, its words, codes and closing signatures (`docs/interface.md`) | `Sig`, `S.iProp`, `S.Code`, `S.Know`, `code(…)`, `Code.Means`, `HasCode`; `heapSig` | `Lantana/HeapLang/Sig/Basic.lean`, `Lantana/HeapLang/Sig/Standard.lean` |
| The thread-local judgment, a greatest fixed point over a call specification and two coinduction hypotheses; at a signature, the judgment and the triple | `glwp β d J r g i E e Φ`, `plwp`, `glwp_cofix`; `LWP e @ G ; i ; E {{ Φ }}`, `l{{ P }} e @ i l{{ x, RET w; Q }}` | `Lantana/ProgramLogic/WeakestPre/WeakestPre.lean`, `Lantana/HeapLang/Sig/Triple.lean` |
| Libraries as call specifications, their calls and their closing | `LCallSpec`, `LCallSpec.triples`, `LCallSpec.glwp_call_triples`, `LCallSpec.plwp_close`, `LCallSpec.plwp_link` | `Lantana/ProgramLogic/WeakestPre/CallSpec.lean`, `Lantana/ProgramLogic/WeakestPre/Call.lean`, `Lantana/Extensions/ProgramLogic/WeakestPre/Link.lean` |
| Claims about code and the knowledge that holds them; at a signature, stored functions as triple claims | `LClaims`; `known(…)`, `Sig.known_intro_pure_step_triple`, `Sig.known_cofix_map_pure_step_triple` | `Lantana/ProgramLogic/Knowledge/Claims.lean`, `Lantana/HeapLang/Sig/Claims.lean` |
| The predicates of obligations and their rules | `Obl.*`, `Wit.*`, `Th.*`, the children `Par.kids p K` (`thKids i K`, `oblKids k K`), the bill `thCarriers i D` that a step of thread `i` pays for, the running handle `thActive i` | `Lantana/ProgramLogic/Obligations/` |
| The model update, which changes obligations and witnesses | `mupd`; at a signature `\|={E₁,E₂}=>m P` | `Lantana/ProgramLogic/ModelUpdate/Defs.lean`, `Lantana/HeapLang/Sig/Notation.lean` |
| The obligation model behind the predicates: the forest and its invariant, the model update, the rounds of a step (`docs/model.md`) | `Model.OPreds` | `Lantana/Model/` |
| Declared fairness assumptions, and fairness witnesses with which a thread waits for a grant of its environment | `Fairness.Assumptions`, `Fair.count f e`, `Fair.granted f e`, `Fair.wit k f e`, `Fair.wit_alloc`, `step_progress`; in HeapLang `FairChoices`, `glwp_chooseNat_fair` | `Lantana/ProgramLogic/Fairness.lean`, `Lantana/ProgramLogic/Obligations/Forest.lean`, `Lantana/HeapLang/Fairness.lean` |
| Trace properties, with LTL on traces; fairness over them, and fair scheduling as the strong fairness of each thread's scheduling action | `TrProp`, `□ₜ` `◇ₜ` `○ₜ` `Uₜ`, entailment `R ⊆ T`; `Fairness.Action.strongFair`, `Fairness.Sched.strongFair`, `fairScheduling` | `Lantana/Temporal/Trace.lean`, `Lantana/Temporal/TracePropRules.lean`, `Lantana/Temporal/Fairness/` |
| Guarantees: whenever `P` holds, the rest of the run satisfies the trace property `T`, at a level `s` | `guarAt`; at a signature `P ⊨ₜ[s] T`, inferred by `GuarOfAt`, checked by `IntoGuarAt` and `guar_check` | `Lantana/ProgramLogic/Record.lean`, `Lantana/ProgramLogic/GuaranteeRules.lean`, `Lantana/ProofMode/Guarantee.lean` |
| Temporal formulas, propositions with guarantees, over codes | `alwaysI s N p`, `alwaysIAs s N p T`, `untilI s N k q p p'`, `finallyI s N k q p'`; their rules `Level.untilI_discharge`, … | `Lantana/ProgramLogic/Formula/Temporal.lean`, `Lantana/ProgramLogic/Formula/TemporalRules.lean`, `Lantana/HeapLang/Sig/Temporal.lean` |
| Adequacy: over the general layer, at a theory of a level, and at a signature of HeapLang | `plwp_adequacy_temporal`, `plwp_adequacy_safety`; `Theory.plwp_adequacy_temporal`; `Sig.plwp_adequacy_temporal`, `Sig.plwp_adequacy_temporal_main`, … | `Lantana/ProgramLogic/Adequacy/`, `Lantana/ProgramLogic/Formula/Adequacy.lean`, `Lantana/HeapLang/Sig/Adequacy.lean` |
| HeapLang: the language, its laws, and points-to and thread termination as atoms of trace properties | `glwp_load`, `glwp_store`, `glwp_fork`, …; `pointsToTr`, `exits v @ i` | `Lantana/HeapLang/PrimitiveLaws.lean`, `Lantana/HeapLang/TemporalLaws.lean` |
| Budgets: specifications that name no measure (`docs/budget.md`) | `Budget.unit D L d`, `Budget.IsFund`, `gas_step`, `gas_unit` | `Lantana/Budget/Core/`, `Lantana/Budget/HeapLang/Tactics.lean` |

The two adequacy theorems over the general layer (`docs/adequacy.md`, §5.1):

- `plwp_adequacy_temporal`: if the initial threads have judgments and a resource `P` guarantees
  a trace property `T` at some level `s` (`P ⊨ₜ[s] T`), then every behavior with fair scheduling
  from the initial configuration on which the declared fairness assumptions hold satisfies `T`.
  A run records, at each position, the configuration and the events of the step into it.
  `fairScheduling` is the strong fairness of each thread's scheduling action, enabled where the
  thread is active and granted at its step; traces carry no scheduled-thread label, and the
  adequacy proof chooses the schedule. A thread is active when it is in the pool, not finished
  and not crashed; a language declares its crashed threads (`Crash`, `docs/activity.md`), and
  HeapLang has none. A language instance declares its fairness assumptions
  (`Fairness.Assumptions`, `docs/fairness.md`); with none declared, the hypothesis is trivial.
- `plwp_adequacy_safety`: on such behaviors, always, no thread is stuck and a terminated initial
  thread satisfies its postcondition.

At a theory of a level the updates of the premise are at what is known and the judgments of the
threads call nothing (`Theory.plwp_adequacy_temporal`); at a signature of HeapLang the premise
starts from the initial resources of the run (`Sig.plwp_adequacy_temporal`), and for one main
thread from its running handle, its empty children and bill, the counts of the fair choices and
the heap (`Sig.plwp_adequacy_temporal_main`; `docs/interface.md`, §9).

## Using Lantana

A library states triples at a variable signature, in the signature's notation. The flag's `set`
discharges the obligation `k` of the flag at `l` (`Lantana/HeapLang/Lib/Flag.lean`):

```lean
theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}
```

The steps of thread `i` are paid by its bill `D`, with the fuel `μ` of each obligation of `D`; the
specification takes `k` from the children `K` of its parent `p` and discharges it. A client fixes
its measure from the callee's and applies the triple by `lwp_apply`; the first lines of the proof
of `setClient_spec` (`LantanaTest/HeapLang/Lib/Flag.lean`), whose statement is `set_spec`'s at
`setClient`:

```lean
  obtain ⟨μ, hset⟩ := Flag.set_spec (S := S)
  refine ⟨4 + μ, fun i D l k ℓ p K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold setClient
  lwp_pures
  lwp_apply hset i D l k ℓ p K $$ [$HD $Hfs $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
```

[`docs/usage.md`](docs/usage.md) says how to write a library, its clients, a closed example, a
library with its own ghost state and a budgeted twin, in the order an author meets them;
[`docs/interface.md`](docs/interface.md) says what the signature and its words are. What a proof
needs, where to start, and the shortest example that does it (the names of the libraries are
relative to `Lantana.HeapLang`, those of the examples of HeapLang to
`Lantana.HeapLang.Examples`):

| What the proof needs | Start with | Shortest example |
|---|---|---|
| A specification of ordinary code | the triple, the bill `thCarriers i D` and fuel `Obl.fuel g ℓ μ`; HeapLang's laws and tactics (`lwp_pures`, `lwp_bind`, `lwp_apply`) | `Flag.set_spec` |
| Creating, passing on and discharging obligations; waiting for one | `Obl.new` and the children `Par.kids p K` in a model update `\|={E}=>m`; the witnesses `Wit.*`, and `Wit.layer_ind`, which exchanges each credit of an awaited obligation for fuel until the awaited fact holds | `Flag.wait_spec`; `FlagFork.main_spec` |
| A loop | `lwp_cofix as IH generalizing …` (`glwp_cofix`) | `LantanaTest/HeapLang/Loops.lean`; `Handoff.receive_spec` |
| Temporal formulas | `Level.alwaysI_alloc`, `Level.untilI_alloc`, `Level.untilI_discharge`, `Level.finallyI_alloc`, `Level.finallyI_discharge_mupd` | `Flag.isFlag_init`; `FlagFork.main_pre` |
| A trace property of the initial resources | `P ⊨ₜ[s] T`, inferred by `GuarOfAt`, checked by `guar_check` | `FlagFork.guar_mainRes` |
| The closed theorem | `Sig.plwp_adequacy_temporal_main`, `Sig.plwp_adequacy_temporal_safety_main` at a closing signature | `FlagFork.main_liveness_safety` |
| A library with its own ghost state, and a resource its client chooses | membership in the signature's base (`GhostMapIn`, `Component`), the resource a code `R` with `[R.Means P]` | `TicketLock2.release_spec`; `TicketLock2Client.clientSig` |
| Storing code | a claim `known(…)`, from the first step of the code (`Sig.known_intro_pure_step_triple`); the stored tasks `Task.knownRuns`, `Task.isTask` (below, "Stored code") | `Flag.set_known`; `Handoff.send_spec` |
| Code that stores itself | `Task.knownRuns_cofix`, `Sig.known_cofix_map_pure_step_triple` | `TaskQueueClient.decrReentrant_spec`; `Callback.task_known` |
| A library as a call specification, and its closing | `LCallSpec.triples`, `LCallSpec.glwp_call_triples`, `LCallSpec.plwp_close_triples` (below) | `LantanaTest/HeapLang/Sig/CallSpec.lean` |
| Fairness of the environment | `Fairness.Assumptions`, `Fair.count`, `Fair.wit_alloc_of_count`, `Fair.fuels_ind`; in HeapLang `FairChoices` and `glwp_chooseNat_fair` | `Coin.adequacy` |
| Fairness owned by threads | `Fairness.OwnedActions` and the lifting lemmas `_owned` (`Lantana/ProgramLogic/WeakestPre/OwnedActions.lean`) | `LantanaTest/ProgramLogic/WeakestPre/OwnedActions.lean`; `Lantana/ToyMach/Fairness.lean` |
| Threads that crash, alone or together | a language's `Crash`, `glwp_lift_step_nodes_si`; the crash registry: `CrashRegistry.Spec`, `crash_open`, `crash_close` | `Lantana/Examples/CrashWorker/`; `Lantana/Examples/CrashGroup/` |
| Steps that emit events | the events so far in the state interpretation; `guarAt_stateEvents` or the class `StateEventsFact` | `Lantana/Examples/Events/` |
| A specification that names no measure | `Budget.unit D L d`, the tactics `gas_step`, `gas_pures`, `gas_fuel`, `gas_unit` | `Lantana/Budget/HeapLang/Examples/FlagFork.lean` |
| A new language | Iris-Lean's `Language` and `EvContext`, a `Crash` and a `Fairness.Assumptions` instance, the lifting lemmas | `Lantana/Examples/Events/Lang.lean`; with crashes `Lantana/Examples/CrashWorker/Lang.lean` |

Measures and budgets. A specification of a library asks fuel of a measure that its proof chooses
(`∃ μ : Measure, …`), as the paper does, and the main theorems are stated so. A budgeted
specification asks one unit `Budget.unit D L d` of a depth in place of the measure, so that a
caller never learns a measure and a proof never adds measures up (`docs/budget.md`). Every library
and every example of HeapLang but `Callback` has a budgeted twin under `Lantana/Budget/HeapLang/`,
and so has the toy machine (`Lantana/Budget/ToyMach/`).

### Closing against a call specification

Call specifications live at the general layer. A call specification `J : LCallSpec B GF Expr Val`
gives operations that a thread calls without running them, and a client is a judgment against
`J` (`docs/program-logic.md`, §2.4). `LCallSpec.triples` builds one from triples, a client calls
it by `LCallSpec.glwp_call_triples`, and the client closes against implementations of the
operations: `LCallSpec.plwp_close` for one step of each call against `J`,
`LCallSpec.plwp_close_union` and `LCallSpec.plwp_close_family` for parts that call each other, and,
with the frame of the library's handles and invariants, `LCallSpec.plwp_link` and
`LCallSpec.plwp_close_triples` (`Lantana/Extensions/ProgramLogic/WeakestPre/Link.lean`).
`LantanaTest/ProgramLogic/WeakestPre/Call.lean` and
`LantanaTest/Extensions/ProgramLogic/WeakestPre/Link.lean` test the rules.

At a signature the calls of the judgment at a knowledge `G` are the claims of `G`, and the
libraries of HeapLang state triples, not call specifications.
`LantanaTest/HeapLang/Sig/CallSpec.lean` joins the two: the flag's `set` and `wait` as call
specifications by triples (`setSpec`, `waitSpec`), a client that calls both (`setWait_spec`), and
its closing into a judgment at the signature (`flagSpec_close`, by
`LCallSpec.plwp_close_triples`).

### Stored code

Code that one thread leaves for another in an invariant is a claim. The judgment of a signature
fits at the rank of the signature's bound, and at no smaller rank in general, since it opens the
invariants of the signature's rank, so it is not a leaf of a code (`docs/program-logic.md`,
§2.3). A claim is a datum that a code holds, whose meaning at a knowledge is the triple of the
code's runs: a stored function is known from its first step and the judgment of the reduct at
every generated knowledge (`Sig.known_intro_pure_step_triple`), and a claim whose proof needs
itself, or a family of claims, by coinduction (`Sig.known_cofix_map_pure_step_triple`;
`docs/interface.md`, §6). The stored tasks of HeapLang (`Lantana/HeapLang/Lib/Task.lean`) are
the claims of a task's runs, `Task.knownRuns` and, with the layer and the measure hidden,
`Task.isTask`; the hand-off and the task queue store them (`Handoff.send_spec`,
`TaskQueue.putTask_spec`), and the reentrant task of `TaskQueueClient` is known by
`Task.knownRuns_cofix`.

## Proving a liveness property

`Lantana/HeapLang/Examples/FlagFork.lean` follows these steps for the program `main` of the
paper's §2, which forks a thread that sets a flag and waits for the flag.

1. Specify each function with triples at a variable signature. The preconditions hold the bill
   `thCarriers i D` of the thread and fuel `Obl.fuel g ℓ μ` for each obligation `g` of the bill;
   a specification that creates or discharges an obligation also holds the children
   `Par.kids p K` of its parent `p`, a thread or an obligation (`Flag.init_spec`,
   `Flag.set_spec`, `Flag.wait_spec`, and `FlagFork.main_spec`).
2. In the proofs, create obligations (`Obl.new`) and temporal formulas (`Level.alwaysI_alloc`,
   `Level.untilI_alloc`) inside model updates `|={E}=>m`, and discharge an until once its right
   formula holds (`Level.untilI_discharge`, `Level.finallyI_discharge_mupd`).
3. In the premise of the main thread (`FlagFork.main_pre`), allocate its commitments as finallys,
   give a resource `P` with a guarantee `P ⊨ₜ[s] T` (`FlagFork.guar_mainRes`, by `guar_check`),
   apply the specification at the empty context, and end the thread (`Sig.terminate_finally`).
4. Show that the guarantee implies the trace property of interest
   (`FlagFork.gMain_external_subset`), and apply `Sig.plwp_adequacy_temporal_main` at the closing
   signature `heapSig` (`FlagFork.main_adequacy`). `Sig.plwp_adequacy_temporal_safety_main` gives
   safety in the same way (`FlagFork.main_safety_adequacy`), and `FlagFork.main_liveness_safety`
   states both.

## A closed signature

Every statement of a library and of an example is proved at a variable signature, and a closed
statement is an instance of one at a closing signature, an `abbrev`. `heapSig` at its defaults
has no fair choice, no resource of its own and the rank `ω`; a development names only what it
adds: its fair choices (`heapSig (Idx := Unit)` with a `FairChoices` instance, `Coin.coinSig`),
its resources by universe (`heapSig (ExtRes := …)`, `heapSig (ExtRes₁ := …)`,
`heapSig (ExtRes₂ := …)`, `TicketLock2Client.clientSig`), its ghost constructor, nodes, asks and
rank (`Lantana/HeapLang/Sig/Standard.lean`). The proofs stay at `{S : Sig}` because instance
search does not find a library's instances at a closed signature (`docs/interface.md`, §1). The
examples of small languages in `Lantana/Examples/` close at the language-neutral standard core,
`Lantana.Standard`.

## Main theorems

The main theorems are the list `mainTheorems` of `scripts/Axioms.lean`, which prints the axioms
of each (`propext`, `Classical.choice` and `Quot.sound`) and checks that this section names the
same theorems in the same order. The names of the examples of HeapLang are relative to
`Lantana.HeapLang.Examples`, those at a theory to `NoStepIndex.Formula`, the other names to
`Lantana`; the limit is a test. The closed theorems hold on every behavior from the initial
configuration with fair scheduling. Each main theorem of an example of HeapLang but `Callback`,
and the toy machine's theorem, has a budgeted twin (`docs/budget.md`) with its statement, in the
namespace `Budgeted` of the original.

- `Theory.plwp_adequacy_temporal`: at a theory of a level, every fair run satisfies the trace
  property that a resource guarantees, when from the initial resources the updates at what is
  known give the state interpretation, that resource and the judgments of the threads.
- `Theory.plwp_adequacy_temporal_notStuck`: the same, and no thread is ever stuck.
- `HeapLang.Sig.plwp_adequacy_temporal`: at a signature of HeapLang, every fair run from a
  configuration satisfies the trace property that the initial resources of the run guarantee,
  under the model update of what is known, beside the judgments of the threads.
- `HeapLang.Sig.plwp_adequacy_temporal_safety`: the same, and no thread is ever stuck and a
  terminated thread satisfies its pure postcondition.
- `HeapLang.Sig.plwp_adequacy_temporal_main`: the temporal adequacy at a signature for one main
  thread, from the resources of that thread.
- `HeapLang.Sig.plwp_adequacy_temporal_safety_main`: temporal adequacy and safety for one main
  thread.
- `ToyMach.toy_theorem`: the toy machine is never stuck, its events are always well formed, the
  primary never holds the reservation while the power is on, and in each era the secondary halts
  and every byte sent is emitted, or the power goes off.
- `HeapLang.TicketLockMono.aliveFairLock_starvationFree`: a ticket lock that cannot be deleted
  and whose guarantee records that `next` never decreases is starvation free.
- `HeapLang.TicketLock2.fairLock_starvationFree`: the second ticket lock is starvation free.
- `HeapLang.Queue.release_progress`: every operation that takes the queue's lock releases it.
- `FlagFork.main_liveness_safety`: the main thread returns 42 and, from some point on, a location
  is always `0` until `1`, or `1`; no thread is ever stuck.
- `FlagClient.liveness_safety`: the flag is always `0` until `1`, or `1`, the writer returns `()`
  and the reader returns `1`; no thread is ever stuck.
- `FlagStableClient.flagClient_liveness_safety`: the same over the stable flag, which once `1`
  stays `1`.
- `Coin.adequacy`: under the coin's strong fairness, a writer that waits twice for the coin sets
  the flag.
- `Nondet.adequacy`: a main thread that waits on flags nested to a depth chosen with no fairness
  assumption returns `1`.
- `CertDischarge.liveness_safety`: a commitment discharged in the model update before the store
  that destroys its content, with temporal formulas nested in that content, is kept.
- `HandoffClient.liveness_safety`: the task sent through a hand-off cell sets a flag, and the main
  thread returns `1`.
- `HandoffFlagStableClient.handoffClient_liveness_safety`: the same over the stable flag.
- `TaskQueueClient.liveness_safety`: a reentrant task in the task queue sets a flag, the main
  thread returns `1`, and the queue's lock makes release progress.
- `TaskQueueFlagStableClient.taskQueueClient_liveness_safety`: the same over the stable flag.
- `TicketLock2Client.ticketLockClient_liveness_safety`: the main thread returns 42 and makes a
  starvation-free ticket lock.
- `TicketLock2Contended.contendedClient_liveness_safety`: the same, with a forked worker that
  contends for the lock.
- `Callback.liveness_safety`: a callback stored in the cell that it reads returns `()`.
- `LantanaTest.Limits.NonstrictMove.unsound`: a variant of the move rule, assumed, proves `False`
  through adequacy.
- `Events.adequacy`: the events so far of a counter whose steps emit events.
- `CrashWorker.adequacy`: a worker that a killer crashes eventually finishes or is crashed.
- `CrashWorker.revive_adequacy`: the same with a reviver.
- `CrashGroup.adequacy`: of two workers that one step crashes together, each eventually returns
  or the state is `false`.

## Limits

`LantanaTest/Limits/` holds the limits of the logic that Lantana shows with a closed theorem. In
`LantanaTest/Limits/ProgramLogic/NonstrictMove.lean`, a variant of the move rule
(`Obl.move`) whose new parent's witness layer is at most, not strictly below, the layer of the
fuel paid (`OblMoveNonstrict`) gives a loop that creates an obligation at each pass a
specification (`loop_spec`); adequacy then gives "eventually `False`" (`unsound`), and the run of
the loop is a fair behavior, so the rule is absurd (`absurd`). The rule is a hypothesis of the
theorems, never an axiom.

The limits of the propositions are the package's, with their witnesses (`no-step-index/README.md`).
Two shape Lantana: the handle of an invariant at a label of rank `r` does not fit at `r`
(`not_fits_invAt`, `no-step-index/NoStepIndex/Model/Inv/Limits.lean`), so the judgment of a
signature, which opens the invariants of the signature's rank, fits at the rank of its bound
(`fits_plwp`) and is not stored in a code ("Stored code"); and a masked update under the top rank
to `False` fits at no rank (`not_fits_fupd_top`). A fairness assumption whose grants are a
condition on the state is sound and not practical (`docs/fairness.md`, §7).

## Not done

- No check pins a theorem to fewer axioms than the three standard ones: `scripts/Axioms.lean`
  checks every declaration against the three.
- The closed theorem of `Callback` has no budgeted twin.

## Layout

| Path | Contents |
|---|---|
| `Lantana/` | the library `Lantana`, one directory per layer, in the order of `scripts/check-imports.sh` (below) |
| `LantanaTest/` | the tests, whose directories follow those of the library, and `LantanaTest/Limits/`; `LantanaTest.lean` imports them and `lake test` builds them |
| `no-step-index/` | the package `NoStepIndex`, a separation logic without step-indexing, with its own layout, theorems and checks ([its README](no-step-index/README.md)) |
| `scripts/` | the checks and tools of "Build and check" |
| `docs/` | the documents (below) |

The layers of `Lantana/`, from the bottom. `Lantana.lean` reaches every file through the root
modules of the directories, and every file is in [`docs/review-guide.md`](docs/review-guide.md).

| Directory | Contents |
|---|---|
| `Lantana/Init.lean` | the module that every module imports, for one environment of attributes, notations and linters |
| `Lantana/Prelude/` | identifiers, finite maps, lists of finite sets, ordinals, facts on standard types, big separating conjunctions over any BI |
| `Lantana/Temporal/` | traces, trace properties and their rules, leads-to, thread systems, fairness; independent of the language and of Iris |
| `Lantana/Algebra/` | measures, ordered monoids, the cameras of fuel, credits and monotone knowledge |
| `Lantana/Upstream/` | laws of the package that it does not state, in its namespace |
| `Lantana/IProp.lean` | the package's propositions at Lantana's universes |
| `Lantana/Lib/` | the ghost libraries in the base: the package's at Lantana's universes, and Lantana's own |
| `Lantana/Model/` | the obligation model: obligations, witnesses, the forest and its steps, their ghost state, the model update, the rounds of the forest, fitting |
| `Lantana/ProgramLogic/` | languages and runs, obligations and the model update, the trace layer, the judgment and its rules, claims and knowledge, adequacy, the formula layer at a level |
| `Lantana/ProofMode/` | the binders of `code(…)`, coinduction of the judgment, the inference of guarantees, the proof mode of temporal formulas |
| `Lantana/Extensions/` | off the critical path: the crash registry, linking, the guarantees of fixed points, guarantees in ghost state |
| `Lantana/Budget/Core/` | budgets, generic in the language: depths, costs, units, funds and gas |
| `Lantana/HeapLang/` | HeapLang with labels and `chooseNat`, its fair choices, its laws and tactics, its signature (`Sig/`), its libraries (`Lib/`) and its closed examples (`Examples/`) |
| `Lantana/ToyMach/` | a toy machine whose threads crash together at a power cut, its signature, and its verified system (`System/`) |
| `Lantana/Budget/HeapLang/`, `Lantana/Budget/ToyMach/` | part of their language: the size of HeapLang code, its claims paid by units and its gas tactics, the rules of the toy machine with units, and the budgeted twins |
| `Lantana/Budget.lean`, `Lantana/Examples/` | above both languages: the entry of the budget tree; small languages over the general layer, closed at the standard core (events, a crashing worker, a crashing group) |

## Case studies

All are proved, at a variable signature, and the examples have closed theorems through the
adequacy theorems ("Main theorems"). The libraries, in `Lantana/HeapLang/Lib/`, in the namespaces
`Lantana.HeapLang.<Library>`:

- `Flag` (a location set once, whose setter discharges an obligation), `FlagStable` (the flag
  stays set), `FlagSpec` (the flag as its clients use it, a structure);
- `Task` (stored tasks, the claims of their runs), `Handoff` (a cell through which a thread hands
  a task to another);
- `TicketLock` (release progress at the level of traces: `TicketLock.aliveFairLock_releaseProgress`,
  `TicketLock.releaseProgress_starvationFree`), `TicketLockMono` (starvation freedom with no
  hypothesis on `next`: `TicketLockMono.aliveFairLock_starvationFree`), `TicketLock2`
  (starvation-free, with an obligation per ticket: `TicketLock2.fairLock_starvationFree`),
  `ExtendedInt` (the integers with `±∞` and their comparison);
- `Queue` (a queue under the ticket lock whose elements carry obligations:
  `Queue.release_progress`), `TaskQueue` (a queue of tasks run by a forked worker).

The examples, in `Lantana/HeapLang/Examples/`, in the namespaces
`Lantana.HeapLang.Examples.<File>`, each with a closed theorem:

- `FlagFork` (the paper's §2), `FlagClient`, `FlagStableClient`, `Nondet` (nested waits to a
  nondeterministic depth);
- `HandoffClient` (the paper's §5.2), `HandoffFlagStableClient`;
- `Coin` (a thread that waits for a fair coin; `docs/fairness.md`);
- `CertDischarge` (a discharge before a store, with temporal formulas nested in the content);
- `TaskQueueClient` (a reentrant task, the paper's §7.3), `TaskQueueFlagStableClient`;
- `TicketLock2Client`, `TicketLock2Contended` (two threads that contend for the lock);
- `Callback` (a callback that stores itself).

The budgeted twins, in `Lantana/Budget/HeapLang/Lib/` and `Lantana/Budget/HeapLang/Examples/`, in
the namespaces `<original>.Budgeted`: every library and every example but `Callback`
(`docs/budget.md`). The toy machine, `Lantana/ToyMach/` with its system in `Lantana/ToyMach/System/`
and its twin in `Lantana/Budget/ToyMach/` (`docs/toymach.md`). In `Lantana/Examples/`:

- `Events/`: a counter whose steps emit events;
- `CrashWorker/`: a worker that a killer crashes and a reviver revives;
- `CrashGroup/`: a group of workers that one step crashes together, on the crash registry.

## Naming

Names follow Iris-Lean's conventions (Mathlib's): `docs/naming.md` states them and
`scripts/naming/lint.sh` checks them. Definitions are lowerCamelCase, types and Prop-valued
definitions UpperCamelCase, and lemmas snake_case over the names of the definitions. The
predicates of obligations have short namespaces: `Obl.*`, `Wit.*`, `Th.*`, `Par.*` and `Fair.*`.
HeapLang's signature is `Lantana.HeapLang.Sig`, opened by `open scoped Lantana.HeapLang.Sig`, and
the language-neutral builders are in `Lantana.Standard`. The names of a library are in
`Lantana.HeapLang.<Library>`, those of an example in `Lantana.HeapLang.Examples.<File>`, those of
a budgeted twin in the namespace `Budgeted` of its original, and those of `Lantana/Examples/` in
`Lantana.Events`, `Lantana.CrashWorker` and `Lantana.CrashGroup`.

## Documents

The documents of Lantana, in `docs/`, in reading order:

- [`docs/usage.md`](docs/usage.md): how to write a library on Lantana: a specification, a
  client, claims and stored code, a closed example, a library with its own ghost state, a
  budgeted twin, and the frictions of the tools.
- [`docs/interface.md`](docs/interface.md): the signature, its words and notation, codes, claims
  and knowledge, and the closing signatures.
- [`docs/program-logic.md`](docs/program-logic.md): configurations, thread steps and activity,
  the judgment and the phases of its step, stored code, call specifications, claims about code,
  the lifting lemmas, HeapLang's laws and the step tactics.
- [`docs/model.md`](docs/model.md): the obligation model: the forest and its invariant, the node
  of a thread, the model update and the rounds of a step.
- [`docs/temporal.md`](docs/temporal.md): the temporal layer, traces and trace properties,
  thread systems, and the attempt–grant theory of fairness.
- [`docs/adequacy.md`](docs/adequacy.md): the registry and the temporal formulas, guarantees
  and records, the rules that discharge untils, and the adequacy proof.
- [`docs/crash-registry.md`](docs/crash-registry.md): the crash registry, a library for threads
  that one step crashes together.
- [`docs/activity.md`](docs/activity.md): crashed threads: how a language declares them, the node
  of a thread, and what a step that crashes a thread must do.
- [`docs/fairness.md`](docs/fairness.md): declared fairness assumptions and fairness witnesses,
  adequacy under the assumptions, and the limits.
- [`docs/budget.md`](docs/budget.md): budgets, specifications that name no measure.
- [`docs/toymach.md`](docs/toymach.md): the toy machine, its theorem, and how it is proved.
- [`docs/review-guide.md`](docs/review-guide.md): every Lean file of `Lantana/` and
  `LantanaTest/` once, by layer and directory, with its length and what it contains.
- [`docs/naming.md`](docs/naming.md): the naming conventions, the lint that checks them, and the
  tools for renaming.
- [`docs/paper-correspondence.md`](docs/paper-correspondence.md): the Lean name of each item of
  the paper.
- [`docs/rocq.md`](docs/rocq.md): the relation to the Rocq development: what is shared, what
  only Lean has, and where the shared parts differ.
- [`docs/port-on-sig.md`](docs/port-on-sig.md): the account of Lantana on the package through a
  signature, for its review.

The documents of the package `no-step-index/`, also in `docs/`:

- [`docs/no-step-index-usage.md`](docs/no-step-index-usage.md): for a user who knows Iris.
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

The records of Lantana, which are not maintained, are listed in
[`docs/history/lantana/README.md`](docs/history/lantana/README.md).

## Credits

Lantana-Lean began as a reimplementation of the Rocq development, whose README credits the
sources of some of its parts; the Lean counterparts come from them through it:

- HeapLang from Iris's HeapLang, here through a fork of Iris-Lean's;
- the lifting lemmas and the notations of the judgment from Iris, here after Iris-Lean's (whose
  language interface Lantana uses directly), and
  `Lantana/ProgramLogic/WeakestPre/WeakestPre.lean` follows the structure of Iris's weakest
  precondition;
- fancy updates, invariants and invariant locations from Transfinite Iris, here the package's
  masked update and invariants;
- ordered commutative monoids and the bank and bounded-credit cameras from the Lilo and FOS
  developments.

The files adapted from or based on Iris-Lean say so in their headers (see *License*).

## License

Lantana-Lean is licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)); [`NOTICE`](NOTICE)
gives the attributions. It reimplements the Rocq development of Lantana (3-clause BSD license),
whose notice `NOTICE` reproduces. Eleven files are adapted from or based on files of Iris-Lean
(Apache 2.0): the header of each names the Iris-Lean file, reproduces its copyright notice and
authors, and marks the file as modified. To list them:

    grep -rlE "^(Adapted from|Based on|The section .* is adapted from) " Lantana
