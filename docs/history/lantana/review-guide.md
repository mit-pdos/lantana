# Review guide: `agent/machine` and `agent/fuel-study`

This guide lists the 345 files that the two branches changed, in an order for a bottom-up review: a
file comes after every listed file that it imports. Each file has a short remark: what it holds,
what the branches changed, and for some files what to check.

`agent/fuel-study` contains `agent/machine`. One checkout of `agent/fuel-study` at `3bb28fd` shows
the state in which the three ranges end.

The remarks describe the files as they are in the development, the port of Lantana to the logic
without step-indexing of `no-step-index/` (`no-step-index/README.md`,
`docs/history/lantana/port-without-step-indexing.md`): invariants have no later modality, and `lWP` is a greatest
fixpoint with coinduction hypotheses. The logic is an interface with two models, the tower of
resource worlds indexed by ranks and the flat model, and the library keeps the two foundations of
`no-step-index/` apart: a module under a directory `Ranks/` uses the ranks of the tower, one under
`Knowledge/` consistent knowledge, one under `Combined/` both, and every other module neither
(`docs/history/lantana/port-redesign.md`, §3; `scripts/check-foundations.py`). The row of a file that the
development does not have says so. The tables also list the files of the development that no range
changed, so that the table of a section covers its directory.

## 1. Scope

| Range | Commits | Dates | Files | Lines |
|---|--:|---|--:|---|
| `agent/machine`, `effc218..d5b9b18` | 335 | 2026-11-08 to 2026-11-30 | 271 | +45896 −19616 |
| `agent/fuel-study`, `d5b9b18..84d98d7` | 105 | 2026-12-03 to 2026-12-05 | 102 | +20583 −834 |
| the cleanup on `agent/fuel-study`, `84d98d7..3bb28fd` | 14 | 2026-12-06 | 212 | +2181 −2065 |

`effc218` is `main`. The cleanup is what an audit of both branches changed, for names, the structure
of files and code, and comments (section 3). Its row leaves out this guide, which the same range
adds. The guide has one row for each file that a range changed. Every file of the cleanup is one
that the branches had changed.

Proved, at `3bb28fd`: `lake build --wfail` and `lake test` pass. `scripts/audit.sh` finds no
`sorry`, no `axiom` and no `native_decide`. `scripts/check-imports.sh` and `scripts/naming/lint.sh`
pass.

The commands for one file:

```
git diff effc218..d5b9b18 -- <path>              # what agent/machine did
git diff d5b9b18..84d98d7 -- <path>              # what agent/fuel-study did
git diff 84d98d7..3bb28fd -- <path>              # what the cleanup did
git diff -M30% effc218..d5b9b18 -- <old> <new>   # a file that moved
git log --oneline effc218..3bb28fd -- <path>     # its commits
```

## 2. How to read the tables

- The column `File` gives the path from the root of the repository. A file that the development
  does not have is cited in the tree of a commit: before the range that deleted it
  (`effc218:Lantana/Std.lean`), or where the ranges end (`3bb28fd:Lantana/Trace/TrSpec.lean`). A
  file that the development has under another path than the ranges is listed under the
  development's path, and its remark names the path of the ranges.
- In the development a class, a structure or an entry point of the library over the interface is
  named `X_gen`, and `X`, in the same namespace, is its form at a world, in a module `AtWorld.lean`
  of a directory `Ranks/` (`docs/naming.md`, §2). The ranges have no forms at a world: where a
  remark reports what a range did to `X` (`ModelGS Idx`, `InvHeapGS`), the development's
  declaration is `X_gen`.
- A row whose three range cells are empty is a file that no range changed. Such files with one
  remark share a row, with the alternatives of the path in braces.
- The columns `machine`, `fuel-study` and `cleanup` say what each range did to the file: `new +n`
  (added, with n lines), `+a −r` (modified), `moved +a −r` (renamed from a path that the remark or
  the section names), or `deleted −r`. An empty cell means that the range did not touch the file.
- Within a section the files are in import order, so definitions come before their uses. An
  aggregator, a file that only imports the others, is the last row. A deleted file is listed where
  its content used to sit.
- A remark that reports only renames means this: the declaration lines of the diff show the same
  declarations before and after, under new names. Statements and proofs changed where they mention a
  renamed name.
- "Rocq annotations removed" refers to the attributes `@[lantana_alias …]` and the commands
  `#lantana_ignore …`, which tied a declaration to its Rocq name. `agent/machine` removed 741 such
  lines from `Lantana/`.
- A remark says "Cleanup:" where the cleanup moved or deleted declarations of the file. Where the
  `cleanup` column has an entry and the remark says nothing, the change is in the header, in
  docstrings, comments and the wrapping of lines, or follows a rename or a move made in another
  file. In a document it is a corrected sentence, or a name or a line number of the cleaned tree.
  Section 22 lists every declaration that the cleanup renamed, moved or deleted, and its few other
  changes.
- "Check:" and "Judgment:" mark an opinion of this guide. The rest describes the files.
- The remarks come from each file's header, its diff and the log of its branch. Nine reading passes,
  one for each group of sections, checked them against the files and the diffs. No remark claims
  that a proof was read line by line.

The sections, with the files that the ranges changed and the lines that each range added and
removed:

| § | Section | Files | `machine` | `fuel-study` | `cleanup` |
|--:|---|--:|---|---|---|
| 5 | The initial module and `Prelude` | 10 | +444 −144 |  | +99 −26 |
| 6 | `Temporal` | 13 | +2163 −0 |  | +34 −31 |
| 7 | `Algebra` | 6 | +129 −515 |  | +6 −6 |
| 8 | `BaseLogic` | 29 | +4508 −3302 |  | +231 −232 |
| 9 | `ProgramLogic` | 17 | +4154 −2500 | +205 −40 | +85 −95 |
| 10 | `Trace` | 28 | +5224 −3099 |  | +168 −250 |
| 11 | `HeapLang`: the language and its logic | 9 | +713 −772 |  | +12 −13 |
| 12 | `HeapLang`: the examples | 29 | +4107 −4017 |  | +117 −161 |
| 13 | `ToyMach` | 26 | +8374 −0 | +1405 −571 | +264 −650 |
| 14 | `Budget/Core` | 7 |  | +1070 −0 | +20 −31 |
| 15 | `Budget/HeapLang` | 24 |  | +10076 −0 | +76 −65 |
| 16 | `Budget/ToyMach` | 8 |  | +1235 −0 | +20 −29 |
| 17 | The root of the library | 1 | +3 −2 | +4 −0 | +5 −5 |
| 18 | Tests | 81 | +11485 −721 | +1247 −128 | +773 −352 |
| 19 | Scripts | 37 | +1071 −688 | +2679 −11 | +11 −11 |
| 20 | Documents | 20 | +3521 −3856 | +2662 −84 | +260 −108 |

Sections 21 and 22 have no table of files. The first lists what the audit found and the cleanup left
to the owner; the second lists what the cleanup renamed, moved or deleted.

## 3. What the branches did

### `agent/machine`

The branch makes Lantana a logic for more than one language, with threads that crash, steps that
emit events and fairness assumptions that a language declares. Its themes:

- A temporal layer that is independent of the language: traces without thread labels, thread
  systems, the attempt–grant theory of fairness, and leads-to (section 6).
- Iris-Lean's language classes replace Lantana's copies, and a language declares its evaluation
  contexts (section 9).
- Crashed threads: the class `Crash`, the nodes of crashed threads in the model, crashed threads in
  `lWP`, and the discharge of a whole forest (sections 8, 9 and 10).
- Fairness assumptions that a language declares, with counted grants and fairness witnesses, and
  actions owned by threads (sections 6, 8 and 9).
- Runs with events: a step emits events, the state interpretation receives the events so far, and
  trace properties read them (sections 9 and 10).
- Lifting lemmas in new shapes: the bill presented after the step, the shape of Iris's
  `wp_lift_step`, owned forms, and the custody of the state interpretation (section 9).
- The crash registry, a library for threads that one step crashes together (section 10).
- One directory for each language. The examples of HeapLang move into `Lantana/HeapLang/Examples/`
  (sections 11 and 12), and ToyMach is built from its language to a theorem of five items (section
  13).
- Names follow Iris-Lean's conventions, with a lint and rename tools (section 19). The Rocq tracking
  is removed, and `docs/rocq.md` replaces the generated table.

### `agent/fuel-study`

The branch asks how a specification should state its fuel, and builds the answer:

- A study with measurements and prototypes: `docs/history/lantana/fuel-modularity.md`, `docs/history/lantana/fuel-clocks.md` and
  `docs/history/lantana/fuel-study/` (sections 19 and 20).
- The budget core: a specification asks one unit of a depth at a layer, and names no measure
  (section 14).
- The HeapLang part and the ports of twenty examples (section 15).
- ToyMach pays at boundaries: every instruction is followed by a jump to the next label, a hart's
  entry in the ledger also pays a blocked store, and the device's entry holds fuel (the `fuel-study`
  column of section 13). Four lifting lemmas take a model update in front of the step (section 9).
- The ToyMach part and the port of the toy's theorem (section 16).
- The documents `docs/budget.md`, `docs/history/lantana/budget-questions.md` and `docs/history/lantana/budget-machcsl.md`.

### The cleanup

After `84d98d7` both branches were audited against `docs/naming.md` and the owner's standards for
the structure of code and for comments. The cleanup is what the audit changed:

- Names: 81 declarations renamed to the conventions.
- Structure: lemmas moved to the layer where they belong, copies deleted, and test lemmas derived
  from the library's.
- Comments: module headers that name the main declarations and point to a section of a document,
  docstrings of one sentence, and no narration inside the proofs that the branches wrote.
- Documents: `docs/toymach.md` and `docs/model.md` take over what the headers explained.
- Tests: every axiom check is under `#guard_msgs`.

Section 22 has the details, and section 21 what the audit left to the owner.

## 4. Where the review time should go

Judgment: Lean checks every proof, so a reviewer's time is best spent on what Lean cannot check:
that the definitions and the statements say what is meant. The files fall into four classes, in
decreasing order of what a mistake would cost.

1. **What the end-to-end theorems are read with.** A mistake here changes what is proved.
   - `Lantana/Temporal/Trace.lean`, `ThreadSystem.lean`, `LeadsTo.lean`, and the definitions of
     `Lantana/Temporal/Fairness/AttemptGrant.lean`, `FairnessAssumption.lean`, `Action.lean`,
     `OwnView.lean` and `Scheduling.lean`.
   - `Lantana/ProgramLogic/Language.lean` (the class `Crash`), `Configuration.lean`,
     `Fairness.lean`, and the definitions of `OwnedActions.lean`.
   - The statements of `Lantana/Trace/Adequacy/Temporal.lean` and
     `Lantana/Trace/Adequacy/Safety.lean`, with their forms for a resource of a rank
     (`Lantana/Trace/Ranks/Adequacy/`) and at a world (`Lantana/Trace/Ranks/AtWorld.lean`); the
     atoms `TrProp.state` and `TrProp.stateEvents` of `Lantana/Trace/StateAtom.lean`, and
     `Cfg.NotStuck` in `Lantana/Trace/Adequacy/RunStep.lean`, with which the ToyMach properties are
     written.
   - Soundness, which the adequacy theorems rest on: the class `SoundG` of
     `Lantana/BaseLogic/Logic.lean`, and its instances at the tower
     (`Lantana/BaseLogic/Ranks/Logic.lean`) and at the flat model (`Lantana/BaseLogic/Flat.lean`).
   - `Lantana/ToyMach/Lang.lean` (with its `Crash` instance), `Spec.lean`, `SpecBytes.lean`,
     `SpecNoStuck.lean`, `Fairness.lean`, and the statement of `toy_theorem` in
     `Lantana/ToyMach/Ranks/Liveness.lean`.
   - `Lantana/HeapLang/Fairness.lean`, the statement of `Coin.adequacy`, and the trace properties
     that the other examples' end-to-end theorems conclude (`rMain`, `rClient`, `clientSpec`).
2. **The interfaces that proofs are written against.** Read the statements.
   - The interface of the logic, `Lantana/BaseLogic/Logic.lean` (`GhostG`, `MaskG`, `LogicG`, the
     decoder `DecGS`, `Stored`), the fancy update at the decoder in
     `Lantana/BaseLogic/Mask/FUpd.lean`, and the rules of invariants in
     `Lantana/BaseLogic/Mask/Invariants.lean`. On the tower: the propositions `IProp GF`, their
     ranks and the floor in `Lantana/BaseLogic/Ranks/IProp.lean` (`HasRank`, `Fits`, `IPropAt`,
     `floor`), the invariant state `InvGS GF` in `Lantana/BaseLogic/Ranks/Mask/FUpd.lean`, and
     native storage in `Lantana/BaseLogic/Ranks/Mask/Invariants.lean`.
   - `Lantana/ProgramLogic/OblForest.lean`, `WeakestPre.lean` (`lwp.step`, the step
     `lwp.stepAt` against a call specification, and the coinduction hypotheses with `lwp_base`,
     `lwp_step_intro` and `lwp_coind`) and `Lifting.lean`.
   - Call specifications, which libraries and their clients are written against, and their
     closing by an implementation: `Lantana/ProgramLogic/CallSpec.lean`, `Call.lean` and
     `Closing.lean` (`lwp.CallSpec_gen.Implemented`, `lwp.CallSpec_gen.ImplementedBy`).
   - Claims, code stored at a knowledge: `Lantana/ProgramLogic/Knowledge/Claims.lean`, at a
     rank of the tower `Lantana/ProgramLogic/Combined/Claims.lean`, and the claims of a world,
     declared once, `Lantana/ProgramLogic/Combined/WorldClaims.lean`.
   - The new rules of `Lantana/Trace/TemporalFormulaRules.lean`, and `Lantana/Trace/CrashRegistry/`.
   - The forms at a world, with which the examples, the tests and ToyMach's verified system are
     stated: the five modules `AtWorld.lean` of the directories `Ranks/`, where each `X` is the
     general `X_gen` at the indices of a world (`docs/history/lantana/port-redesign.md`, §7), and the ranks of a
     world, the ordinals, in `Lantana/BaseLogic/Ranks/OrdinalRank.lean`.
   - `Lantana/ToyMach/Rules.lean` and `RulesAt.lean`, with the definitions `wpHartAt`, `wpDevAt` and
     `wpPower` of `BaseLemmas.lean` that they are stated in.
   - `Lantana/Budget/Core/Fund.lean` and `Gas.lean`, and `Lantana/Budget/ToyMach/Rules.lean`.
3. **The model behind the interface.** `Lantana/BaseLogic/Model/OForest.lean`, `OFair.lean`,
   `MUpd.lean` and `OPreds.lean` hold most of the model's new code. The end-to-end theorems mention
   the model only through the class `ModelGS_gen` (at a world `ModelGS`) in the hypothesis of the
   adequacy theorems, so a definition there cannot change what a proved theorem says; read them
   for maintainability. The
   same holds of the models of the logic, the tower of `no-step-index/NoStepIndex/Model/Tower/` and
   the flat model of `no-step-index/NoStepIndex/Model/Inv/Flat.lean`, and of world satisfaction
   (`no-step-index/NoStepIndex/Model/Inv/`), which the adequacy theorems reach through the
   interface of the logic and the class `SoundG`.
4. **Renames and moves.** `Algebra`, the ghost-state files and the libraries of invariants of
   `BaseLogic` that the ranges renamed, the adapted files of `Trace`, and the examples of HeapLang.
   Skim the diffs.

## 5. The initial module and `Prelude`

All changes but the cleanup's are on `agent/machine`. The Rocq tracking leaves the initial module,
and four new modules collect general lemmas and types that the layers above had kept locally.
The development adds the levels of the trace layer (`Level.lean`, `OrdinalLevel.lean`).

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/Init.lean` | +2 −4 |  |  | The module that every other module of the library imports, directly or through another. It no longer imports `Std/Porting`, so its only import is `Iris.Init`. |
| `effc218:Lantana/Std/Porting.lean` | deleted −75 |  |  | It defined the attribute `lantana_alias` and the command `#lantana_ignore`, which tied a declaration to its Rocq name. `docs/rocq.md` now states the relation in prose. |
| `effc218:Lantana/Std.lean` | deleted −7 |  |  | The aggregator of `Std/Porting`. |
| `Lantana/Prelude/FunMap.lean` | new +39 |  | +1 −0 | `FunMap K V`: the functions `K → Option V` read as partial maps, so that Iris-Lean's `insert`, `delete` and `∅` elaborate on them. Three lemmas say what they are at a key. |
| `Lantana/Prelude/List.lean` | new +70 |  | +4 −3 | General lemmas on `List` and `Option`, collected from the histories, the thread pools and `NatMap`. The audit found none that repeats a lemma of core Lean or of Batteries. |
| `Lantana/Prelude/Nat.lean` | new +45 |  | +0 −4 | The least witness of a satisfiable predicate on `Nat`, classical: `Nat.exists_min` and `Nat.minWitness`. The fairness theory uses it for the next hit, a thread's next step and the least claim. |
| `Lantana/Prelude/Ordinal.lean` | +7 −44 |  | +1 −2 | The Rocq annotations and the references to the Rocq files are removed. No declaration is added or removed. |
| `Lantana/Prelude/NatMap.lean` | new +218 |  | +52 −17 | `NatMap` and `NatSet`, the carriers of the maps and sets of ids. The pointwise relations moved here from `Lantana/BaseLogic/Obligation.lean`, generalised from `OidMap` and renamed `MapForall2`, `CondRel` and `RelPreservesCond`. `NatMap.fresh`, a key not in a map, replaces `freshOid` and `Obls.fresh`. Cleanup: the four lemmas on `MapForall2` that had stayed in `Lantana/BaseLogic/Model/MapBigOp.lean` moved here. |
| `Lantana/Prelude/Ids.lean` | +59 −14 |  | +41 −0 | `Oid`, `Oids`, `OidMap` are renamed `OblId`, `OblIds`, `OblMap`. New: `ThreadMap`, the ids of fairness witnesses (`FairWitId`, `FairWitIds`, `FairWitMap`) and lemmas on sets and maps of obligations. Cleanup: `OblIds.exists_max_rank` and `OblIds.exists_leaf` moved here from `Lantana/ProgramLogic/OblForestRules.lean`, and `OblIds.insert_empty` is new. |
| `Lantana/Prelude/Level.lean` |  |  |  | The order along which the trace layer certifies its evidence, `Level`: a well-founded strict linear order with a least element `Level.zero` and successors `Level.succ`, and a classical binary maximum `Level.max`. A level restricts no resource; the ranks of a tower are one order of levels (`Lantana/BaseLogic/Ranks/Level.lean`). |
| `Lantana/Prelude/OrdinalLevel.lean` |  |  |  | The ordinals of every universe as levels (`Ordinal.instLevel`), with no rank, for a development over a model without ranks. `Lantana/HeapLang/Examples/Cameras.lean` imports it, and `Lantana/BaseLogic/Ranks/Level.lean`, which checks that at the ordinals it is the order of the ranks. |
| `Lantana/Prelude.lean` | +4 −0 |  |  | Aggregator. In the ranges: imports the four new modules. It also imports `Level`, and not `OrdinalLevel`. |

## 6. `Temporal`

New on `agent/machine`; `agent/fuel-study` touches it only in the cleanup. Read `docs/temporal.md`
first.

The layer knows neither Lantana's language nor Iris: it is about traces of any type of
configurations. It replaces `effc218:Lantana/ProgramLogic/Trace.lean` and three files of
`Lantana/Trace` (sections 9 and 10), whose traces carried the scheduled thread at each position.
Here a trace carries no thread label, and a schedule is a separate object.

The end-to-end theorems take `fairScheduling` and the declared fairness assumptions from this layer,
so its definitions are part of what those theorems say.

Tests: `LantanaTest/Temporal.lean`, `LantanaTest/LeadsTo.lean`, `LantanaTest/Fairness.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/Temporal/Trace.lean` | new +158 |  | +3 −3 | Traces `Trace C` over any type `C` of configurations, the atomic propositions, the trace properties `TrProp C` with the connectives of linear temporal logic, and entailment `R ⊆ S`. Read the definitions: every later statement about a run is written with them. |
| `Lantana/Temporal/TracePropRules.lean` | new +394 |  | +2 −2 | The rules of entailment: the connectives and atoms, coinduction for `□ₜ`, induction for `Uₜ`, the classical dualities, infinitely often and eventually always read at positions, the `Absolute` properties, and the fixpoints. It continues the deleted `effc218:Lantana/Trace/TracePropRules.lean`. |
| `Lantana/Temporal/Fairness/MissHit.lean` | new +323 |  | +3 −3 | The engine of the fairness theory, on two predicates of positions: infinitely many misses force infinitely many hits, which is the existence of a counter (`MissHit.fair_iff_counter`). It is not part of the theory's interface. |
| `Lantana/Temporal/LeadsTo.lean` | new +151 |  | +1 −0 | `P ⇝ₜ Q` is `□ₜ (P →ₜ ◇ₜ Q)`: its reading at positions, its rules, and the form with an exception, `P ⇝ₜ (Q ∨ₜ X)`. Items 4 and 5 of the ToyMach theorem are stated with it. |
| `Lantana/Temporal/ThreadSystem.lean` | new +92 |  | +1 −1 | The class `ThreadSystem C`: for each thread id, the thread's trace step and its activity. Over it: `stepOf i`, `active i`, the behaviors (`isBehavior`) and the schedules. Check `isBehavior`: the adequacy theorems quantify over it. |
| `Lantana/Temporal/Fairness/AttemptGrant.lean` | new +232 |  | +1 −1 | The core, over two trace properties, the attempts and the grants: `fair`, `isCounter`, `certain`. Its theorems hold for every instance: `fair_iff_attempt` gives the meaning and `fair_iff_counter` the counter. |
| `Lantana/Temporal/Fairness/FairnessAssumption.lean` | new +208 |  | +1 −1 | A `FairnessAssumption` is an attempt–grant pair decided by the transition at each position: the notion that a language declares. `holds` is its fairness, and the move of its counter depends on the transition alone. |
| `Lantana/Temporal/Fairness/Action.lean` | new +131 |  | +9 −9 | An `Action` is an enabling condition and a grant relation. `strongFair` and `weakFair` are the textbook statements, and the recipes `strong` and `weak` make assumptions that hold exactly when they do. Check the two textbook statements. |
| `Lantana/Temporal/Fairness/OwnView.lean` | new +130 |  | +8 −7 | `a.own i`, a thread's view of an action: the attempts are the thread's steps from a configuration where the action is enabled. The view is sound when every grant is a transition of the thread (`OwnGrant`, `own_holds_of_strongFair`). It is complete when the thread steps infinitely often and the enabling condition persists (`strongFair_iff_own_holds`). Check `own`: ToyMach's declared assumptions are owners' views (`OwnedActions`), so the hypothesis of the toy's theorem is read with it. |
| `Lantana/Temporal/Fairness/Scheduling.lean` | new +98 |  | +3 −2 | Fair scheduling as one more action for each thread, enabled where the thread is active. `fairScheduling := ∀ₜ i, Sched.strongFair i` is the hypothesis of the adequacy theorems. It continues the deleted `effc218:Lantana/Trace/FairScheduling.lean`. |
| `Lantana/Temporal/Fairness/FairLabel.lean` | new +212 |  | +1 −1 | A fairly scheduled behavior has a schedule that names every thread that is active infinitely often, infinitely often while it is active (`exists_fair_schedule`), by a diagonal construction. Adequacy uses the corollary `exists_fair_schedule_schedCounters`, which adds the counters under the schedule. Judgment: the hardest proof of the layer; its statement is short. |
| `Lantana/Temporal/Fairness.lean` | new +23 |  | +1 −1 | Aggregator of the fairness modules, with a one-paragraph overview of the theory. |
| `Lantana/Temporal.lean` | new +11 |  |  | Aggregator of the layer. |

## 7. `Algebra`

Six files, all modified on `agent/machine`; `agent/fuel-study` touches one, in the cleanup. The
diffs remove the Rocq annotations and rename declarations to Iris-Lean's conventions.

Judgment: skim the diffs; no file needs a full read. Tests: `LantanaTest/Algebra.lean` and
`LantanaTest/Measure.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/Algebra/ListOfSets.lean` | +33 −85 |  | +6 −6 | `disjointList` is renamed `DisjointList`. Rocq annotations removed. The cleanup names the three lemmas on a cons `disjointList_cons`, `disjointList_cons_iff` and `disjointList_cons_iff_forall`. |
| `Lantana/Algebra/AuthMra.lean` | +26 −76 |  |  | Renames: `included` to `inc`, `lex` to `Lex`. Rocq annotations removed. |
| `Lantana/Algebra/Measure.lean` | +20 −60 |  |  | Rocq annotations removed. No declaration is added or removed. |
| `Lantana/Algebra/OCM.lean` | +15 −159 |  |  | Rocq annotations removed, with the section that related the order to Rocq's `quotient` and `partition` modules. No declaration is added or removed. |
| `Lantana/Algebra/BCred.lean` | +18 −61 |  |  | Renames: `included_iff` to `inc_iff`, `creditBound_included` to `creditBound_inc`. Rocq annotations removed. |
| `Lantana/Algebra/Bank.lean` | +17 −74 |  |  | Renames: the four lemmas `*_included` to `*_inc`. Rocq annotations removed. |
| `Lantana/Algebra.lean` |  |  |  | Aggregator of the six files. |

## 8. `BaseLogic`

All changes but the cleanup's are on `agent/machine`. In the development the layer has four parts.

The logic and its library. `Logic.lean` states the logic as an interface over a type of
propositions `PROP` (`docs/history/lantana/port-redesign.md`, §3.1): `GhostG` (an affine separation logic with a
basic update and ownership of the ghost resource of a ghost signature), `MaskG` (a registry of
invariants), `LogicG` (both), the decoder `DecGS` of a development, `Stored P c` (the decoder reads
the label `c` as `P`) and `SoundG`. Over it are stated the ghost state (`Ghost/`), the `CoPset`
masks with the fancy update and invariants (`Mask/`), and the library that the ranges changed: the
fancy update and invariants under Iris-Lean's names, ghost state in any universe, cancelable
invariants and invariant locations. The ranges renamed declarations, moved two files from the
examples and added three (`BigOp.lean`, `LaterPersistent.lean`, `CInvariants.lean`). The
development has no file on the later, later credits, the relational update or satisfiability, so
the four rows of such files say "not in the development".

The obligation model: `Obligation.lean`, `Witness.lean`, `ModelRel.lean`, `Forest.lean`,
`FairWitness.lean`, `Model/` and `Model.lean`, also stated over the interface. Three files of the
first part (`Satisfiable.lean`, `CInvariants.lean`, `InvHeap.lean`) sit among its rows because of
the import order. Read `docs/model.md` first, then `docs/activity.md` for crashed threads and
`docs/fairness.md` for fairness witnesses. Three things are new in the model: the bill of a thread
as ghost state, the nodes of crashed threads, and fairness witnesses with the counts of their
assumptions.

The flat model (`Flat.lean`): a ghost resource and one registry of invariants, with any decoder and
no rank.

The tower (`Ranks/`): the tower of worlds as a model of the interface, its world signatures and
propositions `IProp GF` with the vocabulary of ranks and of the floor, the ranks of every world
(the ordinals, with numerals and the comparisons by instance search), the invariant state
`InvGS GF`, the native storage of a body of a rank, closed worlds, the ranks of the assertions of
the first two parts, and the forms of the layer's classes at a world.

Judgment: read `Lantana/BaseLogic/Logic.lean`, and `Lantana/BaseLogic/Model/OForest.lean`,
`OFair.lean`, `MUpd.lean` and `OPreds.lean` in full, and skim the rest. Program proofs see the
model only through the interface of section 9.

Tests: `LantanaTest/Cameras.lean`, `ClosedWorld.lean`, `Ranks.lean`, `FUpd.lean`,
`IrisIdioms.lean`, `Model.lean`, `OSat.lean`, `OWit.lean`, `OForest.lean`, `OFair.lean`,
`OPreds.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/BaseLogic/Ghost/Res.lean` |  |  |  | Ghost resources of discrete cameras: a ghost signature `G : GSig`, its resource `GRes G`, `ElemG G A`, which places the camera `A` at an index of `G` (`ElemG.ofEq`, `ElemG.ofEqLift`), and `iSingleton G γ a`, the resource that owns `a` at the name `γ`, with its laws. |
| `Lantana/BaseLogic/Logic.lean` |  |  |  | The interface of the logic: `GhostG PROP G`, `MaskG PROP Nm K`, `LogicG PROP G Nm K`, the decoder `DecGS PROP K`, `Stored P c`, and `SoundG`, whose field `fupd_soundness_dec_late` proves a pure fact from the ownership of a valid ghost resource under a basic update that chooses a decoder and a masked update at it; `SoundG.fupd_soundness` is the form at a decoder fixed first. Read in full. |
| `Lantana/BaseLogic/Ghost/Own.lean` |  |  |  | `iOwn γ a`, ownership of an element of a camera of `G`, is `ownG` of `iSingleton G γ a`; its laws carry Iris-Lean's names (`iOwn_op`, `iOwn_valid`, allocation, updates), with the proof-mode instances. |
| `Lantana/BaseLogic/Ghost/Lib/{GhostVar,GhostMap,MonoNat,MonoZ,MonoList,GenHeap}.lean` |  |  |  | Iris-Lean's ghost variables, ghost maps, monotone naturals and integers, append-only lists and generalized heap, over `PROP` at a camera of `G`, with Iris-Lean's names and statements. |
| `Lantana/BaseLogic/Mask/CoPset.lean` |  |  |  | `CoPset` masks over the names of a registry: a local name is coded by a positive, and `Mask.names E` is the set of names of the registry whose local name is in `E`. |
| `Lantana/BaseLogic/Mask/FUpd.lean` |  |  |  | The fancy update `\|={E₁,E₂}=> P` at the decoder `DecGS PROP K` of a development: `NoStepIndex.fupd` with world satisfaction over every name at the decoder, at the names of the masks. Its laws are in the namespace `Mask`, with soundness also at a decoder chosen after a basic update (`Mask.fupd_soundness_dec_late`). |
| `Lantana/BaseLogic/Mask/Invariants.lean` |  |  |  | `Mask.invL N c`, the handle of an invariant of the namespace `N` with the label `c`, and `Mask.inv N P`, the handle of the label under which `P` is stored (`Stored P c`). The rules have no later: allocation from the body (`inv_alloc`, `inv_alloc_open`), and opening gives the body (`inv_acc`, `inv_acc_strong`, `inv_open_fupd`). |
| `Lantana/BaseLogic/BigOp.lean` | new +81 |  | +73 −4 | Facts on big separating conjunctions that Iris-Lean does not state: `bigSepM_skolem` chooses the witnesses of an existential as one function, and `bigSepM_insert_acc_2` takes two entries out and puts them back changed. Cleanup: `bigSepM_restrict` and the lemmas on sets of obligations (`OblIds.bigSepS_insert`, `OblIds.bigSepS_erase`, `OblIds.bigSepS_union_2`, `OblIds.bigSepS_wand_intro`) moved here from the layers above. |
| `3bb28fd:Lantana/BaseLogic/LaterPersistent.lean` | new +81 |  | +4 −3 | Not in the development, which has no later. In the ranges: two cases in which a later commutes with `∗` or `∃`, for the crash registry. |
| `3bb28fd:Lantana/BaseLogic/RUpd.lean` | +30 −90 |  |  | Not in the development: the fancy update is the package's `NoStepIndex.fupd` (`Lantana/BaseLogic/Mask/FUpd.lean`). In the ranges: renames to Iris-Lean's suffixes. |
| `3bb28fd:Lantana/BaseLogic/LaterCredits.lean` | +77 −122 |  | +1 −1 | Not in the development, which has no later credits. In the ranges: renames, and Iris-Lean's credits over Lantana's update. |
| `Lantana/BaseLogic/FUpd.lean` | +51 −98 |  | +2 −2 | The fancy update `\|={E₁,E₂}=> P` of `Lantana/BaseLogic/Mask/FUpd.lean` under Iris-Lean's names, the pure facts under updates (`fupd_pure_keep`), and soundness (`fupd_soundness`, `fupd_soundness_emp_gen`, whose form at a world is `fupd_soundness_emp` of `Lantana/BaseLogic/Ranks/AtWorld.lean`), also with the decoder chosen after a basic update (`fupd_soundness_emp_dec_late`). In the ranges, where it was the fancy update of the tower at `InvGS GF`: renames, and Iris-Lean's credit classes in place of three lemmas on credits. |
| `Lantana/BaseLogic/GhostMapP.lean` | moved +47 −47 |  | +0 −2 | Moved from `Lantana/Examples/`. Ghost maps over `PROP` at a camera of `G`, with keys and values in any universe. `ghostMapP_auth` and `ghostMapP_elem` are renamed `ghostMapPAuth` and `ghostMapPElem`, with their lemmas. |
| `Lantana/BaseLogic/LockLevel.lean` | moved +10 −12 |  | +1 −1 | Moved from `Lantana/Examples/`. The ghost state of the levels of the ticket locks. Two renames: `lockLevelLb_of_lockLevel`, `lockLevel_lockLevelLb_valid`. |
| `Lantana/BaseLogic/MonoListP.lean` | +63 −63 |  |  | Renames: `MonoListGP` to `MonoListPG`, and `auth_own`, `lb_own`, `idx_own` with their lemmas to `authOwn`, `lbOwn`, `idxOwn`. Two lemmas keep the old words, as in Iris-Lean: `idx_agree` and `auth_idx_lookup`. |
| `Lantana/BaseLogic/Invariants.lean` | +76 −113 |  | +16 −16 | `inv N P`, `invL N c` and their rules under Iris-Lean's names, exported from `Lantana/BaseLogic/Mask/Invariants.lean`: the invariant `P` at the label it is stored under, without the later. On the tower a body of a rank is stored natively, and the handle does not fit at the rank of its body (`not_fits_inv`, `floor_inv`, in `Lantana/BaseLogic/Ranks/Mask/Invariants.lean`). In the ranges, where it held `inv N P` at the rank of `P`: renames to Iris-Lean's suffixes, and Rocq annotations removed. |
| `Lantana/BaseLogic/Obligation.lean` | +90 −345 |  | +2 −2 | Twenty-eight declarations move out: the pointwise relations with their lemmas, and the fresh key, to `Lantana/Prelude/NatMap.lean`, and `option_rel_inv` to `Lantana/Prelude/List.lean` as `Option.Rel.inv`. `Obl` and `Obls` are renamed `Obligation` and `Obligations`, and their relations are capitalised (`Progress`, `Discharge`, `Step`, `Keep`, `CondOwner`, `Alloc`, `CondStep`, `CondProgress`). New: the `LE` instances of both. |
| `3bb28fd:Lantana/BaseLogic/Satisfiable.lean` | +39 −68 |  | +7 −6 | Not in the development: world satisfaction is the package's (`no-step-index/NoStepIndex/Model/Inv/WSat.lean`). In the ranges: eight renames and one new law. |
| `Lantana/BaseLogic/CInvariants.lean` | new +266 |  | +5 −5 | Cancelable invariants: `cinv N γ P` is `inv N (P ∨ own γ 1)`. It is Iris-Lean's `CInvariants` instantiated again over Lantana's `inv`. Check: the statements are the original's without the later. |
| `Lantana/BaseLogic/InvHeap.lean` | +26 −60 |  | +5 −5 | Iris-Lean's invariant locations over Lantana's `inv`; the invariant `invHeapInv` takes the label under which its body is stored. Renames: `invHeapPreS` to `InvHeapGpreS`, `invHeapGS` to `InvHeapGS`. Rocq annotations removed. |
| `Lantana/BaseLogic/Model/MapBigOp.lean` | +25 −22 |  | +4 −35 | Two lemmas carry a big separating conjunction over a map along a pointwise relation `MapForall2 R m₁ m₂` (`bigSepM_mapForall2`, `bigSepM_mapForall2_bupd`). Follows the rename of `mapForall2` to `MapForall2`. Cleanup: its four lemmas on the relation alone moved to `Lantana/Prelude/NatMap.lean`. |
| `Lantana/BaseLogic/Model/ModelHistory.lean` | +84 −134 |  | +1 −0 | The model history: an append-only list of events `(n, Ω)` with persistent snapshots `eventObl`. `eventLe` is renamed `EventLe`. Three lemmas on lists moved to `Lantana/Prelude/List.lean`. |
| `Lantana/BaseLogic/Witness.lean` | +60 −85 |  | +5 −5 | The steps and relations of witnesses are capitalised (`Progress`, `Step`, `CondStep`, `Mono`), and `ndLe` is renamed `NoDischargeLe`. |
| `Lantana/BaseLogic/ModelRel.lean` | +117 −133 |  | +8 −8 | The round relations get full names: `ndf` and `lef` become `NoDischarge` and `StayOrStep`; `owitRel` and `owitInv` become `OWitRel` and `OWitInv`. Twenty-seven declarations renamed. |
| `Lantana/BaseLogic/Forest.lean` | +198 −267 |  | +2 −1 | The pure forest. Four renames (`Live`, `ChownRel`, `owned_insert_delete`, `noDischarge`) and one deletion, the unused `owned_prog`; the other changed lines follow the names of the files above. |
| `Lantana/BaseLogic/Model/OSat.lean` | +186 −305 |  | +13 −27 | The ghost state of obligations and the invariant `osat Ω`: for each obligation a bound, a state and a bank of fuel. Renames of `*_mon` to `*_mono`. Rocq annotations removed. Cleanup: the explanation of the header is now `docs/model.md`, §8. |
| `Lantana/BaseLogic/Model/OForest.lean` | +809 −494 |  | +17 −1 | The forest invariant is now `oforest Ω tc crashed`. New: the bill of each thread as ghost state (`bill`, `billAuth`, `parBill`, `BillMap`) and the nodes of crashed threads (`node`, `crashedInv`). `forestPiece` and `forestNode`, with their stepped and moved forms, are renamed `OForest.oblPiece` and `OForest.oblNode` (`oblPieceStepped`, `oblNodeStepped`, `oblNodeMoved`). Cleanup: `OForest.oblPiece_of_fuel` moved here from `OPreds.lean`. Read in full. |
| `Lantana/BaseLogic/Model/OInv.lean` | +14 −30 |  | +1 −0 | `oinv N k q P R`, an invariant that holds `P` while the obligation `k` is assigned and `R` once it is discharged. Rocq annotations removed and names followed. No declaration is added or removed. |
| `Lantana/BaseLogic/Model/OWit.lean` | +81 −120 |  | +5 −8 | The ghost state of witnesses and the invariant `owit W`: a bound and bounded credits for each witness. Renames of `*_mon` to `*_mono`. Rocq annotations removed. |
| `Lantana/BaseLogic/FairWitness.lean` | new +162 |  | +21 −3 | The pure part of fairness witnesses. A witness waits with a natural bound above the counter of its assumption, or is granted. `Move` is a step, `Extends` a round that adds witnesses, and `FairInvLb` the lower bound that adequacy keeps. Cleanup: `FairWitnesses.Extends.delete` moved here from `Lantana/BaseLogic/Model/OFair.lean`. |
| `Lantana/BaseLogic/Model/OPredsBase.lean` | +121 −128 |  | +2 −1 | The predicates of obligations and witnesses that do not involve the forest (`oblAssigned`, `oblFuel`, `witCred`, `witFuels`). Two new lemmas, `collectFuels_insert` and `collectFuels_decr`, are factored out of the proofs of `witFuels_add` and `witFuels_decr` so that `OFair.lean` can use them; the other changed lines follow renames. |
| `Lantana/BaseLogic/Model/OFair.lean` | new +803 |  | +9 −20 | The ghost state of fairness witnesses. The grants of every assumption are counted: `counts` and `count` are the user's half of the exact counts, `granted` a lower bound. A witness records the count at its allocation and its bound. The invariant is `ofair FW`. Check: the credits of fairness witnesses live in the cameras of `OWit`, under a name map of their own whose keys are typed `OblId`. Read in full, with `docs/fairness.md`. Cleanup: its private `extends_delete` moved to `FairWitness.lean` as `FairWitnesses.Extends.delete`. |
| `Lantana/BaseLogic/Model/MUpd.lean` | +365 −258 |  | +11 −3 | `ModelGS_gen Idx` indexes the fairness assumptions, and `modelInterp` takes the fairness witnesses and the crash map. `mupd n` no longer fixes the thread count, and a round may add fairness witnesses. `mprog` moves the counters of the assumptions, and `mphys` ends with a model update and the crash round `mcrash`. New: `mprog_run`, `mphys_run`. Cleanup: `Model.mupd_mono` is public. Read in full. |
| `Lantana/BaseLogic/Model/OPreds.lean` | +533 −303 |  | +16 −73 | The forest operations as model updates, behind the rules of section 9. New: `thActive`, the updates of the bill (`bill_kids_subset_mupd`, `bill_resync_mupd`, `bill_erase_discharged_mupd`), the rank of a forest (`kids_rank_mupd`), the allocation of a fairness witness (`fair_alloc_mupd`), and the rounds of a step with crashes and forks. `mprog_step_kids` takes the thread's bill instead of its children, and the cleanup names it `mprog_step_bill`. Read in full. |
| `Lantana/BaseLogic/Model.lean` | +8 −5 |  |  | Aggregator of the obligation model, with the overview of its modules. |
| `Lantana/BaseLogic/Flat.lean` |  |  |  | The flat model of the logic: `NoStepIndex.Flat.FlatProp (GRes G) K`, a ghost resource of the cameras `G` and one registry of invariants with labels `K`, at any decoder. A name of the registry admits every label (`Flat.instLogicG`), and masked updates are sound at a decoder chosen after a basic update. It has no rank. |
| `Lantana/BaseLogic/Ranks/Logic.lean` |  |  |  | The tower of worlds as a model of the logic: the propositions `NoStepIndex.IProp I (GRes G) F`, with ownership of the base (`Tower.instGhostG`) and the registry of invariants of the tower, whose name `(r, i)` has the local name `i` (`Tower.instLogicG`); masked updates are sound at a decoder chosen after a basic update. |
| `Lantana/BaseLogic/Ranks/Ghost/Own.lean` |  |  |  | `iOwn γ a` fits at every rank (`fits_iOwn`) and has the least rank (`iOwn_hasRank`). |
| `Lantana/BaseLogic/Ranks/OrdinalRank.lean` |  |  |  | The ranks of a world, the ordinals, with their numerals, `+` and `max`, which are the operations of the rank order (`Rank.zero_eq_zero`, `Rank.succ_eq_add_one`, `Rank.max_eq_max`), so that `Rank.succ r` and `r + 1` are two spellings of one rank. By instance search: the number of a finite rank (`RankValue`), a rank above another (`RankOffset`), the maximum of numerals (`RankEq.max_numeral`), comparisons (`RankLe.offset`), and the instances of `RankEq` and `RankLe` at `0`, `a + 1` and `max a b`; the tactic `rank_decide` decides comparisons. All of it holds at every world, a variable one included. |
| `Lantana/BaseLogic/Ranks/Floor.lean` |  |  |  | The floor of a proposition in the proof mode: `floor s P` fits at `s` (`floor_hasRank`), `FitsBelow s P` asks that instance search find a rank `r ≤ s` for `P` (`FitsBelow.of_hasRank`), the floor commutes with `∧`, `∨`, `∃` and `∗` (`floor_and`, `floor_or`, `floor_exists`, `floor_sep`), and it is a modality (`modalityFloor`): `imodintro` asks that every hypothesis fit below `s`, `imod` strips it, and the connectives under a floor are destructed and built under it (`intoSep_floor`, `fromSep_floor`, …). |
| `Lantana/BaseLogic/Ranks/IProp.lean` |  |  |  | `WorldSig`, a world signature: the cameras of the first-order ghost state, the ghost state at the ranks with the registry of invariants among its components, and the labels of the registry, with a native label for every raw predicate (`NativeLabel`). It has no rank order: the ranks of every world are the ordinals (`WorldSig.I`, `Ordinals.Ordinal.{u}` for `GF : WorldSig.{u}`). `IProp GF` is the type of propositions of its tower, `IPropAt GF r` those that fit at `r`, and the vocabulary of ranks and of the floor is the package's (`HasRank`, `Fits`, `RankLe`, `floor`). |
| `Lantana/BaseLogic/Ranks/Level.lean` |  |  |  | The ranks of a tower as levels (`Level.ofRank`), with the same least element and successors, so that the maximum of levels is that of ranks (`Level.max_eq_rank_max`). At the ordinals, the ranks of a world, `Level.ofRank` and the levels `Ordinal.instLevel` of `Lantana/Prelude/OrdinalLevel.lean` are one instance up to the unfolding of instances, which an `example` checks. |
| `Lantana/BaseLogic/Ranks/Mask/CoPset.lean` |  |  |  | The names of a mask in the tower are its local names at every rank (`Mask.names_tower`). |
| `Lantana/BaseLogic/Ranks/Mask/FUpd.lean` |  |  |  | `InvGS GF`, the invariant state of a world signature: a stratified interpretation of the labels that reads a native label as its lift (`ReadsNative`), which gives the decoder (`InvGS.toDecGS`), so that the fancy update of `IProp GF` is that of `Lantana/BaseLogic/Mask/FUpd.lean`. |
| `Lantana/BaseLogic/Ranks/Mask/Invariants.lean` |  |  |  | Native storage: a body `P` of rank `r` is stored under the native label of its own representative (`Stored.native`), so `inv N P` needs no other premise. That handle is the tower's `invP` (`inv_eq_invP`), of rank `Rank.succ r` (`HasRank.inv`), and its floor at `r` is `False` (`floor_inv`). The handle of a label of rank `r` fits at `Rank.succ r` (`fits_invL`) and has that rank by instance (`HasRank.invL`). |
| `Lantana/BaseLogic/Ranks/Names.lean` |  |  |  | The labels of a world: `GF.LabelAt r`, the labels of rank `r` (the family `GF.U` over the raw predicates of rank `r`); `GF.Labels`, the labels of the world (a rank, and a label of that rank); `GF.label r u`, the label `u` of rank `r`. |
| `Lantana/BaseLogic/Ranks/ClosedWorld.lean` |  |  |  | `WorldSig.withLabels G U`, the closed world of the cameras `G` whose labels are those of a family `U` with native labels: the registry of invariants over them as its ghost state at the ranks; its ranks are the ordinals, as at every world. It is a `def`, so that the instances stated over a world signature are found at it. `WorldSig.closed G` is `withLabels G NativeOnly`, the closed world with native labels only, at the interpretation that reads them as their lift (`WorldSig.closed.invGS`); `WorldSig.closedWith G N` is `withLabels G (WithNative fun _ => ULift N)`, the closed world with the names `N` beside the native labels, the names written as elements of `N` by coercion (`name`) and an interpretation of the names extended to the labels (`interp`, `fits_interp`). |
| `Lantana/BaseLogic/Ranks/Ghost/Lib/{GhostVar,GhostMap,MonoNat,MonoZ,MonoList,GenHeap}.lean` |  |  |  | The assertions of the ghost-state libraries own ghost state in the base: they have the least rank. |
| `Lantana/BaseLogic/Ranks/{GhostMapP,LockLevel,MonoListP}.lean` |  |  |  | The same for the ghost state in any universe and the lock levels. |
| `Lantana/BaseLogic/Ranks/CInvariants.lean` |  |  |  | A token of a cancelable invariant has the least rank, and the cancelable invariant of a body of rank `r` the next rank. |
| `Lantana/BaseLogic/Ranks/InvHeap.lean` |  |  |  | The body and the assertions of invariant locations have the least rank, and the invariant the next one. |
| `Lantana/BaseLogic/Ranks/Model/{OSat,OWit,ModelHistory,OForest,OFair,MUpd,OPreds}.lean` |  |  |  | The assertions and the interpretations of the model own ghost state in the base: they have the least rank. |
| `Lantana/BaseLogic/Ranks/Model/{OInv,OPredsBase}.lean` |  |  |  | The content of an obligation invariant has the larger of the ranks of its two parts, and the invariant the next rank (`oinv_hasRank`, `oblInv_hasRank`); the other predicates of `Lantana/BaseLogic/Model/OPredsBase.lean` have the least rank. |
| `Lantana/BaseLogic/Ranks/AtWorld.lean` |  |  |  | The classes of the layer at a world: for a class `C_gen` over a ghost signature, `C`, in the same namespace, is its form at a world `GF`, an abbreviation (`ModelGS Idx GF := ModelGS_gen Idx GF.G`, `GhostVarG GF A`, `GhostMapG GF K V H`, …), and `ModelGS.ofNames γ` the model's ghost state at names. Also soundness at a world (`fupd_soundness_emp GF`, the form of `fupd_soundness_emp_gen`) and the fancy update at the invariant state of a world (`InvGS.fupd`). See `docs/history/lantana/port-redesign.md`, §7.1, and `docs/naming.md`, §2. An instance of a class at a ghost signature `G` is one at every closed world of `G` (`WorldSig.closedWith G N`). |
| `Lantana/BaseLogic/Ranks.lean` |  |  |  | Aggregator of the tower side of the layer. |
| `Lantana/BaseLogic.lean` | +5 −0 |  |  | Aggregator of the layer, with `Ranks`. In the ranges: imports the five new or moved modules. |

## 9. `ProgramLogic`

Read `docs/program-logic.md` first.

On `agent/machine` the layer takes Iris-Lean's language classes in place of its own copies. It adds
crashed threads, steps that emit events, and fairness assumptions that a language declares, and it
gains the lifting lemmas in several shapes. `agent/fuel-study` adds four lifting lemmas with a model
update in front of the step, in `Lifting.lean` and `OwnedActions.lean`. The development states the
layer over the interface of section 8, with the order of levels of `Lantana/Prelude/Level.lean`.
It also has `Coind.lean` (the tactic `lwp_coind`), `CallSpec.lean` (call specifications
`lwp.CallSpec_gen`, their order, triples and families over tokens), `Call.lean` (the rules of a
call) and `Closing.lean` (closing a specification, and implemented specifications), see
`docs/program-logic.md`, §2.4; the claims about `lWP`, code stored at a knowledge
(`Lantana/ProgramLogic/Knowledge/Claims.lean`, read along a key in
`Lantana/ProgramLogic/Knowledge/Along.lean`, at a rank of the tower
`Lantana/ProgramLogic/Combined/Claims.lean`, the claims of a world
`Lantana/ProgramLogic/Combined/WorldClaims.lean`, and those of a world whose labels are formulas
`Lantana/ProgramLogic/Combined/Formula.lean`), see `docs/program-logic.md`, §2.5; and under
`Ranks/` the ranks of its assertions and the forms of its classes and structures at a world.

Judgment: `OblForest.lean` is the interface that every program proof uses, so read each new
statement there. `WeakestPre.lean` holds the definition of the logic.

Tests: `LantanaTest/Notation.lean`, `OblForestRules.lean`, `FairRules.lean`, `WeakestPre.lean`,
`Coind.lean`, `Registry.lean`, `OwnedActions.lean`, `LiftingShapes.lean`, `Custody.lean`,
`Interface.lean`, `LantanaTest/HeapLang/SpecRules.lean`, and `LantanaTest/Foundations/`
(section 18).

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `effc218:Lantana/ProgramLogic/EctxLanguage.lean` | deleted −329 |  |  | Lantana's copy of the languages with evaluation contexts; Iris-Lean's `EctxLanguage` replaces it. |
| `effc218:Lantana/ProgramLogic/EctxiLanguage.lean` | deleted −168 |  |  | Lantana's copy of the languages with context items; Iris-Lean's `EctxItemLanguage` replaces it. |
| `effc218:Lantana/ProgramLogic/Trace.lean` | deleted −160 |  |  | Thread pools, traces with the scheduled thread at each position, and behaviors. `Lantana/Temporal/Trace.lean`, `Lantana/Temporal/ThreadSystem.lean` and `Configuration.lean` replace it. |
| `Lantana/ProgramLogic/Language.lean` | +65 −256 |  |  | Only Lantana's additions to Iris-Lean's language interface: the class `Crash` of the crashed threads of a language, `Stuckness.MaybeReducible`, instances for evaluation contexts and `EctxItemLanguage.fill_ctx_step_inj`. Of the thirty-three declarations on `main`, `maybeReducible` and `instComp` survive as `Stuckness.MaybeReducible` and `Language.Context.comp`; the other thirty-one give way to Iris-Lean's. Check `Crash`: it is what a language adds. |
| `Lantana/ProgramLogic/Notation.lean` | +8 −9 |  | +1 −0 | The Rocq annotations are removed and two lines are wrapped. |
| `Lantana/ProgramLogic/Configuration.lean` | new +392 |  | +36 −6 | `Cfg`, the step of a thread `ThreadStep` and the trace step `TraceStep`, indexed by the events they emit. `EventCfg` is a position of a run and `Trace.events` the events so far. Crashed and active threads, the thread-system instances, `Cfg.active_convex`, and fair scheduling as weak fairness (`Cfg.sched_strongFair_iff_weakFair`). Check `Cfg.Active` and `TraceStep`: a stuck thread counts as active and its step is a stutter, while a crashed thread is inactive; fair scheduling reads both. Cleanup: `Cfg.crashed_iff_mem_getElem?` and `Cfg.crashed_set_eq` moved here from ToyMach, stated for any language. |
| `Lantana/ProgramLogic/Fairness.lean` | new +107 |  |  | `Fairness.Assumptions Idx Expr State`: the fairness assumptions that a language declares, with one law, `stutter_ungranted`: a stutter grants nothing. `hold` is their conjunction and `counters` their counters along a run; `move` and `Ungranted` describe a step. `NeverGranted i e₁` says that no step of thread `i` from `e₁` is a granted attempt. |
| `Lantana/ProgramLogic/HistoryInterp.lean` | +151 −99 |  | +2 −3 | The history of configurations as ghost state (`HistGS_gen`), the class `StateInterp_gen` and the history interpretation `historyInterp`. Each entry `HistEntry` now holds the events of the step into it, and `histEvents` collects the events of a history. New: the snapshot of a prefix, `histLb`. The state interpretation of a language receives the events so far. |
| `Lantana/ProgramLogic/TemporalRegistry.lean` | +58 −102 |  | +1 −0 | The registry of the trace layer: an append-only list of entries `RegEntry`, each a marker, an always or an until with its namespace, or a record, at a level, with trace properties over runs with events (`docs/history/lantana/trace-without-step-indexing.md`, §8); the base `regBase` is a prefix of the registry owned in fractions. In the ranges: the registry takes the event type (`RegGpreS`, `RegGS`, `regEntries` and `reg_register` gain `Event`), and an entry held the rank of its content. Renames: `regWf` to `RegWf`, `regRegister` to `reg_register`. Rocq annotations removed. |
| `Lantana/ProgramLogic/TemporalClass.lean` | +25 −27 |  | +1 −2 | `TemporalGS_gen`, the ghost state of the model, the history and the registry; `TemporalInterp_gen`, the interpretation of the temporal layer, which the program logic threads without knowing its content; and `TemporalInterpDec`, an interpretation at every decoder, which the claims take. In the ranges: follows `ModelGS Idx` and the history with events, and no declaration is added or removed. |
| `Lantana/ProgramLogic/OblForest.lean` | +779 −374 |  | +22 −15 | The sealed interface of the model. Ninety-three declaration names are new. Among them: `Th.active`, the bill `Th.carriers` (`Par.bill` for a parent), the counted grants `Fair.count`, `Fair.counts`, `Fair.granted`, the fairness witnesses `Fair.wit`, `Fair.cred`, `Fair.fuels`, and `Th.nodes`. `step_progress` now takes the counts of a step's grants. `parBelow` and `parLe` become `Par.below` and `Par.le`. Read the new statements. |
| `Lantana/ProgramLogic/OblForestRules.lean` | +1051 −421 |  | +9 −51 | The derived rules. New: the discharge of a whole forest `Obl.discharge_forest`, `Fair.countsOn` and the rules of fairness witnesses, the step rules with counts and for crashed threads (`mprog_step_fair`, `mprog_step_crashed`, `mphys_step_crash`), and the rules of `Th.nodes`. About forty names changed (`Obl.fuel_mult` to `Obl.fuel_mul`, `mupd_idemp` to `mupd_idem`). Cleanup: `Obl.fuels_singleton_insert` moved here from `Lantana/Budget/Core/Fund.lean`. |
| `Lantana/ProgramLogic/GPaco.lean` |  |  |  | `Lattice.gpaco_cofix_indexed`: the package's parameterized coinduction for families of propositions at an indexed candidate, the form of the loops of `lWP` (`lwp_cofix_indexed`). |
| `Lantana/ProgramLogic/CallSpec.lean` |  |  |  | Call specifications `lwp.CallSpec_gen Expr Val PROP`, the operations that a thread calls without running them: `C.spec W i E e Q`, with the laws `mono`, `wand`, `not_value` and `mask_mono`, which make the step of `lWP` compatible with its closure at every specification. Their order (`≤`, `∅`, `∪`, the class `Sub` found by instance search in a tree of unions), specifications by triples (`triples`, whose precondition may read the family of weakest preconditions) and families over tokens (`family`), and a call under an evaluation context (`call`, `call_bind`). Check the four laws: every rule of `lWP` at every `J` rests on them. |
| `Lantana/ProgramLogic/WeakestPre.lean` | +226 −269 |  |  | `lWP[J]⟨r, g⟩` is generalized parameterized coinduction over `lwp.stepAt s J`, up to a closure (bind, weakening, model updates, custody of the state interpretation) that is weakly compatible with the step at every call specification `J` (`lwp.clo_wcompatible`): a step is the postcondition of a value, or an update of the thread (`lwp.mupdAt`) before a step of the program (`lwp.pre`, whose step is `lwp.step`) or a call of `J` (`lwp_call`). `r` is usable at once (`lwp_base`), `g` after a step (`lwp_step_intro`), and loops are proved by `lwp_coind`; the plain `lWP` is the greatest fixed point of `lwp.pre` (`lwp_unfold`), and `lwp_unfold_at` unfolds one step at every `J`. In the ranges, `lwp.step` changes: its progress round takes the move of the step under the declared fairness assumptions and the crashed threads, its base model update loses the thread count, and its history entry holds the step's events; `lwpStep` becomes `lwp.step`. New: the custody of the state interpretation, `lwp_stateInterp_mupd` and `lwp_stateInterp_mupd_gen`. Check `lwp.step`: it defines the logic. |
| `Lantana/ProgramLogic/Coind.lean` |  |  |  | The tactic `lwp_coind as IH generalizing …`: it reads a goal `∀ x, H₁ -∗ … -∗ lWP[J]⟨r, g⟩ e …` as a family (`IntoLwpCoind`) and applies the coinduction lemma `lwp_coind_le` through it (`tac_lwp_coind`), at any call specification. |
| `Lantana/ProgramLogic/Call.lean` |  |  |  | The rules of a call of a specification `C` contained in `J`: `lwp.CallSpec_gen.lwp_call_le`, `lwp_call_of_sub` (with `Sub` by instance search), and `lwp_call_triples` for a specification by triples, whose callbacks are at the guarded hypothesis `lwp.judgment s J g g`. |
| `Lantana/ProgramLogic/Closing.lean` |  |  |  | Closing a call specification: client code against `C ∪ J` is client code against `J` when each call of `C` takes one step against `J` into client code against `C ∪ J` (`lwp.CallSpec_gen.lwp_close`). The forms: `lwp_close_guarded` (the implementation of a call is a judgment against `J` with client code against `C ∪ J` as its guarded hypothesis), `lwp_close_union`, `lwp_close_family`, `lwp_close_frame` (a persistent frame that the calls of `J` keep, `Frames`), `lwp_close_triples` and `lwp_close_triples_frame`. Implemented specifications, the way a library closes its specification: `C.Implemented s` (for every `J`, client code against `C ∪ J` is client code against `J`) and `C.ImplementedBy s R` (the same with the handle `R X` of the implementation at a family `X` of client code), each built from plain triples (`.triples`) and unions and used through a `Sub` instance (`.close`, `.close_empty`). Read the statements. |
| `Lantana/ProgramLogic/Knowledge/Claims.lean` |  |  |  | Claims, the side of knowledge (`docs/program-logic.md`, §2.5): a family of claims `lwp.Claims` has a decoder at each knowledge, validity is a step into client code against the runs of the claims held at the knowledge (`runSpec`, a family over the tokens of the claims) joined with the ambient call specification, a consistent knowledge closes its runs (`Consistent.lwp_close`, by `lwp_close_guarded`), and what is known (`known`) is closed by consistency (`known_coind`, `known_consistent`); a claim that is known is the judgment at the decoder at `known` (`known_lwp`). It uses no rank. Read the statements. |
| `Lantana/ProgramLogic/Knowledge/Along.lean` |  |  |  | A family of claims read along a key (`lwp.Claims.Along A' A key G`): its runs are runs of the larger family (`Along.runSpec_le`), its valid claims valid claims of it (`Along.valid`), and a knowledge consistent for the larger family is consistent for it (`Along.consistent`). |
| `Lantana/ProgramLogic/Lifting.lean` | +766 −196 | +155 −29 |  | `agent/machine`: `lwp_lift_step_gen` takes the counts of the assumptions that a step grants. Forms for steps that grant nothing, for crashed threads (`lwp_lift_step_crashed`, `lwp_lift_step_or_crashed`), over the state interpretation (`_si`, `_si_late`) and in the shape of Iris's `wp_lift_step` (`_fupd`, here without the later). `KeepsCrashed`, defined here, says that every step keeps the crash statuses; the forms without `_gen`, other than the stuck and the pure ones, take it. `agent/fuel-study`: three forms `_mupd` with a base model update in front of the step; the forms without the suffix are now their corollaries. |
| `Lantana/ProgramLogic/EctxLifting.lean` | +100 −87 |  | +4 −2 | The lifting lemmas with base steps and base reducibility, for an Iris-Lean `EctxLanguage`. Restated after `Lifting.lean`. |
| `Lantana/ProgramLogic/OwnedActions.lean` | new +423 | +50 −11 | +9 −16 | `Fairness.OwnedActions`: actions that a language declares as data, each owned by a thread. `toAssumptions` gives the declared assumptions; `hold_of_strongFair` and `hold_iff_strongFair` relate them to strong fairness. The owned lifting lemmas rest on `grantsOnly_move`. `agent/fuel-study` adds `lwp_lift_step_or_crashed_fupd_owned_mupd` and derives `lwp_lift_step_or_crashed_fupd_owned` from it. Check the laws `ownGrant` and `grant_changes`: a language proves them of its actions. |
| `Lantana/ProgramLogic/Ranks/{HistoryInterp,TemporalRegistry}.lean` |  |  |  | The history and the registry own ghost state in the base: they have the least rank. |
| `Lantana/ProgramLogic/Ranks/OblForest.lean` |  |  |  | The predicates of the obligation-forest interface have the least rank; the invariant `Obl.inv N k P R` has the rank above the larger of the ranks of `P` and `R` (`Obl.inv_hasRank`), and stored under any label it fits at the rank above the label's (`Obl.fits_inv`). |
| `Lantana/ProgramLogic/Ranks/OblForestRules.lean` |  |  |  | The ranks of the derived predicates (`Obl.variant`, `Fair.countsOn`, `embedFuels`), and the model update as a homomorphism of separating conjunctions on the discrete propositions of the tower (`mupd_sep_homomorphism`). |
| `Lantana/ProgramLogic/Combined/Claims.lean` |  |  |  | Claims at a rank of the tower: the decoder of a knowledge interprets a label of rank `r` by the floor at `Rank.succ r` of its body (`floorInvGS`), so it is stratified at every knowledge, and reads a native label as its lift when the bodies do; the family at a rank (`AtLevel`), with coinduction at the rank (`knownAt_coind`). |
| `Lantana/ProgramLogic/Ranks/AtWorld.lean` |  |  |  | The classes of the layer at a world (`TemporalGS Expr State Event GF`, `StateInterp Expr State Event GF`, `LantanaGS Expr State Event Val GF`, …) and the coinduction hypotheses and call specifications at a world (`lwp.Hyp Expr Val GF`, `lwp.CallSpec`), with the rules of calls and closing in the namespace `lwp.CallSpec`, each the form at a world of the general one (`TemporalGS_gen`, `lwp.Hyp_gen`, …), an abbreviation in the same namespace (`docs/history/lantana/port-redesign.md`, §7.1). The instance of `RegGpreS_gen` at every closed world of its cameras. |
| `Lantana/ProgramLogic/Combined/WorldClaims.lean` |  |  |  | The claims of a world, declared once at a rank `b` (`lwp.WorldClaims`: the body of a label of rank `r` at a knowledge, which reads a native label as its lift, the claims at every decoder of a knowledge, and the fit of the bodies at a knowledge that fits at `b`). Derived, each from `Lantana/ProgramLogic/Combined/Claims.lean`: the decoder at a knowledge (`dec`, the bodies floored at `Rank.succ r`), the family and its rank (`family`, `atLevel`), what is known (`known`, `fits_known`, `known_consistent`), the invariant state there (`invGS`), the global knowledges (`Global`, `Global.fits`), the content of a label (`dec_label`, `Global.dec_label`, `dec_label_known`, the instance `body_stored`), and `known_intro`, `known_coind`, `known_coind_map`, `known_lwp`, `known_lwp_run`. Claims at a rank are a floor of the validity, which runs over every name of the world. See `docs/program-logic.md`, §2.5. |
| `Lantana/ProgramLogic/Combined/Formula.lean` |  |  |  | The claims of a world whose labels are the formulas of the package's syntax (`WorldSig.formulas GS Expr Val S`), with Lantana's masks, the expressions that are not values and a thread with an optional value as the arguments of formulas. A level of the rank `r` (`Formula.ground`, `Formula.logicLevel`) gives the claims of the world at `Rank.succ r` (`Formula.worldClaims`), whose body of a label is its reading; live claims from codes (`Formula.liveClaim`); the decoder reads the label of a code as its meaning at a knowledge that fits (`Formula.dec_code_of_fits`) and stores it at what is known (`Formula.stored_code`); what is known, by coinduction also along a key (`Formula.known_coind`, `Formula.known_coind_key`), runs (`Formula.known_lwp_run`, `Formula.known_lwp`). |
| `Lantana/ProgramLogic/Ranks.lean` |  |  |  | Aggregator of the tower side of the layer. |
| `Lantana/ProgramLogic.lean` | +3 −3 |  |  | Aggregator of the layer, with `Ranks`; the claims are imported by `Lantana.lean`. In the ranges: three imports removed, three added. |

## 10. `Trace`

All changes but the cleanup's are on `agent/machine`. Read `docs/adequacy.md` first, then
`docs/crash-registry.md`; `docs/history/lantana/trace-without-step-indexing.md` gives the design of records,
guarantees and the registry, and its §8 the levels.

The generic part of the layer moved to `Lantana/Temporal`. What stays is adapted to runs with
events, crashed threads and declared fairness assumptions. The crash registry is new: four files of
about 1,800 lines. Guarantees conclude trace properties, so the layer has no trace specification:
the five rows of the files on step-indexed trace predicates, trace specifications and until chains
say "not in the development".

The development states the layer over the interface of section 8, at an order of levels: a
guarantee is at a level, a record is evidence kept in the registry, and the content of a
registered formula is a label read by the decoder (`docs/history/lantana/port-redesign.md`, §5). The forms at the
rank of the content, saved guarantees, the adequacy theorems with a resource of a rank, the crash
registry of a ranked group and the classes at a world are under `Ranks/`; the records as a
stratified knowledge are in `Lantana/Trace/Knowledge/Record.lean`.

Judgment: read the statements of `Lantana/Trace/Adequacy/Temporal.lean` and
`Lantana/Trace/Adequacy/Safety.lean`, the new rules of `TemporalFormulaRules.lean`, and
`CrashRegistry/` in full. Skim the files whose remark reports renames.

Tests: `LantanaTest/TrProp.lean`, `ModelAlloc.lean`, `Guarantee.lean`, `GuaranteeInfer.lean`,
`GuaranteeSaved.lean`, `TemporalFormula.lean`, `TraceCore.lean`, `TraceRules.lean`,
`TraceRun.lean`, `StatementForms.lean`, and the end-to-end tests `Events/`, `Crash/`,
`CrashRegistry/` and `CrashGroup/`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `effc218:Lantana/Trace/TraceProp.lean` | deleted −131 |  |  | Trace properties over Lantana's configurations. `Lantana/Temporal/Trace.lean` holds the generic form and `StateAtom.lean` the atoms. |
| `effc218:Lantana/Trace/TracePropRules.lean` | deleted −336 |  |  | `Lantana/Temporal/TracePropRules.lean` holds the rules, for any type of configurations. |
| `effc218:Lantana/Trace/FairScheduling.lean` | deleted −157 |  |  | `Lantana/Temporal/Fairness/Scheduling.lean` and `Lantana/Temporal/Fairness/FairLabel.lean` replace it. |
| `Lantana/Trace/StateAtom.lean` | new +63 |  | +1 −6 | The atoms of Lantana's trace properties: `TrProp.stateEvents`, a predicate on the state, the events so far and the thread pool, and its case `TrProp.state`, which ignores the events. |
| `3bb28fd:Lantana/Trace/TrIProp.lean` | +55 −67 |  | +4 −5 | Not in the development. In the ranges: two renames, and the generic traces followed. |
| `Lantana/Trace/Adequacy/Alloc.lean` | +27 −30 |  | +1 −1 | `adequacy_alloc_names` now takes the crashed threads and the first events. It hands out each initial thread's bill, its running handle and children only if it is not crashed, and the counts of all fairness assumptions at `0`. No declaration is added or removed. |
| `Lantana/Trace/Adequacy/Step.lean` | +120 −123 |  | +7 −8 | Six renames: `oblsDrop` to `ObligationsDrop`, `oblsThreadActive` to `ObligationsThreadActive`, and their lemmas. The lemmas now take a schedule and its counters (`schedCounters`) instead of a labelled trace. `modelInterp_obligationsThreadActive` rules out a crashed owner through the model (`Th.crashed_modelInterp_not_owner`). |
| `3bb28fd:Lantana/Trace/TrSpec.lean` | +146 −193 |  | +3 −4 | Not in the development: guarantees conclude trace properties (`Lantana/Temporal/Trace.lean`), whose atoms are in `StateAtom.lean`. In the ranges: renames, and the atom of the state and the events. |
| `3bb28fd:Lantana/Trace/TrSpecFixpoint.lean` | +187 −240 |  |  | Not in the development. In the ranges: ten renames to Iris-Lean's suffixes. |
| `Lantana/Trace/Guarantee.lean` | +285 −208 |  | +4 −3 | The guarantee at a level `guarAt` (`P ⊨ₜ[s] G`), over an order of levels `Lv`: whenever `P` holds, the rest of the run satisfies `G`, recorded at `s`. Also `HistTrace`, which relates a history with events to a run, the certificates and bundles of the checks (`cert`, `bundle`), the one-step properties `physStep` and `sysStep` at a level, the records `record`, defined by recursion on the level (`recordBody`), and the classes of state facts `StateFact` and `StateEventsFact`. In the ranges, where the index was a rank and the records had floors (`recordAt`): `Guar` and `histTrace` are renamed `guar` and `HistTrace`, and the one-step property ranges over a schedule, its counters, the counters of the declared assumptions and the fairness witnesses. |
| `Lantana/Trace/Adequacy/RunStep.lean` | +231 −209 |  | +7 −8 | `run_step` simulates one step of a fair behavior with events, with the fairness witnesses above the counters of the declared assumptions; the named thread steps whether it is crashed or not. `TraceState.notStuck`, which asked it of the scheduled thread, becomes `Cfg.NotStuck`, which asks it of every thread of the pool. Read the statement. |
| `Lantana/Trace/GuaranteeRules.lean` | +239 −160 |  | +6 −4 | The rules of `P ⊨ₜ[s] G` at one level, with no side condition: monotonicity (`guarAt_weaken`, `guarAt_mono`, `guarAt_mono_rank`), the connectives, `guarAt_false`, `histLb_record`, the atoms of the state and the events (`guarAt_stateEvents`), and implications with an atom as antecedent (`guarAt_imp_state`, `guarAt_imp_stateEvents`). In the ranges, where the rules were those of `guar`: new rules `guar_false`, `histLb_record`, `guar_stateEvents`, `guar_stateEventsFact`, `guar_imp_state` and `guar_imp_stateEvents`; renames: `_all`, `_ex` to `_forall`, `_exists`, `guar_state_fact` to `guar_stateFact`. |
| `Lantana/Trace/TemporalFormula.lean` | +111 −164 |  |  | The registry state and its base as the interpretation of the temporal layer (`regStateFull`, `regTemporalInterp`, and at every decoder `regTemporalInterpDec`), whose entries hold the invariants, the guarantees and the records at their levels (`regEntryInterp`); the formulas `alwaysIGuarAt`, `untilIGuar` and `untilIDoneGuar`, whose contents are labels read by the decoder; and the class `TemporalRegister_gen` of the layers that register. In the ranges: follows the registry and the model, and no declaration is added or removed. |
| `Lantana/Trace/TemporalFormulaRun.lean` | +191 −180 |  | +14 −13 | The running system `sysOf` gives the registered records (`reads_sysOf`) and has the one-step property at every level (`sysStep_sysOf`, by induction on levels through the check `reg_check`); a registered always or until is read off a run by induction on positions (`always_run`, `until_run`). In the ranges: eleven renames to snake case (`regCheck` to `reg_check`, `alwaysRun` to `always_run`, `untilRun` to `until_run`), and the run lemmas follow the new one-step property: they take the schedule, the counters of the declared assumptions and the fairness witnesses. |
| `3bb28fd:Lantana/Trace/UntilChain.lean` | +52 −78 |  | +39 −39 | Not in the development. In the ranges: three renames, and the cleanup spelled the abbreviation out in every name of the file. |
| `Lantana/Trace/Adequacy/Temporal.lean` | +169 −102 |  | +9 −16 | Theorem 1 over the interface, `lwp_adequacy_temporal_at`: if the initial resources give a resource that guarantees `G` at some level, every fair behavior with events from the initial configuration on which the declared fairness assumptions hold satisfies `G`. Its forms `_si_late` ask for the state interpretation after the initial pieces are handed out, and its forms `_dec_late` choose the decoder after a basic update. The forms with a resource of a rank are in `Lantana/Trace/Ranks/Adequacy/Temporal.lean`. In the ranges: `lwp_adequacy_temporal` and `lwp_adequacy_temporal_at` over runs with events and under the declared fairness assumptions, and the new `lwp_adequacy_temporal_si_late`. Read the statements. |
| `Lantana/Trace/TemporalFormulaRules.lean` | +797 −237 |  | +10 −18 | The rules of `alwaysIGuarAt`, `untilIGuar` and `untilIDoneGuar`: access, registration, allocation, discharge and fractions; the discharge with the invariants open, of one until and of a forest (`untilIGuar_discharge_opened_forest`); an until taken apart into its share and its persistent part (`untilIGuar_split`, `untilIGuarPers_*`), on which the crash registry stands. The rules of the short forms are in `Lantana/Trace/Ranks/TemporalFormulaRules.lean`. In the ranges: thirty-five new rules, most in three forms (`untilIGuar`, `untilI`, `finallyI`). |
| `Lantana/Trace/Adequacy/Safety.lean` | +333 −103 |  | +18 −23 | Safety with crashed threads over the interface: no thread is ever stuck, and a terminated initial thread satisfies its postcondition (`Cfg.IfTermVal`; `lwp_adequacy_safety_gen`); with the temporal property of Theorem 1, `lwp_adequacy_temporal_safety_at` and `lwp_adequacy_temporal_notStuck_at`. Each has forms `_si_late` and `_dec_late` (`lwp_adequacy_safety_si_late_gen`, `lwp_adequacy_safety_dec_late_gen`). The forms with a resource of a rank are in `Lantana/Trace/Ranks/Adequacy/Safety.lean`, and the forms at a world of the safety theorems, `lwp_adequacy_safety` and its forms, in `Lantana/Trace/Ranks/AtWorld.lean`. In the ranges: new `lwp_adequacy_temporal_safety`, `lwp_adequacy_temporal_notStuck`, and a form `_si_late` of each theorem. |
| `Lantana/Trace/Adequacy.lean` |  |  |  | Aggregator of the five files of adequacy. |
| `Lantana/Trace/CrashRegistry/Basic.lean` | new +1143 |  | +12 −46 | The registry: one always formula for each group of threads that one step can crash together. `Spec_gen` and `Readings`, allocation, registration, opening, and the guarantee (`guarAt_content`). A specification names the labels that it admits for the contents of its promises (`Spec_gen.labels`). The largest file of the layer; read with `docs/crash-registry.md`. |
| `Lantana/Trace/GuaranteeInfer.lean` | +172 −208 |  | +3 −3 | The inference of guarantees at a level: `GuarOfAt s P G` infers `G` from the shape of `P` and `IntoGuarAt s P G` checks a given `G`; existentials are ghost or trace-visible (`SimplExistsAt`). The instances for the temporal formulas, which compare ranks, and the examples are in `Lantana/Trace/Ranks/GuaranteeInfer.lean`. In the ranges: renames of the inference instances and of the examples (`ex_*` to `example_*`), and an instance for the facts of the state and the events. |
| `3bb28fd:Lantana/Trace/TrSpecModel.lean` | +38 −38 |  | +6 −6 | Not in the development. In the ranges: one rename, and `ModelGS Idx` followed. |
| `Lantana/Trace/CrashRegistry/Crash.lean` | new +270 |  | +12 −30 | The crash of a group. The killer holds `members γ js`. `crash_acc` takes the nodes and the promises' shares out of the live registry, `crash_at` discharges the whole forest in one model update, and `crash_nodes` hands the emptied nodes in. `crash_open`, `crash_close_at` and `crash_close_si_at` are the shapes around a step. |
| `Lantana/Trace/CrashRegistry/Operations.lean` | new +431 |  | +7 −13 | The members' operations on a live registry, with their guarantees at explicit levels: `promise_create_at`, `promise_discharge_at`, `promise_discharge_drop_at`, `promise_discharge_mupd_at`, `promise_acc`, `promise_move`, `member_add`, `member_end`. The forms of a ranked group, without the suffix `_at`, are in `Lantana/Trace/Ranks/CrashRegistry/Operations.lean`. |
| `Lantana/Trace/CrashRegistry/Traces.lean` | new +56 |  | +5 −4 | Response properties from a group's reading, with no ghost state in the statement: `eventually_of_spec` at one position and `leadsTo_of_groups` across the groups of a run. Items 4 and 5 of the ToyMach theorem come from these. |
| `Lantana/Trace/GuaranteeRec.lean` | +70 −98 |  |  | Guarantees at a level of the fixpoints of trace properties (`guarAt_gfp_coind`, `guarAt_gfp_canon`, `guarAt_lfp_rank`, `guarAt_lfp_fold`). In the ranges: follows renames, and no declaration is added or removed. |
| `Lantana/Trace/CrashRegistry.lean` | new +10 |  |  | Aggregator of the crash registry. |
| `Lantana/Trace/Knowledge/Record.lean` |  |  |  | The records as stratified knowledge: `record` is the stratified knowledge of its body with a constant validity (`record_eq_knownStrat`), since the body at a level reads only the records below it. |
| `Lantana/Trace/Ranks/Guarantee.lean` |  |  |  | In the tower the levels are the ranks (`Level.ofRank`): `P ⊨ₜ G` (`guar`) is the guarantee at the rank found for `P`, and `TrProp.canon Q` the canonical property at the rank found for `Q`. |
| `Lantana/Trace/Ranks/GuaranteeRules.lean` |  |  |  | The rules of `P ⊨ₜ G` as those of `P ⊨ₜ[s] G` at the rank found, with the ranks of the parts as side conditions (`guar_sep`), among them `guar_false`, `guar_stateEvents`, `guar_stateFact` and `guar_imp_state`; the canonical property and its completeness. |
| `Lantana/Trace/Ranks/TemporalFormula.lean` |  |  |  | The short forms, at the rank of a content stored under its native label: `alwaysIGuar N P G` is `alwaysIGuarAt s N P G`, with `alwaysIAs`, `alwaysI`, `untilI`, `finallyI` and `untilIDone`. |
| `Lantana/Trace/Ranks/TemporalFormulaRules.lean` |  |  |  | The rules of the short forms as instances of the common ones, with the canonical readings, among them the opening of a set of untils or of finallys at the namespaces `N₀.@k` (`untilI_acc_assigned_set_ndot`, `finallyI_acc_assigned_set_ndot`). |
| `Lantana/Trace/Ranks/TemporalFormulaRun.lean` |  |  |  | A registered `alwaysI` or `untilI` guarantees its formula at every level above its own (`guarAt_alwaysIGuar`, `guarAt_untilI`) and at the rank found (`guar_alwaysIGuar`, `guar_untilI`). |
| `Lantana/Trace/Ranks/GuaranteeInfer.lean` |  |  |  | The inference instances for the temporal formulas, which compare the rank of the content with the level (`RankLe`), decided at every world by instance search on the ordinals (`RankLe.offset`, `Lantana/BaseLogic/Ranks/OrdinalRank.lean`); the examples of inference. |
| `Lantana/Trace/Ranks/GuaranteeRec.lean` |  |  |  | Guarantees of fixpoints at the rank of the content (`guar_gfp_coind`, `guar_lfp_fold`, …), and "infinitely often" as the guarantee of an always over a finally (`guar_always_finally`). |
| `Lantana/Trace/Ranks/GuaranteeSaved.lean` | +26 −34 |  |  | `3bb28fd:Lantana/Trace/GuaranteeSaved.lean` in the ranges. Saved guarantees, for a world whose ghost state at the ranks holds saved propositions: `savedGuar γ P G` is a saved proposition of the rank of `P` with the validity of its guarantee, `savedGuar_alloc` is a fancy update, `savedGuar_agree` concludes an equation, and `requestMapInv s γm G` takes the rank bound `s` of its formulas. In the ranges: renames. |
| `Lantana/Trace/Ranks/Adequacy/Temporal.lean` |  |  |  | Theorem 1 with a resource of a rank, `lwp_adequacy_temporal`: the resource guarantees `G` at its rank, and the premise is a case of that of `lwp_adequacy_temporal_at` (`premise_of_premiseAt`). Forms `_si_late` and `_dec_late`, the latter choosing the invariant state after allocation. Read the statements. |
| `Lantana/Trace/Ranks/Adequacy/Safety.lean` |  |  |  | `lwp_adequacy_temporal_safety` and `lwp_adequacy_temporal_notStuck` with a resource of a rank, and their forms `_si_late`. |
| `Lantana/Trace/Ranks/CrashRegistry/Basic.lean` |  |  |  | A ranked group (`Spec_gen.Ranked`): its labels are those of rank at most `s`, and its link and dead state have the least rank. The ranks of the registry's assertions (`promisePers_hasRank`, `content_hasRank`). |
| `Lantana/Trace/Ranks/CrashRegistry/{Operations,Crash}.lean` |  |  |  | The operations and the crash of a ranked group, with formulas, resources and facts of ranks at most `s` and the guarantees at their own ranks, under the names without `_at` (`promise_create`, `promise_discharge`, `crash`, `crash_close`). |
| `Lantana/Trace/Ranks/CrashRegistry.lean` |  |  |  | Aggregator of the crash registry at the ranks. |
| `Lantana/Trace/Ranks/AtWorld.lean` |  |  |  | The classes of the layer at a world (`TemporalGpreS Idx Expr State Event GF`, `CrashRegistryG GF Tag`, `TemporalRegister Expr State Event GF`) and the specification of a crash group (`CrashRegistry.Spec Expr State Event GF Tag s`), each the form at a world of the general one (`TemporalGpreS_gen`, `CrashRegistry.Spec_gen`, …); the safety adequacy theorems at a world, `lwp_adequacy_safety`, `lwp_adequacy_safety_si_late` and `lwp_adequacy_safety_dec_late`, the forms of `lwp_adequacy_safety_gen` and its forms, called with `(GF := W)`; the premise of the last chooses the invariant state of the world after basic updates (`docs/history/lantana/port-redesign.md`, §7.2). The instances of `TemporalGpreS_gen` and `CrashRegistryG_gen` at every closed world of their cameras. |
| `Lantana/Trace/Ranks.lean` |  |  |  | Aggregator of the tower side of the layer. |
| `Lantana/Trace.lean` | +2 −3 |  |  | Aggregator of the layer, with `Ranks`; `Lantana.lean` imports `Lantana/Trace/Knowledge/Record.lean`. In the ranges: three imports removed; `StateAtom` and `CrashRegistry` added. |

## 11. `HeapLang`: the language and its logic

All changes but the cleanup's are on `agent/machine`. See `docs/program-logic.md`, §4 and §5, and
`docs/fairness.md`.

The language keeps its behavior: labels and `chooseNat`, no events, no crashed thread. It becomes an
instance of Iris-Lean's `EctxItemLanguage`, and a program may declare which `chooseNat` is fair.
The development states its logic over the interface of section 8; `Ranks/` has the ranks of its
assertions and its classes at a world.

Tests: `LantanaTest/HeapLang/Language.lean`, `Laws.lean`, `FairnessDecl.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/HeapLang/Syntax.lean` | +28 −119 |  | +4 −6 | Renames: `loc_add_*` to `Loc.add_*`, and the constructors `Exp.unop`, `Exp.binop` to `Exp.unOp`, `Exp.binOp`, which Iris-Lean spells `unop`, `binop`. Rocq annotations removed. |
| `Lantana/HeapLang/Notation.lean` | +31 −28 |  |  | Renames: `unexpBinop`, `unexpUnop` to `unexpBinOp`, `unexpUnOp`. |
| `Lantana/HeapLang/Semantics.lean` | +34 −79 |  |  | The state predicates are capitalised: `PointsToSat`, `ThreadExprSat`, `FreedSat`. Rocq annotations removed. |
| `Lantana/HeapLang/Instances.lean` | +70 −108 |  | +3 −3 | HeapLang as an Iris-Lean `EctxItemLanguage`, with no events (`events_eq_nil`) and no crashed thread (`instCrash`, `not_crashed`). The lemmas on the values of base steps are renamed. |
| `Lantana/HeapLang/Fairness.lean` | new +141 |  | +2 −2 | `FairChoices Idx`: the fair choices that a program declares, each a thread's `chooseNat` granted by some results. `toAssumptions` derives the declared assumptions, and `hold_iff_strongFair` relates them to strong fairness. `MovesAt` gives the moves of a `chooseNat` step. |
| `Lantana/HeapLang/PrimitiveLaws.lean` | +290 −240 |  |  | The ghost state `HeapGS_gen` (the temporal layer, the heap and the thread-expression map), the token `threadExpr i C e`, the state interpretation `stateInterp`, and the primitive laws of `lWP[J]⟨r, g⟩`. In the ranges: the primitive laws under the program's fair choices. `lwp_heap_step` now excludes `chooseNat`, and `lwp_chooseNat` holds only for a thread with no declared fair choice. New: `lwp_chooseNat_gen`, `lwp_chooseNat_fair`, `lwp_chooseNat_count`, and `lwp_heap_step_of_ungranted` for the steps that grant nothing. Four helpers are gone. |
| `Lantana/HeapLang/ProofMode.lean` | +87 −163 |  |  | The step tactics find the fuel on the bill: `findKidsFuel` becomes `findBillFuel`. Three helper lemmas are gone. |
| `Lantana/HeapLang/TemporalLaws.lean` | +24 −30 |  | +1 −0 | One rename, `state_pointsToSat_freedSat`. |
| `Lantana/HeapLang/Ranks/PrimitiveLaws.lean` |  |  |  | The token `threadExpr i C e` and the state interpretation own ghost state in the base: they have the least rank. |
| `Lantana/HeapLang/Ranks/AtWorld.lean` |  |  |  | HeapLang's ghost state at a world, `HeapStateGS GF` and `HeapGS GF` (`HeapGS GF := HeapGS_gen GF.I GF.G`, with the temporal layer at the levels of the world), the forms at a world of `HeapLang.HeapStateGS_gen` and `HeapLang.HeapGS_gen`. |
| `Lantana/HeapLang/Ranks.lean` |  |  |  | Aggregator of the tower side of the language. |
| `Lantana/HeapLang.lean` | +8 −5 |  | +2 −2 | Aggregator, with the overview of the directory. It imports `Fairness` and `Ranks`. |

## 12. `HeapLang`: the examples

`agent/machine` moved the examples from `Lantana/Examples/` to `Lantana/HeapLang/Examples/`, and the
ghost-state files `GhostMapP` and `LockLevel` to `Lantana/BaseLogic/` (section 8).
`agent/fuel-study` touches them only in the cleanup. Git pairs each moved file with its source,
except three that it reports as a deletion and an addition, because less than half of their lines
are the same.

The same changes recur in every file:

- The Rocq annotations are removed.
- The namespaces of invariants get full names: `N` becomes `flagN`, `Na` becomes `alwaysN`.
- `*_impl` becomes `*_external_subset`. The end-to-end theorems are named `adequacy`,
  `safety_adequacy` and `liveness_safety` inside the namespace of the example, except in `FlagFork`
  (`main_adequacy`) and `TicketLock2Client` (`ticketLockClient_adequacy`). The three clients over
  the stable flag keep the prefix of the client they run again (`flagClient_adequacy`), as
  `docs/naming.md`, §3 allows.
- An end-to-end theorem is about a behavior of the thread system of runs,
  `Trace (EventCfg Exp State Empty)`, under `fairScheduling` and the declared assumptions. The
  declared assumptions are empty in every example but the coin.

In the development the examples are written at one world `GF`, with the classes at a world
(`variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]`;
`docs/history/lantana/port-redesign.md`, §7), and the closed world of their corollaries is built from the cameras
of `Cameras.lean`. No example names the type of propositions: a proof finds `IProp GF` from its
goal, and a statement that nothing else fixes is ascribed (`⊢@{IProp GF}`).

`Coin.lean` is the only new example.

Judgment: read `Coin.lean` and one client, for instance `FlagClient.lean`, in full. For the others,
compare the statements of the end-to-end theorems before and after.

A task of the handoff is stored in an invariant as the floor of its judgment at the task rank
`rt` (`Handoff`, `HandoffClient`). The task queue stores a task as the floor of its judgment in a
family `X` (`Task.lean`, which the ranges do not have, and `TaskQueue.lean`), and its tasks are
client code against the call specification of its `putTask`; the reentrant client, in
`TaskQueueClient.lean` and `TaskQueueFlagStableClient.lean`, puts its successor into the queue
that stores it and is client code by coinduction (`docs/history/lantana/port-without-step-indexing.md`, §4). The
ticket lock also has a call specification, which it implements, with two clients proved against
it (`TicketLock2Iface.lean`, `TicketLock2IfaceClient.lean`, `TicketLock2IfaceContended.lean`,
which the ranges do not have).

Check: a trace property that end-to-end theorems conclude is weaker than its docstring says,
`TicketLock2Client.clientSpec`. It is inherited from `main`; the row of its file says why.

Tests: `LantanaTest/HeapLang/Examples*.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `effc218:Lantana/Examples.lean` | deleted −31 |  |  | The aggregator; `Lantana/HeapLang/Examples.lean` replaces it. |
| `effc218:Lantana/Examples/World.lean` | deleted −188 |  |  | Deleted here; it continues as `World.lean` below (34% of the lines are the same). |
| `effc218:Lantana/Examples/NonstrictMove.lean` | deleted −205 |  |  | Deleted here; it continues as `NonstrictMove.lean` below (41%). |
| `effc218:Lantana/Examples/TicketLock2Client.lean` | deleted −372 |  |  | Deleted here; it continues as `TicketLock2Client.lean` below (49%). |
| `Lantana/HeapLang/Examples/Cameras.lean` |  |  |  | `exG Idx`, the cameras of the examples with fairness assumptions indexed by `Idx`: those of the obligation model, the registry and the history of HeapLang, its heap and thread map, and those of the examples. HeapLang's ghost state for the adequacy corollaries over any ghost signature (`HeapStateGpreS_gen`, `HeapStateGS_gen.ofNames`, `heapState_init`) and `init_threads` over any model of the logic. It needs no model of the logic. |
| `Lantana/HeapLang/Examples/ExtendedInt.lean` | moved +20 −33 |  | +1 −3 | Integers extended with `±∞` and the comparison `lt`. One rename, `LtRel`. |
| `Lantana/HeapLang/Examples/Flag.lean` | moved +115 −137 |  | +5 −5 | The flag: `0` until it is set to `1`, with `wait` fair by induction on the witness layer. Namespaces renamed; `flagTrSpec_impl` becomes `flagTrSpec_external_subset`. |
| `Lantana/HeapLang/Examples/Lib.lean` | moved +39 −50 |  | +2 −2 | Lemmas shared by the examples: `bigSepS_pair`, `pointsTo_halves`, `ghostMapElem_halves`, and `threadExpr_terminate_finally`, the discharge of a `finallyI` by a thread that has returned. In the ranges it also held HeapLang's ghost state for the adequacy corollaries (`HeapStateGpreS`, `heapState_init`, `HeapStateGS.ofNames`, declared in `Lantana.HeapLang` through `_root_`), which the development keeps in `Cameras.lean`; `init_threads` is new; `oblFuels_subset` and `bigSepS_insert_oids` are gone. |
| `Lantana/HeapLang/Examples/FlagStable.lean` | moved +112 −141 |  | +4 −4 | The flag whose set state is an invariant of its own, so that the guarantee says it stays `1`. Namespaces renamed. |
| `Lantana/HeapLang/Examples/Handoff.lean` | moved +103 −106 |  | +6 −10 | A handoff cell with a higher-order specification of tasks, stored in its invariant as the floors of their judgments at the task rank `rt` (`floor rt (taskAt ℓt μ f a K)`). Namespaces renamed; `guar_exHandoff` becomes `guar_exists_isHandoff`. |
| `Lantana/HeapLang/Examples/Nondet.lean` | moved +69 −71 |  | +3 −7 | Waits nested to a depth chosen by `chooseNat`, whose caller's fuel is at layer `ω`. No declaration is added or removed. |
| `Lantana/HeapLang/Examples/TicketLock.lean` | moved +356 −408 |  | +10 −12 | The ticket lock that can be deleted (§7.1 of the paper), about 2,000 lines. Eleven renames of namespaces and lemmas; the other changed lines follow the interface. |
| `Lantana/HeapLang/Examples/TicketLock2.lean` | moved +162 −210 |  | +4 −8 | The starvation-free ticket lock. Six renames; `fairLockSf` becomes `fairLockStarvationFree`. |
| `Lantana/HeapLang/Examples/Queue.lean` | moved +232 −254 |  | +2 −4 | The queue protected by a ticket lock (§7.2). Three renames. |
| `Lantana/HeapLang/Examples/TicketLockMono.lean` | moved +251 −319 |  | +2 −4 | The ticket lock whose guarantee records that `next` never decreases. Six renames. |
| `Lantana/HeapLang/Examples/Task.lean` |  |  |  | Stored tasks: `taskAt X ℓt μ f a K`, the run of `f a` that discharges `K`, over a family `X` of judgments, and `isTask r X ℓ f a K`, its floor at the rank `r`; both are monotone in `X`. |
| `Lantana/HeapLang/Examples/TaskQueue.lean` | moved +142 −148 |  | +5 −12 | The task queue with a forked worker (§7.3). It stores each task as the floor of its judgment in a family `X` (`isTaskQueueOf r X ql γ ℓ`); its tasks are client code against the specification of `putTask` (`putSpec`, `taskQ`), which the queue implements with its handle at the family of its tasks (`putSpec_implementedBy`), so that with the handle they are plain judgments (`putSpec_close`). In the ranges: `taskQueue_release_progress` becomes `release_progress`, and the helper `oblFuels_empty` is gone. |
| `Lantana/HeapLang/Examples/World.lean` | new +210 |  | +1 −1 | The closed world of the adequacy corollaries, `ExFairGF Idx` at the index type of the declared assumptions (`ExGF` at `Empty`): the closed world (`WorldSig.closed`) of the cameras `exG Idx` of `Cameras.lean`, with the ghost-state classes of the examples at it, the form at a world `HeapStateGpreS GF` of `HeapStateGpreS_gen`, and the cameras of HeapLang's ghost state at every closed world of its cameras (`heapStateGpreS`). In the ranges it gained the slots for the bill map and the fairness witnesses. |
| `Lantana/HeapLang/Examples/CertDischarge.lean` | moved +111 −113 |  | +1 −1 | A test of the adequacy proof: a commitment discharged in the pre-step modality of a store. The end-to-end theorems are renamed. |
| `Lantana/HeapLang/Examples/FlagClient.lean` | moved +147 −142 |  | +10 −10 | One thread sets the flag and another waits for it. The reference client: `pre`, `init`, `adequacy`, `safety_of`, `safety_adequacy`, `liveness_safety`. |
| `Lantana/HeapLang/Examples/FlagFork.lean` | moved +115 −110 |  | +5 −5 | The program `main` of §2 of the paper: a flag set by a forked thread. Three renames. |
| `Lantana/HeapLang/Examples/HandoffClient.lean` | moved +149 −143 |  | +6 −10 | The program `handoffMain` of §5.2. The end-to-end theorems are renamed. |
| `Lantana/HeapLang/Examples/NonstrictMove.lean` | new +216 |  | +4 −4 | A move below an obligation of the same layer is unsound: a loop that never pays, and its refutation. `N`, `nonstrictMove_unsound` and `nonstrictMove_absurd` become `nonstrictN`, `unsound` and `absurd`, and `loopRun_traceStep` is new, as in `Paradox`. |
| `Lantana/HeapLang/Examples/Paradox.lean` | moved +183 −204 |  | +12 −11 | The no-fuel rule `LwpNoLc`, a pure step that pays no fuel, and two loops `rec loop _ := loop ()`. No theorem assumes the rule: thread `0`'s loop by the rule would need the coinduction hypothesis after a step whose continuation is a plain `lWP`. The schedule `sched` is gone and `loopRun_traceStep` is new, since a run carries no thread label. |
| `Lantana/HeapLang/Examples/TaskQueueClient.lean` | moved +189 −184 |  | +6 −9 | The reentrant task of §7.3: client code against every `J` that contains the specification of the queue's `putTask`, at every argument, by coinduction (`decrReentrant_putSpec`). In the ranges: the end-to-end theorems are renamed, and `taskQueueClient_init` becomes `init`. Check: `rQueue` asks release progress of some pair of locations `next`, `curr`. The pair `next = curr` satisfies it on every trace, because its premise `c < n` is then false. So the theorems say nothing about the queue's lock, though the docstring says they do. |
| `Lantana/HeapLang/Examples/TicketLock2Client.lean` | new +377 |  | +2 −10 | A client that exports the starvation freedom of the lock through a commitment. `Nr`, `Nc` and `gMain_impl` are renamed; the end-to-end theorems keep their names `ticketLockClient_*`. Check: `clientSpec` asks starvation freedom of some pair of locations, and the pair `next = curr` satisfies it on every trace, because `c < t ≤ n` is then false. So the lock's starvation freedom is not in the statement. |
| `Lantana/HeapLang/Examples/TicketLock2Iface.lean` |  |  |  | The starvation-free ticket lock as a call specification: its three functions as specifications by triples (`initSpec m`, `acquireSpec m`, `releaseSpec m`, their union `lockSpec`) with the pre- and postconditions of its specifications, their calls at every `J` that contains them (`init_specX`, `acquire_specX`, `release_specX`), and `lockSpec_implemented`: the lock implements `lockSpec` at some measures. |
| `Lantana/HeapLang/Examples/TicketLock2IfaceClient.lean` |  |  |  | The client of `TicketLock2Client.lean` proved against the lock's call specification and closed by `lockSpec_implemented`. |
| `Lantana/HeapLang/Examples/TicketLock2IfaceContended.lean` |  |  |  | A contended client against the lock's call specification: the main thread forks a worker, and both acquire and release the lock. |
| `Lantana/HeapLang/Examples/Coin.lean` | new +319 |  | +6 −6 | Thread `0`'s `chooseNat` is the program's one fair choice, granted when it returns `0`. `waitZero` flips until `0`, and the flag client whose writer waits for `0` twice is live under fair scheduling and the coin's strong fairness. It is the worked example of `docs/fairness.md`. |
| `Lantana/HeapLang/Examples/FlagStableClient.lean` | moved +136 −132 |  | +10 −10 | `FlagClient` over the stable flag. One rename. |
| `Lantana/HeapLang/Examples/HandoffFlagStableClient.lean` | moved +147 −141 |  | +4 −6 | `HandoffClient` over the stable flag. Its task registers the formula that the flag stays set, at the temporal layer of the thread that runs it, at task rank three. One rename. |
| `Lantana/HeapLang/Examples/TaskQueueFlagStableClient.lean` | moved +177 −175 |  | +6 −7 | `TaskQueueClient` over the stable flag, at task rank three. Two renames. Its end-to-end theorems conclude the same `rQueue`; see the check on `TaskQueueClient.lean`. |
| `Lantana/HeapLang/Examples.lean` | new +30 |  |  | Aggregator of the examples. |

## 13. `ToyMach`

Read `docs/toymach.md` first; its §11 maps the files to its sections.

ToyMach is new on `agent/machine`: a power thread and, in each era, two harts and one device, which
crash together at a power cut. It is the first language other than HeapLang, and it uses events,
crashed threads, owned fairness assumptions and the crash registry together.

`agent/fuel-study` changes how the machine pays, in ten files. Every instruction of the code is
followed by a jump to the next label, a boundary that the caller pays with `hartLarge`. A hart's
entry in the ledger, which already paid the instructions that move on, also pays a blocked store,
and the device's entry holds fuel at the rank of its program.

In the development the files fall into two parts. The language and its rules are stated over the
interface of section 8, as HeapLang's are, in three groups:

- the language and its runs, with no logic: `Lang.lean` to `SpecNoStuck.lean`;
- the ghost state and the rules: `Resources.lean` to `RulesAt.lean`;
- the readings of the system's formulas on traces and the steps on traces to the theorem:
  `Readings.lean`, `Safety.lean` and `Liveness.lean`.

The verified system is a development at one world `GF` of the tower, as an example is
(`Ranks/`; `docs/history/lantana/port-redesign.md`, §7): the classes at a world and the ranks of the ghost state;
the eras' crash registries and the invariants of the safety properties, whose contents are stored
natively at their ranks; the proofs of the threads, `EraCut.lean` to `Programs.lean`; the closed
world `ToyGF` with adequacy at it; and the theorem `toy_theorem`. `scripts/check-surface.py` reads
its files as a user's, but the forms at a world (`AtWorld.lean`) and the closed world
(`World.lean`).

Judgment: `Lang.lean`, `Spec.lean`, `SpecBytes.lean`, `SpecNoStuck.lean`, `Fairness.lean` and the
statement of `toy_theorem` (`Lantana/ToyMach/Ranks/Liveness.lean`) say what is proved, so read them
in full. The other files of the first group are proofs about the runs.

Tests: `LantanaTest/ToyMach/`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/ToyMach/Lang.lean` | new +207 | +35 −12 | +7 −17 | The language: the expressions of the three kinds of thread, the state, the steps and their events, and the `Crash` instance. `agent/fuel-study`: each of eight labels holds one instruction followed by the jump to the next label, `stop` excepted, in the order of the old programs, and a hart's program starts with a jump. Check: `instCrash` counts the power thread as crashed in every state, so fair scheduling asks nothing of it. |
| `Lantana/ToyMach/Prog.lean` | new +88 | +33 −1 | +1 −1 | `Prog.Below`: what is left of a program after an instruction that moves on; the order is well-founded. `agent/fuel-study` adds `DevProg.Below` for the device's two program points, and `below_or_of_devStep`. |
| `Lantana/ToyMach/Step.lean` | new +351 |  | +7 −11 | The step of each kind of thread as an `iff` to rewrite with, a hart's step by instruction and the device's by arm, and what a step emits and forks. No thread is stuck: `MState.ViewOk` holds after a reset and every step keeps it, so every thread can step (`reducible_of_viewOk`). |
| `Lantana/ToyMach/Shape.lean` | new +251 |  | +3 −2 | `Shape tp σ`: the pool is the power thread followed by the three threads of each generation powered on. It holds initially and every step keeps it. |
| `Lantana/ToyMach/Spec.lean` | new +238 |  | +8 −15 | Items 2 to 4 of the theorem as trace properties, over the language and the trace definitions only: the events are well formed, eras of `powerOn`, bytes, `powerOff` with the bytes of each a prefix of `1, 2` (`eventsWellFormed`); `resvSafe`; `secHaltsLive`. Also the initial configuration `initState`, `initPool`. Read in full. |
| `Lantana/ToyMach/Runs.lean` | new +204 |  | +12 −23 | Facts of the machine's behaviors that need no logic, stated with the trace operators. No step lowers the generation; a step from a live era keeps it live, or is the cut. |
| `Lantana/ToyMach/SpecBytes.lean` | new +33 |  | +1 −2 | Item 5 as a trace property with no ghost state: whenever era `g` is live and has sent more than `n` bytes, eventually it has emitted more than `n` bytes or the power is off. |
| `Lantana/ToyMach/BytesLive.lean` | new +115 |  | +5 −5 | Item 5 on a behavior, from the trace reading of the device's promises, by induction on the bytes not yet emitted. |
| `Lantana/ToyMach/Crash.lean` | new +266 |  | +4 −33 | The crashed threads under the toy's `Crash` instance. A step of a hart or of the device keeps the statuses, the power thread is crashed wherever it is, and the cut crashes the three threads of the current generation. Cleanup: the lemmas on the crashed threads of a configuration moved to `Lantana/ProgramLogic/Configuration.lean`. |
| `Lantana/ToyMach/Fairness.lean` | new +421 |  | +14 −22 | The declared assumptions, three families of actions, each owned by a thread: a store becomes visible to a hart at a load, a hart at a store progresses, the device at its loop head takes its pop arm. Read the three actions: they are hypotheses of the theorem. |
| `Lantana/ToyMach/SpecNoStuck.lean` | new +28 |  | +1 −1 | Item 1 as a trace property: always, no thread of the pool is stuck. It is stated apart because `Cfg.NotStuck` is defined in the adequacy layer. |
| `Lantana/ToyMach/Resources.lean` | new +1158 | +479 −61 | +25 −80 | The ghost state (the classes `ToyGpreS_gen` and `ToyGS_gen`) and the state interpretation, with a ledger that holds an entry for each thread. `agent/fuel-study`: a hart's entry holds fuel at the rank of its program scaled by `hartUnit`, the count of `progress i`, which `ThOwns` leaves out of the weakest precondition, and a reserve that pays a blocked store (`hartFair`, `hartFair_refresh`). Also new: the unit `hartLarge`, and fuel at the rank of the program in the device's entry. Cleanup: `eraMirror_reset` moved here from `Programs.lean`, `ghostVar_halves_alloc` is public, and `mem_oblIds_insert` is deleted. Its ranks, and the guarantee of a record of a halted hart at its rank (`guar_hartHalted`), are in `Lantana/ToyMach/Ranks/Resources.lean`. |
| `Lantana/ToyMach/BaseLemmas.lean` | new +770 | +287 −102 | +20 −70 | The weakest preconditions `wpHartAt`, `wpDevAt` and `wpPower`, and the base lemmas from the lifting lemmas. `agent/fuel-study`: `wpHartAt` holds every count but `progress i` (`ThOwns`). The entry's reserve pays a blocked store, `hartLarge` pays a jump or a halt, the entry pays the device's step to the pop arm and a large unit its other steps. New: `lwp_step_gen_mupd`, `wpHartAt_congr`, `hart_not_enabled`. |
| `Lantana/ToyMach/Rules.lean` | new +384 |  | +8 −18 | One rule for each instruction of a hart and each program point of the device, at any counts and the empty bill. A rule that takes a fragment of the mirrors has a form `_acc` that opens invariants. |
| `Lantana/ToyMach/Init.lean` |  |  |  | The initial resources: the events parse as eras (`eras_of_eraBytes`), the allocation of the toy's ghost state (`toyGS_alloc`), and the state interpretation at the initial configuration (`stateInterp_init`). |
| `Lantana/ToyMach/RulesAt.lean` | new +809 | +245 −118 | +21 −49 | The rules at exact counts and a bill, for the proofs that wait. `agent/fuel-study`: the hart's rules take `hartLarge` where they took `ℵ`, and the device's rules a large unit where they took a unit. `wpHartAt_store_acc` replaces `wpHartAt_store_wit_acc`, since the ledger pays a blocked store, and `wpHartAt_wit_alloc` asks `ThOwns`. New: the fuel of a lap of boundaries (`lapFuels`, `lapMeasure`, `lapPackage`, `lapPackage_refill`, `lapPackage_fair_refill`). |
| `Lantana/ToyMach/Readings.lean` |  |  |  | The readings of the system's formulas on traces, with no ghost state: the readings of an era's group of the crash registry (`eraReadings`, with `FlagStored` and `DevPopped`), of an era's formula on the reservation (`resvSpec`) and of the global formula (`toySpec`). The formulas are in `Lantana/ToyMach/Ranks/EraRegistry.lean` and `Lantana/ToyMach/Ranks/Invariants.lean`; `Safety.lean` and `Liveness.lean` derive items of the theorem from these readings. |
| `Lantana/ToyMach/Safety.lean` | new +44 |  | +2 −2 | The two safety items on traces, from the reading of the global formula `toySpec`: the events are always well formed, and while the power is on the primary does not hold the reservation. |
| `Lantana/ToyMach/Liveness.lean` | new +192 | +25 −13 | +15 −34 | The logic's side of items 4 and 5, from the reading of the global formula (`always_toySpec_external_subset_secHaltsOrOver`, `always_toySpec_external_subset_devPopsLive`), and the lemmas that give them on a behavior, with the plain form `eventually_plain_of_live`. In the ranges it also held `toy_theorem` with its five items, `toy_theorem_of_strongFair` and `toy_corollary`, which the development proves in `Lantana/ToyMach/Ranks/Liveness.lean`. `agent/fuel-study`: the corollary follows from the lemma `eventually_plain_of_live`. |
| `Lantana/ToyMach/Ranks/AtWorld.lean` |  |  |  | ToyMach's classes at a world, `ToyGpreS GF` and `ToyGS GF`, the forms at a world of `ToyGpreS_gen` and `ToyGS_gen`. The instance of `ToyGpreS_gen` at every closed world of its cameras (`WorldSig.closedWith.toyGpreS`). |
| `Lantana/ToyMach/Ranks/Resources.lean` |  |  |  | The mirrors, the records of the bills and of the halted harts, the hart's fuel, the ledger and the certificate of an era own ghost state in the base: they have the least rank. `guar_hartHalted` is the guarantee of a record of a halted hart at that rank. |
| `Lantana/ToyMach/Ranks/EraRegistry.lean` | new +580 | +3 −4 | +32 −46 | `3bb28fd:Lantana/ToyMach/EraRegistry.lean` in the ranges. Each era is a group of the crash registry at the least rank (`eraSpec g`, ranked: `eraSpec_ranked`), with the readings `eraReadings g`, and the power thread is its killer. Three kinds of promise: `FlagStored`, `SecHalted`, and the device's standing promise `devPops m`. The contents of the promises are stored natively, and the lemmas `guar_…` give the guarantees of their goals at the ranks of their resources (`guar_hartHalted_secHalts`, `guar_storesSnap_flagStored`, `guar_outSnap_devPops`). The power-on starts the registry of its era (`eraRegistry_start`, `wpPower_on_era`). `agent/fuel-study`: three lines of one proof. Cleanup: the lemmas on `eraSpec` that were in `EraCut.lean` and `Harts.lean` are gathered here. |
| `Lantana/ToyMach/Ranks/Invariants.lean` | new +400 |  | +6 −23 | `3bb28fd:Lantana/ToyMach/Invariants.lean` in the ranges. The invariants of the safety properties: `sendInv` for each era, on what was sent and emitted; the always formula `resvAlways` on the reservation; and the global always formula `toyAlways`. Its reading `toySpec` is that the events are well formed and that the current era's formulas hold. Each content has a rank and is stored natively: the contents on what was sent and on the reservation have the least rank, and their invariant and always formula the rank above; the global content has the second rank above the least and the global formula the third. |
| `Lantana/ToyMach/Ranks/EraCut.lean` | new +168 |  | +13 −30 | `3bb28fd:Lantana/ToyMach/EraCut.lean` in the ranges. The power cut on the era's registry: the cut crashes the era's three threads, and the registry hands the power thread what discharges their promises (`wpPower_cut_era`). Cleanup: `eraSpec_dead` moved to `EraRegistry.lean`. |
| `Lantana/ToyMach/Ranks/Wait.lean` | new +248 | +78 −60 | +3 −5 | `3bb28fd:Lantana/ToyMach/Wait.lean` in the ranges. The secondary's wait for the flag: each stale load gives a credit to a fairness witness of the visibility of store `1`. `agent/fuel-study`: the witness's package pays the three boundaries of the next lap, and `spin_exit` is the way from the exit to the halt. |
| `Lantana/ToyMach/Ranks/Harts.lean` | new +553 | +188 −166 | +20 −55 | `3bb28fd:Lantana/ToyMach/Harts.lean` in the ranges. `primary_spec` and `secondary_spec`, with their promises and the invariant on the flag (`storeInv`); a quarter of the stores and the content of the invariant on the flag have the least rank. `agent/fuel-study`: the reserves `primaryReserve` and `secondaryReserve` pay the boundaries, and `wpHartAt_discharge` discharges a promise in front of an instruction. Cleanup: its three lemmas on `eraSpec` moved to `EraRegistry.lean`, and `wpHartAt_of_eraSpec_dead` is deleted. |
| `Lantana/ToyMach/Ranks/Device.lean` | new +280 | +32 −34 | +12 −36 | `3bb28fd:Lantana/ToyMach/Device.lean` in the ranges. The device with its standing promise, discharged and made anew at every pop (`dev_spec_era`). `agent/fuel-study`: `deviceReserve` becomes a large unit and a package of large units. The large unit pays the loop head's first attempt, comes back when the device takes its pop arm, which the ledger pays, and then pays the pop. |
| `Lantana/ToyMach/Ranks/Programs.lean` | new +184 |  | +5 −15 | `3bb28fd:Lantana/ToyMach/Programs.lean` in the ranges. The power thread (`power_spec`), which runs the threads of each era with their promises, and the start `toy_start`, the premise of `toy_adequacy`. Cleanup: `eraMirror_reset` moved to `Lantana/ToyMach/Resources.lean`. |
| `Lantana/ToyMach/Ranks/World.lean` | new +350 |  | +15 −38 | `3bb28fd:Lantana/ToyMach/World.lean` in the ranges, where it also held the allocation `toyGS_alloc`, which the development keeps in `Init.lean`. The closed world `ToyGF` of the toy's cameras (`toyG`, `ToyGpreS`), a world of the tower, and adequacy at the toy: `toy_adequacy` and `toy_adequacy_of_strongFair`, with their forms `_at`, which take a resource of any rank with its guarantee at an explicit rank. Cleanup: its private `ghostVar_alloc_halves` is deleted; it uses `ghostVar_halves_alloc` of `Resources.lean`. |
| `Lantana/ToyMach/Ranks/Liveness.lean` |  |  |  | The toy's theorem: `toy_theorem` with its five items, from one application of adequacy at the closed world `ToyGF` to the start `toy_start`; `toy_theorem_of_strongFair` asks for strong fairness, and `toy_corollary` is the plain form where the power eventually stays on. Read the statements. |
| `Lantana/ToyMach/Ranks.lean` |  |  |  | Aggregator of the verified system at one world, with the classes at a world and the ranks of the ghost state. |
| `Lantana/ToyMach.lean` | new +52 |  | +4 −17 | Aggregator, with `Ranks`. Cleanup: the overview of the directory that its header held is now the table of `docs/toymach.md`, §11. |

## 14. `Budget/Core`

New on `agent/fuel-study`. Read `docs/budget.md`, §1 to §6, first; `docs/history/lantana/budget-questions.md` lists
what is open.

A specification asks one assertion, `Budget.unit G L d`, where it used to ask fuel of a measure that
the prover chose. The core is generic in the language and stated over the interface of section 8,
and `scripts/check-imports.sh` treats it as a layer of its own; `Ranks/` has the ranks of its
assertions. The first four files hold the definitions, their order lemmas, the tactics that
compare layers and depths, and `Cost.measure_le_unit`; `Fund.lean` and `Gas.lean` hold the rules.

Judgment: read `Fund.lean` and `Gas.lean` in full, about 540 lines together.

Test: `LantanaTest/Budget.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/Budget/Core/Layer.lean` |  | new +132 |  | The tactics `layer_lt` and `layer_le`, which prove the comparisons of layers that the rules ask: a hypothesis, numerals and `succ`, a numeral and `ω`, and chains through hypotheses. |
| `Lantana/Budget/Core/Measure.lean` |  | new +77 |  | The order of measures, `μ₁ < μ₂` and `μ₁ ≤ μ₂`, compared at every layer. The depths of functions and the sizes of code are compared with it. |
| `Lantana/Budget/Core/Depth.lean` |  | new +97 |  | The depth of a function is a measure above the depths of the functions it calls (`Depth.above`); the gas of its body is of a depth between them (`Depth.inner`). `Depth.unit` is the measure that a spec asks for each obligation of the bill. |
| `Lantana/Budget/Core/Cost.lean` |  | new +203 | +2 −2 | `Budget.Cost` describes what a piece of code needs: steps, calls, loops and waits. `Cost.measure` pays it. `Cost.measure_le_unit`: the unit of a depth pays every cost whose calls are of lower depths. Check this statement: the framework rests on it. |
| `Lantana/Budget/Core/Fund.lean` |  | new +347 | +4 −19 | `Budget.fund`, `Budget.unit`, `Budget.paid` and `Budget.seed`, with `Budget.pay` from a unit to a paid cost. A paid cost is spent by its parts (`paid_steps`, `paid_call`, `paid_seq`). The other rules: parts of a bill (`_subset`, `_union`, `_insert`), layers, waits (`_wait_ind`, `_fair_ind`), forks (`unit_fork`), seeds (`seed_unit`, `seed_paid`) and new obligations (`new_paid`). Cleanup: `Budget.fuels_insert` moved to `Lantana/ProgramLogic/OblForestRules.lean` as `Obl.fuels_singleton_insert`, and the private `bigSepS_union_2` to `Lantana/BaseLogic/BigOp.lean`. |
| `Lantana/Budget/Core/Gas.lean` |  | new +202 | +14 −10 | `Budget.gas G L d μ` holds a unit for each step of code of a size below `μ`; `Budget.clock` pays a pass of a loop for each step down a rank. Five rules `enter*` start a function, `gas_part` gives a carried obligation its own gas, and `gas_wait_ind` and `gas_fair_ind` run waits. |
| `Lantana/Budget/Core/Ranks/{Fund,Gas}.lean` |  |  |  | Units, funds, payments and seeds are fuel of obligations, ghost state in the base, and gas and clocks are funds: they have the least rank. |
| `Lantana/Budget/Core/Ranks.lean` |  |  |  | Aggregator of the tower side of the core; `Lantana.lean` imports it. |
| `Lantana/Budget/Core.lean` |  | new +12 |  | Aggregator of the core. |

## 15. `Budget/HeapLang`

New on `agent/fuel-study`. `Size.lean` and `ProofMode.lean` are the HeapLang part of the framework
(`docs/budget.md`, §7). The twenty files under `Examples/` restate the examples of section 12 with
`Budget.unit` in place of a measure (`docs/budget.md`, §8).

Each port is in the namespace `Budgeted` of its original and keeps the original's names; the naming
lint has a rule for this. The programs and the trace properties are the originals'. Four examples
are not ported: `Lib` and `World` have no fuel, and `NonstrictMove` and `Paradox` are negative
results about the raw rules.

Judgment: read `Flag.lean`, `FlagClient.lean` and `TicketLock.lean` in full. For the others, compare
each specification with its original and check that it names no measure.

Test: `LantanaTest/Budget.lean`, which checks the axioms of every ported end-to-end corollary.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/Budget/HeapLang/Size.lean` |  | new +55 | +2 −1 | `Exp.size e` counts the nodes of `e` that are not values or variables. The gas tactics choose the sizes they record with it; no rule depends on it. |
| `Lantana/Budget/HeapLang/ProofMode.lean` |  | new +468 | +15 −11 | `tac_gas_step` and the tactics `gas_step`, `gas_pures`, `gas_fuel`, `gas_unit`: a step, the fuel of a step rule or the unit of a call is taken from the gas of the thread's bill. An insertion or a union is paid by one gas for each part, and `S.erase k` or `S \ K` by the gases of `S`. |
| `Lantana/Budget/HeapLang.lean` |  | new +8 |  | Aggregator of the HeapLang part. |
| `Lantana/Budget/HeapLang/Examples/ExtendedInt.lean` |  | new +45 |  | `lwp_lt` with a unit: `lt` has a depth and holds with funds of every layer. |
| `Lantana/Budget/HeapLang/Examples/Flag.lean` |  | new +290 | +5 −1 | `init`, `set` and `wait` each have a depth. `wait` holds with funds of the layers above the flag's obligation, and a new flag carries one unit of fuel at its layer. The first port; start here. |
| `Lantana/Budget/HeapLang/Examples/FlagStable.lean` |  | new +307 |  | The stable flag with units. The code is `Flag`'s, so the depths are `Flag.Budgeted`'s. |
| `Lantana/Budget/HeapLang/Examples/Handoff.lean` |  | new +376 | +1 −1 | The handoff at a layer `ℓ`, for tasks of a depth `d`. A task asks a unit of the depth `d` at a layer below `ℓ`; inboxes and containers are obligations of the layer `ℓ` with one unit of fuel. The invariant is restated with this fuel. |
| `Lantana/Budget/HeapLang/Examples/Nondet.lean` |  | new +272 |  | `nest x n` holds with funds at the layers from `2 n` up, and `nondet` at the layers from `ω` up. The obligation of a pass's flag pays the forked thread that sets it. |
| `Lantana/Budget/HeapLang/Examples/TicketLock.lean` |  | new +1331 | +8 −2 | The four specifications of the lock that can be deleted. The next owner's unlock obligation holds one unit, so the lock invariant and `isFairLock` are restated. The loop of `acquire` is a clock on the tickets ahead, with a wait for each holder. The largest port, about 1,300 lines. |
| `Lantana/Budget/HeapLang/Examples/TicketLock2.lean` |  | new +623 | +4 −2 | The starvation-free lock. `acquire` has its funds at a layer at or above `ℓ + ω` for a lock of the level `ℓ`, and runs the spin as a call at the layer of its ticket. |
| `Lantana/Budget/HeapLang/Examples/Queue.lean` |  | new +898 | +14 −13 | The queue against `TicketLock.Budgeted`, with the lock at `lockLayer`. The invariant stores a paid cost of one step for each move of an element, and `dequeue` returns the new obligations with a seed and a cost that the caller chooses. |
| `Lantana/Budget/HeapLang/Examples/TicketLockMono.lean` |  | new +1238 | +2 −7 | The lock with a monotone `next`. The invariant holds the holder's part of `TicketLock.Budgeted`, so it and `isFairLock` are restated; `acquire` is that of `TicketLock.Budgeted` with the mono cell. Cleanup: the four depths that abbreviated those of `TicketLock.Budgeted` are deleted, and the port opens the originals. |
| `Lantana/Budget/HeapLang/Examples/Task.lean` |  |  |  | The stored task of `Lantana/HeapLang/Examples/Task.lean` for tasks of a depth `d`: `taskAt X Lt d f a K` asks a unit of the depth `d` for each obligation of the thread's bill, and `isTask r X ℓ d f a K` is its floor at the rank `r`. |
| `Lantana/Budget/HeapLang/Examples/TaskQueue.lean` |  | new +461 |  | The task queue against `Queue.Budgeted`, for tasks of a depth `d`, a parameter of the queue. It stores each task as the floor of its judgment in a family `X`, a unit of the depth `d` under the wand (`Task.Budgeted.taskAt`, in `Lantana/Budget/HeapLang/Examples/Task.lean`), and its tasks are client code against the interface of `putTask`. `worker_spec` renews the worker's inbox on each pass. |
| `Lantana/Budget/HeapLang/Examples/CertDischarge.lean` |  | new +269 | +0 −1 | The main thread with a unit. Its two obligations are created with their seeds, so `mainRes` and `main_pre` name no measure. |
| `Lantana/Budget/HeapLang/Examples/FlagClient.lean` |  | new +343 | +10 −11 | The writer has its funds at the layer `0` and the reader at `2`, and the flag's obligation is at `flagLayer`, which is `1`. The obligations are created with `Budget.seed`, so `clientRes` and `pre` name no measure. |
| `Lantana/Budget/HeapLang/Examples/FlagFork.lean` |  | new +306 | +1 −1 | The main thread's funds are at a layer above the flag's. While it carries the flag's obligation, that obligation has its own gas (`Budget.gas_part`), from which the fork takes the unit of the new thread (`Budget.unit_fork`). |
| `Lantana/Budget/HeapLang/Examples/HandoffClient.lean` |  | new +399 |  | The handoff at a layer `ℓh`, the flag at a layer above it, and the thread's funds above the flag. The inbox and the container have their own gas while the thread carries them. |
| `Lantana/Budget/HeapLang/Examples/TaskQueueClient.lean` |  | new +514 | +1 −1 | The reentrant task with funds at `taskLayer`, between the queue's lock and the queue, client code against the specification of its queue's `putTask` by coinduction (`decrReentrant_putSpec`). The flag's obligation holds one paid move into the queue for each re-enqueue. |
| `Lantana/Budget/HeapLang/Examples/TicketLock2Client.lean` |  | new +302 |  | The lock at the level `1`, and the main thread's funds at `1 + ω`. The unlock obligation has its own gas for the critical section. |
| `Lantana/Budget/HeapLang/Examples/TicketLock2Iface.lean` |  |  |  | The lock's call specification of `Lantana/HeapLang/Examples/TicketLock2Iface.lean` with units: the operations have the pre- and postconditions of `TicketLock2.Budgeted`, with a unit of the lock's depth in fuel of the caller's layer; the lock implements it (`lockSpec_implemented`). |
| `Lantana/Budget/HeapLang/Examples/TicketLock2IfaceClient.lean` |  |  |  | The client of `TicketLock2Client.Budgeted` against the lock's call specification, with the gas tactics, and closed; its five end-to-end statements are those of `TicketLock2Client.Budgeted`. |
| `Lantana/Budget/HeapLang/Examples/TicketLock2IfaceContended.lean` |  |  |  | The contended client of `Lantana/HeapLang/Examples/TicketLock2IfaceContended.lean` against the lock's call specification, with the gas tactics: the worker has no funds, and the fork is paid by the gas. |
| `Lantana/Budget/HeapLang/Examples/Coin.lean` |  | new +296 | +5 −5 | `waitZero` and the writer with units. The wait for the coin is `Budget.gas_fair_ind`: each pass has the gas of the body. The only port that waits on a fairness witness. |
| `Lantana/Budget/HeapLang/Examples/FlagStableClient.lean` |  | new +345 | +8 −8 | `FlagClient.Budgeted` over the stable flag, with the same depths and layers. |
| `Lantana/Budget/HeapLang/Examples/HandoffFlagStableClient.lean` |  | new +401 |  | `HandoffClient.Budgeted` over the stable flag; the proof of `main_spec` is its proof. |
| `Lantana/Budget/HeapLang/Examples/TaskQueueFlagStableClient.lean` |  | new +503 |  | `TaskQueueClient.Budgeted` over the stable flag. The flag's obligation pays its moves into the queue with a paid cost of `n` steps. |
| `Lantana/Budget/HeapLang/Examples.lean` |  | new +26 |  | Aggregator of the twenty ports, and of `Task.lean`. |

## 16. `Budget/ToyMach`

New on `agent/fuel-study`. Read `docs/budget.md`, §10; `docs/history/lantana/budget-machcsl.md` lists what each rule
would replace in MachCSL.

`Rules.lean` is stated over the interface, as the rules of ToyMach are: it restates the rules of
`RulesAt.lean` that ask raw fuel and `bill_obl_new` of `BaseLemmas.lean`. Each file under `Ranks/`
restates the file of the same name in `Lantana/ToyMach/Ranks/` (section 13), in the namespace
`Budgeted`, at one world as its original. A unit of a depth takes the place of the reserves, the
packages and the large units. `Lantana/Budget/ToyMach/Ranks/Liveness.lean` proves the theorem with
the statements of the original. `docs/budget.md`, §10 says which statements still name a
measure.

Judgment: read `Rules.lean` in full, then compare `Harts.lean` and `Device.lean` with their
originals side by side.

Test: `LantanaTest/ToyMach/Budget.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/Budget/ToyMach/Rules.lean` |  | new +189 | +2 −1 | `instr` is the cost of one instruction; a unit of any depth pays it (`instr_below`), and a paid instruction is a hart's large unit for each obligation (`paid_instr`). `rank` ranks a label by its place in its block. A boundary takes one instruction from the gas of the block (`wpHartAt_jump_gas`, by the tactic `gas_jump`) or one that is paid (`wpHartAt_jump_paid`). The device's rules take a paid `.large`, and `bill_obl_new_paid` makes an obligation with a cost. |
| `Lantana/Budget/ToyMach/Ranks/EraRegistry.lean` |  | new +136 |  | `3bb28fd:Lantana/Budget/ToyMach/EraRegistry.lean` in the ranges. `eraPromise γr g j k t d`: what a thread holds of its promise, with a unit of the depth `d` at the promise's layer in place of a reserve. `eraPromise_create`, `eraRegistry_start`, and the power-on `wpPower_on_era` with depths in place of measures. |
| `Lantana/Budget/ToyMach/Ranks/Wait.lean` |  | new +154 | +3 −5 | `3bb28fd:Lantana/Budget/ToyMach/Wait.lean` in the ranges. The secondary's waits with `Budget.unit` in place of packages and large units. A unit pays the boundary in front of the first load and a wait on a fairness witness of `visible i 1`. |
| `Lantana/Budget/ToyMach/Ranks/Device.lean` |  | new +234 | +5 −7 | `3bb28fd:Lantana/Budget/ToyMach/Device.lean` in the ranges. The device with a unit in place of the reserve and the package. `dev_top_wit` is the wait at the loop head, paid by `.wait .large`. `dev_loop` pays each round from the promise's unit of the depth `deviceDepth`, and makes the next promise with a unit of its own. Check: the proofs of `dev_loop` and `dev_spec_era` are the original's but for three lines (`docs/history/lantana/budget-questions.md`, question 27). |
| `Lantana/Budget/ToyMach/Ranks/Harts.lean` |  | new +275 | +10 −16 | `3bb28fd:Lantana/Budget/ToyMach/Harts.lean` in the ranges. The harts with a unit in each promise. The unit of the primary's promise is the gas of its three boundaries (`primary_spec`). The secondary waits on the primary's promise, then for the flag to become visible, and leaves its loop (`secondary_spec`). |
| `Lantana/Budget/ToyMach/Ranks/Programs.lean` |  | new +171 |  | `3bb28fd:Lantana/Budget/ToyMach/Programs.lean` in the ranges. `power_spec`: the power-on gives the harts and the device their promises with a unit of the depth of each (`primaryDepth`, `secondaryDepth`, `deviceDepth`). `toy_start` is the premise of `toy_adequacy`. |
| `Lantana/Budget/ToyMach/Ranks/Liveness.lean` |  | new +63 |  | `3bb28fd:Lantana/Budget/ToyMach/Liveness.lean` in the ranges. `toy_theorem`, `toy_theorem_of_strongFair` and `toy_corollary`, from `toy_start` with units, at the closed world `ToyGF`. Check: the three statements are those of `Lantana/ToyMach/Ranks/Liveness.lean`. |
| `Lantana/Budget/ToyMach/Ranks.lean` |  |  |  | Aggregator of the verified system with units at one world: the eras' promises, the waits, the harts, the device, the power thread with the start, and the theorem. |
| `Lantana/Budget/ToyMach.lean` |  | new +13 |  | Aggregator of the part over the interface, `Rules.lean`; `Lantana.lean` imports it and `Ranks.lean`. |

## 17. The root of the library

One file. It imports every layer above, so it closes the library part of the review.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana.lean` | +3 −2 | +4 −0 | +5 −5 | `agent/machine`: imports `Temporal`, `HeapLang.Examples` and `ToyMach`; `Examples` and `Std` are gone. `agent/fuel-study`: imports `Budget.Core`, `Budget.HeapLang`, `Budget.HeapLang.Examples` and `Budget.ToyMach`. The cleanup orders the imports by layer. In the development it also imports the claims, the records as knowledge, and the tower sides of the budget (`Lantana.ProgramLogic.Knowledge.Claims`, `Lantana.ProgramLogic.Combined.Claims`, `Lantana.ProgramLogic.Combined.WorldClaims`, `Lantana.Trace.Knowledge.Record`, `Lantana.Budget.Core.Ranks`, `Lantana.Budget.ToyMach.Ranks`), which the aggregators of the layers do not import. |

## 18. Tests

`lake test` builds `LantanaTest`. A test file holds `example`s and `#guard_msgs` checks; the axiom
checks print the axioms that the main theorems depend on. The groups below follow the sections
above, so that each group can be reviewed with its layer. About half of the test files import the
whole library; the others import the module they test, or the earlier files of their own test.

In the development the tests outside `LantanaTest/Foundations/` are written as a user writes, at
one world with the classes at a world and with no named type of propositions
(`docs/history/lantana/port-redesign.md`, §7; `scripts/check-surface.py`), and so are the three tests of the
foundations on the tower, `ClaimsTower`, `CallbackTower` and `FormulaCallback`.
The tests of `LantanaTest/Foundations/` are each of one foundation, which
`scripts/check-foundations.py` checks: a route by ranks alone, routes by knowledge alone over any
model and at the flat model, and their meeting on the tower.

`agent/machine` removes the tests of the `RocqLantana` aliases from the eight test files that had
them, and the Rocq file names from their headers.

The cleanup puts 101 axiom checks under `#guard_msgs`: they were bare `#print axioms`, which check
nothing. Seventeen are in `OwnedActions.lean` and 84 in seven files of `ToyMach/`.

Judgment: the tests worth reading as specifications are the end-to-end ones: `Events/`, `Crash/`,
`CrashGroup/`, `LantanaTest/ToyMach/Liveness.lean`, `LantanaTest/ToyMach/Budget.lean`, and the
closed theorems of `LantanaTest/Foundations/`.

### Base logic and the model

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest/Basic.lean` | +1 −10 |  |  | Smoke test. The test of the Rocq attribute is removed, with its declaration `testDecl`. |
| `LantanaTest/Cameras.lean` |  |  |  | The closed world of the tests: `modelG Idx Expr State Event` holds the cameras of the obligation model, the lock levels, the tokens of cancelable invariants and the registry and history of a language, and `modelSig` is its closed world (`WorldSig.closed`), with the ghost-state classes at it. |
| `LantanaTest/ClosedWorld.lean` |  |  |  | Closed worlds with no instance or rank written: numerals in binders, comparisons of ranks by `rank_decide`, invariants nested three deep, soundness; at a closed world with names (`NatGF`, `WorldSig.closedWith oneCamera Nat`), its ranks by `rank_decide`, a rank by instance and its names by coercion, read by an interpretation of the names (`WorldSig.closedWith.interp`); at a world of formulas, a native invariant at the label of the native code of its body, the handle of that code (`Encoded.native_handle`); and the interpretation at the closed world of `Cameras.lean`. |
| `LantanaTest/Ranks.lean` |  |  |  | The ranks of a world at a world that is a variable (`Lantana/BaseLogic/Ranks/OrdinalRank.lean`): the two spellings of a rank, `0`, `r + 1` and `max a b` or the operations of the rank order; ranks of propositions and comparisons found by instance search in either spelling; comparisons decided by `rank_decide`. |
| `LantanaTest/Algebra.lean` | +8 −8 |  |  | Follows the renames of the cameras' lemmas. |
| `LantanaTest/Measure.lean` |  |  |  | The measure notation and `Measure.rep`. |
| `3bb28fd:LantanaTest/Credits.lean` | +8 −8 |  |  | Not in the development, which has no later credits. |
| `LantanaTest/FUpd.lean` | +7 −7 |  |  | The closed world of the fancy update and the invariants. Follows renames. |
| `LantanaTest/IrisIdioms.lean` | new +233 |  | +3 −6 | Proofs written as for Iris-Lean, over Lantana's fancy update, with unqualified names: invariants whose body's rank is found by instance search or needs a hint, an invariant that stores an invariant, big operators, pure facts read under updates, and cancelable invariants. |
| `LantanaTest/Model.lean` | +28 −26 |  |  | The pure model. Follows the renames of its types and relations: `Obl` and `Obls` become `Obligation` and `Obligations`, `Oid` becomes `OblId`, `ndf` and `lef` become `NoDischarge` and `StayOrStep`, and `Par₀` becomes `par₀`. |
| `LantanaTest/OSat.lean` | +7 −6 |  |  | The ghost state of obligations. Follows renames. |
| `LantanaTest/OWit.lean` | +4 −4 |  |  | The ghost state of witnesses. Follows renames. |
| `LantanaTest/OForest.lean` | +51 −41 |  |  | The closed world gains the bill map (slot 6); the tests follow the forest invariant with bills and crashed threads. |
| `LantanaTest/OFair.lean` | new +245 |  | +2 −2 | A closed world with the records and the counts of fairness witnesses: the allocation of `ofair` with the initial counts, a round that adds a witness, a count out of the initial counts and back, a drop, a reset and a stay, one round of the induction package, and axiom checks. |
| `LantanaTest/OPreds.lean` | +107 −51 |  | +3 −3 | A closed world with all the ghost state of the model, with the bill (slot 13) and the records and counts of fairness witnesses (slots 14 and 15) added. The tests follow the bill, and a new one steps a crashed thread through `mprog_step_crashed`. |

### The temporal layer

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest/Temporal.lean` | new +97 |  | +3 −2 | The connectives and their notations at any type of configurations, the thread systems and their behaviors, and Lantana's language as an instance. |
| `LantanaTest/LeadsTo.lean` | new +149 |  |  | The rules of leads-to on small properties, a run on which the form with an exception holds and the plain form fails, and axiom checks. |
| `LantanaTest/Fairness.lean` | new +123 |  | +33 −27 | Axiom checks of the fairness theory: the main theorems depend on the standard axioms only, and the convex case on `propext` alone. The recipes and fair scheduling as assumptions, and, on Lantana's runs, fair scheduling of a thread as weak fairness while crashed threads stay crashed, as in HeapLang. |

### The program logic

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest/Notation.lean` | +2 −1 |  |  | The `lWP` notations with a dummy instance. One example is wrapped. |
| `LantanaTest/OblForestRules.lean` | +91 −16 |  |  | The proof-mode instances of the model update and derived rules in use. The allocation of an obligation now enters the thread's bill, and new tests discharge a whole forest below a thread by `Obl.discharge_forest_threads` and read `Th.nodes`. |
| `LantanaTest/FairRules.lean` | new +285 |  | +3 −3 | The interface `Fair.*`: a count out of the initial counts and back, the allocation of a witness, the package of a witness, and steps run against the model. |
| `LantanaTest/WeakestPre.lean` | +28 −21 |  |  | The proof-mode instances and the structural rules of `lWP` over an arbitrary language. Follows the new definition. |
| `LantanaTest/Registry.lean` | +23 −19 |  |  | The temporal registry. Follows the event type of the traces (`Empty` here) and the rename of `regRegister` to `reg_register`. |
| `LantanaTest/OwnedActions.lean` | new +548 | +82 −2 | +102 −13 | A language of its own with a picker and a tosser that own fairness assumptions. `agent/fuel-study` adds `lwp_skip_wit`: a skip by `lwp_lift_step_or_crashed_fupd_owned_mupd` that allocates a fairness witness and hands it on. |
| `LantanaTest/LiftingShapes.lean` | new +553 | +14 −0 | +10 −8 | The lifting lemmas with the bill after the step and in the shape of Iris's `wp_lift_step`. `agent/fuel-study` adds the axiom checks of two `_mupd` forms. |
| `LantanaTest/Custody.lean` | new +562 |  | +9 −19 | The custody of the state interpretation: a ledger that holds the bill of every thread, with `lwp_stateInterp_mupd`, `lwp_stateInterp_mupd_gen` and `mupd_of_stateInterp`. A child gets a `finallyI` while an invariant is open, and `lwp_adequacy_safety_si_late` gives safety from the ledger. Axiom checks cover the `_si_late` adequacy theorems and the `_mupdBase` base forms. |
| `LantanaTest/Coind.lean` |  |  |  | `lWP` with coinduction hypotheses over an arbitrary language: a plain goal stays plain through the rules and the lifting lemmas (`guard_lwp`, `guard_lwp_plain`), loops by `lwp_coind`, `lwp_step_intro` and `lwp_base`, and loops against a call specification. |
| `LantanaTest/Interface.lean` |  |  |  | `lWP` against a call specification over an arbitrary language: `lwp.CallSpec.Sub` in a tree of unions, a higher-order operation by triples, the call of a part of a union (`lwp_call_of_sub`), the closings (`lwp_close_triples`, `lwp_close_triples_frame`, `lwp_close_union`, `lwp_close_guarded`, `lwp_close_frame`), implemented specifications (`Implemented`, `ImplementedBy`), a loop by `lwp_coind` at `lWP[J]` then closed, and the axioms of the closing, call and coinduction lemmas. |

### Trace, adequacy and the crash registry

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `effc218:LantanaTest/Trace.lean` | deleted −66 |  |  | Renamed `TrSpec.lean`, now `TrProp.lean`: the same examples at the new parameters of `TrSpec`, with `TrSpec.ex` renamed `TrSpec.exists`, so that only 41% of the lines are the same. |
| `LantanaTest/TrProp.lean` | new +71 |  |  | `3bb28fd:LantanaTest/TrSpec.lean` in the ranges. Trace properties: existentials elaborate over small types and over larger universes. |
| `LantanaTest/ModelAlloc.lean` | +80 −56 |  | +1 −1 | `3bb28fd:LantanaTest/TrSpecModel.lean` in the ranges. The model at the closed world of `LantanaTest/Cameras.lean` over HeapLang: its allocation at ghost names, over the interpretation of the world. |
| `LantanaTest/Adequacy.lean` |  |  |  | The two adequacy theorems and the single-step simulation depend only on the standard axioms; the two theorems at the closed world of `LantanaTest/Cameras.lean` for an abstract language, and a closed use whose resource is an invariant at the rank `1`. |
| `LantanaTest/Guarantee.lean` | +11 −9 |  |  | Temporal guarantees: small uses of the rules and of the canonical trace property. |
| `LantanaTest/GuaranteeInfer.lean` | +7 −5 |  |  | Guarantee inference at a rank. In the ranges: follows the event, crash and fairness parameters of `TrSpec` and the rename of `TrSpec.ex` to `TrSpec.exists`. |
| `LantanaTest/TemporalFormula.lean` | +59 −8 |  |  | The temporal formulas: `iinv` on an `alwaysI`, fractions of an until, inferred guarantees, and axiom checks. `agent/machine` adds the opening of a set of untils and of a set of finallys at the namespaces `N₀.@k`, by `untilI_acc_assigned_set_ndot` and `finallyI_acc_assigned_set_ndot`. |
| `LantanaTest/TraceCore.lean` |  |  |  | The core of the trace layer over any world with its instances: the invariant terms of the formulas with the guarantees of their contents make the interpretations of their registry entries, a record entry reads the record at its position, and inference at the rank found. |
| `LantanaTest/TraceRules.lean` |  |  |  | The rules of the temporal formulas over any world with two propositions of rank zero: the life of a flag, and an always holding half of an until or its discharge. |
| `LantanaTest/TraceRun.lean` |  |  |  | The run of the trace layer: the guarantee of the flag's shape, an always of an until or a discharge, with the ranks found by instance search, by the guarantee rules and by inference (`GuarOfAt`). |
| `LantanaTest/GuaranteeSaved.lean` |  |  |  | Saved guarantees (`Lantana/Trace/Ranks/GuaranteeSaved.lean`): the axioms of `guar_requestMap` and `savedGuar_agree`, and a world whose ghost state at the ranks holds saved propositions beside the registry of invariants, at which a saved guarantee and a ghost map of requests are allocated. |
| `LantanaTest/Events/Lang.lean` | new +203 |  | +1 −0 | A language whose steps emit events: one thread, the counter, over a state `n`. A step emits the event `n`, except every third step. No value, no crash, no declared assumption. |
| `LantanaTest/Events/Run.lean` | new +103 |  | +1 −0 | Runs of the counter in the thread system of runs: `run es₀` is a behavior and is fairly scheduled, and a run that records a wrong event is not a behavior. |
| `LantanaTest/Events/Step.lean` | new +119 |  | +3 −6 | `lwp_step`, the library's `lwp_lift_step_si` for this language, and `counter_spec`: the counter runs for ever, by coinduction (`lwp_coind`). |
| `LantanaTest/Events/Adequacy.lean` | new +127 |  | +1 −0 | `gEvents`: always, the events so far are those that the state determines. `adequacy` gives it on every fairly scheduled behavior of the counter. |
| `LantanaTest/Events.lean` | new +14 |  |  | Aggregator of the test of events. |
| `LantanaTest/StatementForms.lean` | new +334 |  | +1 −8 | Three statement forms: an implication whose antecedent is a state atom, state facts under `◇`, and the temporal property with safety from one premise, on `FlagFork` and on the counter of `Events`. Cleanup: `main_liveness_safety`, which had the name of the theorem of `FlagFork`, is an `example`. |
| `LantanaTest/Crash/Lang.lean` | new +258 |  |  | A worker with `n` steps of work left, a killer and a reviver, over a boolean state that says the worker is alive. The worker is crashed while the state is `false`. Also the closed world `CrashGF`, the state interpretation `crashInterp`, and the state fact `doneOrCrashed`, the goal of the worker's promises. |
| `LantanaTest/Crash/Step.lean` | new +201 |  | +6 −18 | `lwp_step`, the library's `lwp_lift_step_gen_si` for this language, and which threads a step crashes or recovers. |
| `LantanaTest/Crash/Kill.lean` | new +403 |  | +7 −16 | The shared invariant `crashInv` and `killer_spec`: the step that crashes the worker discharges its whole forest inside the physical round and hands the worker's node in. |
| `LantanaTest/Crash/Reviver.lean` | new +117 |  | +4 −7 | `reviver_spec`: reviving a crashed worker receives its node from the physical round and puts it back in the shared invariant. |
| `LantanaTest/Crash/Worker.lean` | new +261 |  | +7 −14 | `worker_spec`: the worker pays its bill while alive, discharges its obligations when it finishes, and steps for free while crashed. |
| `LantanaTest/Crash/Adequacy.lean` | new +355 |  | +2 −5 | `adequacy` and `revive_adequacy`: on every fairly scheduled behavior of the two closed systems, eventually the worker has finished or is crashed. Cleanup: its `insert_empty` gives way to the library's `OblIds.insert_empty`. |
| `LantanaTest/Crash.lean` | new +16 |  |  | Aggregator of the crash test; see `docs/adequacy.md`, §6. |
| `LantanaTest/CrashRegistry/Basic.lean` | new +206 |  |  | The registry's foundation: a small group allocated, registered, opened and closed; its guarantee; the layer lookup; lent children; an until taken apart into its share and its persistent part. |
| `LantanaTest/CrashRegistry/Operations.lean` | new +315 |  | +1 −1 | The members' operations: a promise made below a member thread with `Obl.new` between the two halves of its creation, a nested one, a promise whose left side is `True`, the discharges, the read, a move, a member added and a member that ends (`member_add`, `member_end`), and a promise made in a registered registry. |
| `LantanaTest/CrashRegistry/Crash.lean` | new +221 |  | +3 −3 | A group crashed by `crash_acc`, `crash` and `crash_nodes` in order; `crash_open` composed with `crash_close` and with `crash_close_si`; and the response property of a group, by `eventually_of_spec` in each group and `leadsTo_of_groups` across the groups. |
| `LantanaTest/CrashRegistry.lean` | new +16 |  |  | Aggregator of the tests of the crash registry. |
| `LantanaTest/CrashGroup/Lang.lean` | new +349 |  | +4 −3 | Workers and a killer over a boolean state that says the workers are alive. The tags of the group's promises, the closed world `GroupGF`, and the state interpretation. |
| `LantanaTest/CrashGroup/Step.lean` | new +259 |  | +8 −18 | `lwp_step`, the library's `lwp_lift_step_gen_si_late` for this language; which threads a step crashes; how the steps keep the state interpretation. |
| `LantanaTest/CrashGroup/Group.lean` | new +275 |  | +6 −5 | The group of the two workers as a crash registry `groupS`, on its readings, and the membership invariant `memInv`. |
| `LantanaTest/CrashGroup/Killer.lean` | new +194 |  | +8 −14 | `killer_spec`: the step that sets the state to `false` crashes the group, by `crash_open` before the step and `crash_close` in the step's update. |
| `LantanaTest/CrashGroup/Worker.lean` | new +396 |  | +15 −22 | `worker_spec`: worker `i` holds the promise `done i`, which pays its steps, and makes a nested promise `mid i` whose left side is a resource of its own. Cleanup: its `insert_empty` and `erase_singleton` give way to the library's `OblIds.insert_empty` and `OblIds.erase_singleton`. |
| `LantanaTest/CrashGroup/Adequacy.lean` | new +212 |  | +6 −11 | `init`, the start of the group inside the premise of the adequacy theorem, and `adequacy`, the liveness of the closed system on every fair run. |
| `LantanaTest/CrashGroup.lean` | new +17 |  |  | Aggregator of the end-to-end test of the crash registry. |

### HeapLang and its examples

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `effc218:LantanaTest/ExamplesAdequacy.lean` | deleted −86 |  |  | Deleted here; it continues as `LantanaTest/HeapLang/ExamplesAdequacy.lean` (45% of the lines are the same). |
| `LantanaTest/HeapLang/Language.lean` | new +77 |  |  | The smoke tests that were in `LantanaTest/HeapLang.lean`: programs written with the notation elaborate, the language instance is found, and redexes are atomic. |
| `LantanaTest/HeapLang/Laws.lean` | moved +54 −45 |  | +1 −1 | Moved from `effc218:LantanaTest/HeapLangLaws.lean`. The step laws with the bookkeeping of the bill, laws in an evaluation context, and the step tactics. |
| `LantanaTest/HeapLang/FairnessDecl.lean` | new +242 |  | +3 −18 | A declaration with one fair choice: the steps that are never granted, the moves of a `chooseNat` step, the counters along a run, the rules for `chooseNat`, and axiom checks. |
| `LantanaTest/HeapLang/Examples.lean` | moved +23 −47 |  | +8 −6 | Moved from `effc218:LantanaTest/Examples.lean`. The trace-level facts of the flags, the programs of `nondet`, of `FlagFork` and of the handoff, the closed world, the end-to-end statements of `FlagFork` and of the flag clients, `ExtendedInt`, and axiom checks. |
| `LantanaTest/HeapLang/ExamplesAdequacy.lean` | new +83 |  |  | `CertDischarge`, `NonstrictMove` and `Paradox`: the programs, the runs, the end-to-end corollaries of `CertDischarge`, the refutation of the non-strict move, and their axioms. |
| `LantanaTest/HeapLang/ExamplesCoin.lean` | new +53 |  | +2 −1 | The end-to-end statement of the coin, the world at the index type `Unit`, and axiom checks. |
| `LantanaTest/HeapLang/ExamplesQueue.lean` | moved +27 −35 |  | +4 −4 | Moved from `effc218:LantanaTest/ExamplesQueue.lean`. The lists of sets (`DisjointList`, `unionList`), then the queue, the task queue and its two clients: the programs, the trace-level corollaries, the end-to-end statements and axiom checks. |
| `LantanaTest/HeapLang/ExamplesTicketLock.lean` | moved +19 −20 |  | +8 −4 | Moved from `effc218:LantanaTest/ExamplesTicketLock.lean`. A world with the lock's cameras, the trace-level corollaries, and axiom checks. |
| `LantanaTest/HeapLang/ExamplesTicketLock2.lean` | moved +13 −18 |  | +2 −2 | Moved from `effc218:LantanaTest/ExamplesTicketLock2.lean`. The starvation-free lock and its client: the end-to-end corollaries and their axioms. |
| `LantanaTest/HeapLang/ExamplesTicketLockMono.lean` | moved +21 −26 |  |  | Moved from `effc218:LantanaTest/ExamplesTicketLockMono.lean`. Starvation freedom with no hypothesis about `next`, and axiom checks. |
| `LantanaTest/HeapLang/Loops.lean` |  |  |  | HeapLang's laws and step tactics at coinduction hypotheses: on a plain goal every law leaves plain judgments (`guard_lwp_plain`), at `lWP⟨r, g⟩` a step leaves `lWP⟨g, g⟩` (`guard_lwp_hyps`), and loops by the tactic `lwp_coind` and by the lemma as their specification. |
| `LantanaTest/HeapLang/FlagInterface.lean` |  |  |  | A client against the call specification of `Flag.set` (`setSpec μ`, `client_iface`, at every `J` that contains it), closed by `Flag.set_spec` (`lwp.CallSpec.Implemented`, `client_spec`). |
| `LantanaTest/HeapLang/SpecRules.lean` |  |  |  | HeapLang's laws and step tactics at an arbitrary call specification `J`, each step keeping `J` (`guard_lwp`); a client of an operation given by triples (`readSpec f`), which calls it in a context (`lwp_call_triples`) and in a loop by `lwp_coind`, both closed against the implementation of the operation (`get_implemented`). |
| `LantanaTest/HeapLang/TaskQueueUse.lean` |  |  |  | A use of the task queue by a client that is not reentrant: the task `set x` (`taskAt_set`) is put by `putTask_spec` into any queue whose family contains the plain judgment. |
| `LantanaTest/HeapLang/QueueEnvelope.lean` |  |  |  | The tasks of a queue keyed by `QueueKey` (the task, the run of the worker, the result): the family of a queue is the plain judgment or the envelope of the claims held at a predicate `G` of keys (`taskFamily`, `envelope`), and `isClaimQueue` is the handle at that family. The family runs when the claims of `G` run as plain `lWP`s (`runs_of_lwp`; the sum of two providers, `runs_or`); a capture that fits and entails the claim of a task for every run is a task (`isTask_envelope`, `isTask_taskFamily`), and so is a floored task (`isTask_lwpFamily`). A test of the ranks: nothing here is on the side of knowledge. |
| `LantanaTest/HeapLang/QueueClient.lean` |  |  |  | The reentrant client of `TaskQueueClient` over `taskFamily K`, proved once for every `K` that holds the capture `decrClaim` and whose claims run: the body is a plain `lWP` at every such predicate (`decrReentrant_lwp`, `decrClaim_lwp`), the successor is submitted (`isTask_decrReentrant`), and `decrReentrant_spec`, `main_spec`, `init` and the end-to-end theorems follow. A test of the ranks. |
| `LantanaTest/HeapLang/QueueProviders.lean` |  |  |  | The client at `K := decrClaim`: the family runs from the body proof (`runs_decrClaim`), with no coinduction, no knowledge and no call specification, up to `liveness_safety`, whose statement is that of `TaskQueueClient.liveness_safety` (checked by `rfl`). Then two providers on one queue: `submitDecr` puts a task of the first knowing only that its capture is held (`submitClaim_lwp`), and the family of the sum runs (`runs_linkedClaim`, by `runs_or`). A test of the ranks. |
| `LantanaTest/HeapLang/QueueClaims.lean` |  |  |  | The tasks of a queue as claims (`queueClaims`, keyed by `QueueKey`): the precondition of a claim holds the queue's handle at the family of the knowledge; what is known at a rank runs (`known_lwp`), so its family runs with the handle (`runs_known`). |
| `LantanaTest/HeapLang/QueueClaimsClient.lean` |  |  |  | The client at `K := known`: the claim of the task is valid from the plain body (`decrClaim_valid`, by `lwp.Claims.valid_of_lwp`) and known by one coinduction (`decrClaim_known`); the end-to-end theorems are the instances of `QueueClient.lean`, and `liveness_safety` has the statement of `TaskQueueClient.liveness_safety` (checked by `rfl`). |
| `LantanaTest/HeapLang.lean` | +15 −74 |  |  | Now the aggregator of `LantanaTest/HeapLang/`; its own tests moved to `LantanaTest/HeapLang/Language.lean`. |

### The budget core and the ports of HeapLang

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest/Budget.lean` |  | new +340 | +12 −11 | What the gas tactics refuse, with the messages; the size of code with a function that is a variable; the comparisons of layers; the axioms of the core and of the ported end-to-end corollaries. |

### ToyMach

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest/ToyMach/Runs.lean` | new +197 |  | +3 −3 | The facts of the runs and item 5 on traces, along an assumed behavior. |
| `LantanaTest/ToyMach/World.lean` | new +134 |  |  | Concrete events parsed into eras, the instances of the world, `toy_adequacy` at the trivial specification, and axiom checks. |
| `LantanaTest/ToyMach/Out.lean` | new +162 |  | +0 −9 | The bytes an era has emitted as a monotone list: halves and quarters that agree, join and take an append together, and snapshots across pops. Cleanup: `outVar_quarters`, a copy of the library's lemma, is deleted. |
| `LantanaTest/ToyMach/Bill.lean` | new +319 | +126 −62 | +85 −5 | The bill and its fuel: instructions paid by the ledger, the secondary's laps, the primary's store, the device's loop head, and the ledger's operations as model updates. `agent/fuel-study` fills the laps' package with `lapPackage_fair_fill`, has the ledger pay the primary's blocked store with no witness and the device's step to its pop arm, and adds the fuel of a lap (`lapFuels`, `lapPackage_refill`). |
| `LantanaTest/ToyMach/Era.lean` | new +274 |  | +2 −2 | The crash registry of an era: the guarantees of the era's group, of its link and of its dead state, a secondary at `halt`, and the primary's half of the stores after its store. Then the power-on on the registry, a hart reading its promise's layer, and the power thread's loop of power-on and cut on the eras' registries. |
| `LantanaTest/ToyMach/Fair.lean` | new +191 | +30 −36 | +60 −0 | The rules at exact counts and the wait on a fairness witness. `agent/fuel-study`: the primary's store takes no witness (`wpHartAt_store_acc`). |
| `LantanaTest/ToyMach/Halted.lean` | new +111 |  | +26 −0 | The mirror of a halted hart: a hart that halts records it, and the power thread reads the record back against the state interpretation. |
| `LantanaTest/ToyMach/Device.lean` | new +171 |  | +28 −3 | The device's standing promise: the reading of the device's part of the link, snapshots after a pop, and the power-on on the registry. |
| `LantanaTest/ToyMach/Harts.lean` | new +125 | +7 −0 | +39 −2 | The two harts with their promises from the power-on. `agent/fuel-study` adds the axiom check of `wpHartAt_discharge`. |
| `LantanaTest/ToyMach/Liveness.lean` | new +160 |  | +0 −6 | Items 4 and 5 and the theorem, read item by item at positions; item 4 in the plain form where the power stays on; the corollary; axiom checks. |
| `LantanaTest/ToyMach/Safety.lean` | new +61 |  | +1 −1 | The safety items of the theorem read at a position, and the axioms of the power thread's program and of the start. |
| `LantanaTest/ToyMach/Lang.lean` | new +254 | +41 −25 | +99 −1 | Concrete steps of each kind of thread, the harts' code, the shape of the pool, the crashed threads around a cut, and the moves of the declared assumptions at a load, a store and the device's loop head. `agent/fuel-study`: the code with one instruction at each label, and `DevProg.Below` with the axiom check of `DevProg.below_or_of_devStep`. |
| `LantanaTest/ToyMach/Rules.lean` | new +289 | +38 −3 | +120 −9 | Each rule on a small program, the secondary's loop and the device's loop by coinduction, the same loops and the primary's store with the fragments in invariants through the `_acc` forms, and axiom checks. `agent/fuel-study` adds a jump after each instruction of the secondary's loop, in both forms. |
| `LantanaTest/ToyMach/Budget.lean` |  | new +567 | +13 −14 | ToyMach with units: a block of boundaries paid from the gas of a unit, the boundary that the gas refuses, an obligation made with a unit, the device and the harts from the power-on, the power thread's loop, and the axioms of the port's theorems except three small lemmas. |
| `LantanaTest/ToyMach.lean` | new +35 | +1 −0 | +4 −15 | Aggregator of the ToyMach tests; `agent/fuel-study` adds `Budget`. |

### The two foundations

The foundation of each test is the one that `scripts/check-foundations.py --list` prints for it.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest/Foundations/Claims.lean` |  |  |  | Knowledge. Claims over any model of the common interface and any language: one claim, the loop `loop`, stored in an invariant under the label `code`, which the decoder at a knowledge reads as a content that holds the claim of that knowledge. The knowledge that holds the handle is consistent (`loop_consistent`), the claim is known from the handle (`loop_known`), and a thread runs the loop by the plain judgment (`loop_lwp_of`, `loop_lwp`). No rank is mentioned. |
| `LantanaTest/Foundations/ClaimsFlat.lean` |  |  |  | Knowledge. The claims of `Claims.lean` at the flat model, which has no rank: the decoder reads the one label as `□ G ()` by definition (`flatDec`), the knowledge that holds the handle is consistent (`flat_consistent`), and a thread runs the loop at the decoder at what is known (`flat_loop_lwp`). |
| `LantanaTest/Foundations/ClaimsTower.lean` |  |  |  | Combined. The claims of `Claims.lean` as the claims of a world at the rank `Rank.succ r` of any closed world with names (`loopWorld`, whose body of every name at a knowledge is the claim of the knowledge): the claim is stored under a name of rank `r`, whose content at a knowledge is its body under a floor (`lwp.WorldClaims.dec_label`); the claim is known at the rank from the handle (`tower_knownAt`), and a thread runs the loop at the invariant state at what is known (`tower_loop_lwp`). On the user's side of `scripts/check-surface.py`. |
| `LantanaTest/Foundations/Storage.lean` |  |  |  | Ranks. Higher-order storage by stratification alone: a handle stored in an invariant (`inv_inv_alloc`, `inv_inv_acc`) and as a saved proposition (`saved_inv_alloc`, `saved_inv_acc`), every rank found by instance search; and a closed theorem about a program, the liveness and safety of the client of the task queue (`queue_liveness_safety`), which stores its tasks as floors at a rank. |
| `LantanaTest/Foundations/Callback.lean` |  |  |  | Knowledge. A reentrant callback over any model of the interface: the task of a cell exchanges itself for what the cell holds and runs it; the calls of tasks are claims (`tasks`), known from the handle of the cell by coinduction (`task_known`), and the program runs at the decoder at a consistent knowledge, with a bill paid with its fuel (`main_lwp_bill_of`, `main_lwp_of`, `main_lwp`). The program terminates: the main thread commits to return `()` on an obligation of its bill, an until whose content is stored under a label (`returnRes`), which guarantees that the thread returns `()` (`returnsUnit`, `guarAt_returnRes`), and discharges it at its return (`main_live_of`, `main_live`). No rank is mentioned. |
| `LantanaTest/Foundations/CallbackFlat.lean` |  |  |  | Knowledge. The callback at the flat model over the cameras `exG Empty` of the examples: the labels are the cells and the obligations, which the decoder at a knowledge reads as the cell and as the content of the main thread's commitment to return (`flatDec`). The closed theorems allocate the state's ghost names, then choose the decoder at what is known. On every fair behavior from the program: the main thread returns `()` (`liveness`, by `lwp_adequacy_temporal_at_dec_late`); no thread is ever stuck, and the program, once returned, has returned `()` (`safety`, by `lwp_adequacy_safety_dec_late_gen`); both at once (`liveness_safety`). |
| `LantanaTest/Foundations/CallbackTower.lean` |  |  |  | Combined. The callback at the closed world whose names are the cells, `cbW := WorldSig.closedWith (exG Empty) Loc`: a cell is stored under the least rank (`lab`), the calls of tasks are the claims of the world at its successor (`cbClaims`), and the invariant state of the world is one instance, the decoder at what is known (`invGS`). The calls are known from the handle of a cell (`task_knownAt`), the program runs there (`main_lwp`), a cell is stored under its name (`cell_inv_alloc`), and the same world stores invariants natively (`handle_inv_alloc`), the main thread's commitment to return among them (`main_live`). The closed theorems: the main thread returns `()` (`liveness`, by the form with a resource of a rank `lwp_adequacy_temporal_dec_late (GF := cbW)`), the program is safe (`safety`, by the form at a world `lwp_adequacy_safety_dec_late (GF := cbW)`), and both at once (`liveness_safety`). On the user's side of `scripts/check-surface.py`. |
| `LantanaTest/Foundations/FormulaCallback.lean` |  |  |  | Combined. The callback at a world whose labels are the formulas of the connectives (`fW`, `WorldSig.formulas`), read by the level of the least rank (`Formula.logicLevel`): a call is a live claim whose pre- and postcondition are native codes, the cell is a code stored under its formula (`lab`), the calls are known from the handle of a cell by coinduction along the keys (`task_knownAt`), and the program runs at the invariant state of the world (`main_lwp`, `main_live`), with the closed theorems of `CallbackTower.lean` (`safety`, `liveness`, `liveness_safety`). |
| `LantanaTest/Foundations.lean` |  |  |  | Aggregator of the tests of the foundations. |

### The root of the tests

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest.lean` | +16 −8 | +1 −0 |  | `agent/machine` adds the new test modules and follows the moves; `agent/fuel-study` adds `Budget`. In the development it also imports `Foundations`. |

## 19. Scripts

`scripts/naming/` is the naming lint and the rename tools of `docs/naming.md`. `docs/history/lantana/fuel-study/`
holds the experiments and the prototypes behind the two study notes. It is not part of the build,
and `Lantana/Budget` supersedes its prototypes. The checks also cover the library `NoStepIndex`,
which the ranges did not change: `check-imports.sh` makes it the first layer and `audit.sh` scans
`no-step-index/`. `scripts/no-step-index/` puts that library in module form inside the root
package, and `scripts/separate/` holds the mechanical steps of the separation of the two
foundations (`docs/history/lantana/port-redesign.md`); neither is part of the gate.

Judgment: review `check-imports.sh`, `check-foundations.py`, `check-surface.py` and
`scripts/naming/lint.py`, which are checks of every change. The prototypes need no review beyond
their `README.md`.

### The checks and the tools

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `scripts/audit.sh` |  |  |  | Scans `Lantana/`, `Lantana.lean` and `no-step-index/` for `sorry`, the tactic `admit`, `axiom`, `native_decide`, and the options that disable checks (`debug.skipKernelTC`, `maxHeartbeats 0`). |
| `scripts/check-imports.sh` | +33 −12 | +15 −8 |  | `agent/machine`: the layer `Temporal`, and the two languages above the layers, neither importing the other. `agent/fuel-study`: the layer `Budget.Core`, which no language may enter; `Budget.HeapLang` and `Budget.ToyMach` belong to their language. |
| `scripts/profile.py` | +6 −6 |  |  | The layers of the profile follow the tree: `Temporal` and `ToyMach` added, `Std` and `Examples` removed. |
| `effc218:scripts/RocqTable.lean` | deleted −622 |  |  | It generated the table of `effc218:docs/rocq-correspondence.md` from the Rocq annotations. |
| `effc218:scripts/rocq-table.sh` | deleted −48 |  |  | The driver of `RocqTable.lean`. |
| `scripts/naming/Dump.lean` | new +99 |  |  | Prints one row for each declaration of the given modules: name, kind, module and flags. It is the input of the lint. |
| `scripts/naming/lint.py` | new +253 | +8 −3 |  | The lint of `docs/naming.md` over a dump. A name `X_gen`, the general form of a declaration `X` at a world, is checked as `X`, in every component (`docs/naming.md`, §2). `agent/fuel-study`: a name in a namespace `Budgeted` is compared without that component, so that a port may restate the theorem of its original. |
| `scripts/naming/lint.sh` | new +19 |  |  | Dumps the declarations of `Lantana` and of every test module, then runs `lint.py`. It takes more than three minutes. |
| `scripts/naming/captures.py` | new +143 |  |  | Finds the usages that a rename would capture, from the `.ilean` data of the tree before the rename. |
| `scripts/naming/rename.py` | new +518 |  |  | Renames declarations across the library from a table of old and new names, driven by the `.ilean` reference data of the build. |
| `scripts/check-foundations.py` |  |  |  | Checks that the two foundations are separate, with the markers of `no-step-index/`: a module uses stratification if its imports reach `NoStepIndex.Model.Tower.Rank`, knowledge if they reach `NoStepIndex.Model.Knowledge.Knowledge`. The foundation of a module of `Lantana/` is read off its path (`Ranks/`, `Knowledge/`, `Combined/`, otherwise common); the tests of `LantanaTest/Foundations/` are checked against the foundation listed for each (`FOUNDATIONS`). `--list` prints the foundation of every module, and `--strict` makes a module of a part listed in `PENDING`, which is empty, a violation. |
| `scripts/check-surface.py` |  |  |  | Checks that the user's side (the examples of HeapLang and of the budget, ToyMach's verified system under `Lantana/ToyMach/Ranks/` and `Lantana/Budget/ToyMach/Ranks/` but its forms at a world, the tests outside `LantanaTest/Foundations/`, and the tests of `LantanaTest/Foundations/` in its list `FOUNDATIONS_USER`, the two tower tests) states and proves at one world: it reports a projection of a world, a named index of the interface (`PROP`, a ghost signature, the names, the labels, the levels) in a statement or in a proof, and a name of the interface, among them a general form `X_gen` of a declaration at a world (outside `#print`). The files that define a world or cameras are listed in it (`WORLDS`) and not read. It prints `check-surface: ok (156 files, 6 world files not read)`. |
| `scripts/check-doc-paths.py` |  |  |  | Lists the cited paths of the given documents that do not exist: a backquoted span ending in `.lean`, `.md`, `.py` or `.sh` with a `/`, resolved from the root, from `no-step-index/` and from `no-step-index/NoStepIndex/`, or in the tree of a commit (`REV:path`). |
| `scripts/no-step-index/{modulize,fix-style}.py` |  |  |  | `modulize.py` makes the files of `no-step-index/` Lean modules in place, and `fix-style.py` makes them pass the root package's linters, after a merge of the branch on which that library is developed (`docs/history/lantana/port-redesign.md`, §8). |
| `scripts/separate/*.py` |  |  |  | The mechanical parts of the separation of the two foundations, each run on the files it is given: restating a module over the common interface (`to_common.py`, `trace_common.py`, `lang_common.py`, `toy_common.py`), splitting the declarations about ranks into a companion under `Ranks/` (`split_ranks.py`, `to_ranks.py`, `companion_imports.py`), adapting the modules above (`to_downstream.py`, `pl_downstream.py`, `pl_reindex.py`, `lang_downstream.py`), restating the user's files at one world (`at_world.py`, `ascribe.py`, `fix_named.py`), and tidying and wrapping (`tidy.py`, `wrap_*.py`). |

### The fuel study

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `docs/history/lantana/fuel-study/README.md` |  | new +37 |  | What the files are and how to run them. Read this one. |
| `docs/history/lantana/fuel-study/.gitignore` |  | new +1 |  | Ignores the directory's build output. |
| `docs/history/lantana/fuel-study/env.sh` |  | new +10 |  | Points `lean` at the built library and at the two helper modules. |
| `docs/history/lantana/fuel-study/Seal.lean` |  | new +41 |  | The command `seal_spec T as N`, which turns a spec `∃ μ, B μ` into an irreducible constant with its two lemmas. |
| `docs/history/lantana/fuel-study/Sealed.lean` |  | new +53 |  | The sealed forms of the specs of the flag, the handoff and the stable flag, for the measurements. |
| `docs/history/lantana/fuel-study/run.py` |  | new +27 |  | The least CPU time of `lean --profile` on a file over several runs. |
| `docs/history/lantana/fuel-study/gen_client.py` |  | new +129 |  | Writes `HandoffClient.main_spec` with K more callee specs in its context, in a chosen form. |
| `docs/history/lantana/fuel-study/gen_tactic.py` |  | new +83 |  | Writes N calls of one closing tactic under K callee specs in the context. |
| `docs/history/lantana/fuel-study/all.sh` |  | new +41 |  | Runs every measurement and checks the first three prototypes; about ten minutes. |
| `docs/history/lantana/fuel-study/summarize.py` |  | new +29 |  | Turns the output of `all.sh` into the two tables of `docs/history/lantana/fuel-modularity.md`. |
| `docs/history/lantana/fuel-study/results-2026-12-03.txt` |  | new +114 |  | The recorded output of `all.sh`. |
| `docs/history/lantana/fuel-study/proto.sh` |  | new +10 |  | Compiles the named prototypes in order. |
| `docs/history/lantana/fuel-study/budget.sh` |  | new +12 |  | Compiles the `Budget` prototypes and prints the axioms they depend on. |
| `docs/history/lantana/fuel-study/proto/Classes.lean` |  | new +126 |  | Scheme: a spec asks for a unit of a class, and the body's count stays inside the proof. |
| `docs/history/lantana/fuel-study/proto/ClassClient.lean` |  | new +94 | +3 −3 | The class scheme on the caller's side: `writer` calls `Flag.set` with no spec hypothesis and no measure of the callee. |
| `docs/history/lantana/fuel-study/proto/ClassLock.lean` |  | new +38 |  | The class scheme for a function that waits: the ticket lock's `acquire`. |
| `docs/history/lantana/fuel-study/proto/Inferred.lean` |  | new +71 |  | Scheme: the measure of a spec is found by unification. |
| `docs/history/lantana/fuel-study/proto/Axioms.lean` |  | new +13 |  | The axioms that the theorems of the first prototypes depend on. |
| `docs/history/lantana/fuel-study/proto/Budget.lean` |  | new +584 |  | The prototype of the unit: one unit pays code, calls, loops and waits. `Lantana/Budget/Core` supersedes it. |
| `docs/history/lantana/fuel-study/proto/BudgetFlag.lean` |  | new +519 | +8 −8 | The flag and its client against the prototype: no proof opens a callee's spec or counts steps. |
| `docs/history/lantana/fuel-study/proto/BudgetLoop.lean` |  | new +76 |  | A loop against the prototype: each step down the variant pays one pass. |
| `docs/history/lantana/fuel-study/proto/BudgetObl.lean` |  | new +106 |  | A function that gets a new obligation while it runs; the gas takes its unit in. |
| `docs/history/lantana/fuel-study/proto/BudgetTree.lean` |  | new +112 |  | A branching recursion whose variant is in its depth; `grow` has a depth above `ℵ`. |
| `docs/history/lantana/fuel-study/proto/BudgetApply.lean` |  | new +62 |  | A function that calls a function it is given, whose depth is a parameter of the spec. |
| `docs/history/lantana/fuel-study/proto/BudgetMach.lean` |  | new +100 |  | The toy machine against the prototype: one rule pays every jump. `Lantana/Budget/ToyMach/Rules.lean` supersedes it. |
| `docs/history/lantana/fuel-study/proto/GasFail.lean` |  | new +78 |  | What the gas refuses, with the message checked. |
| `docs/history/lantana/fuel-study/proto/SizeBench.lean` |  | new +42 |  | What the size check costs, for functions of the examples and for synthetic bodies. |
| `docs/history/lantana/fuel-study/proto/BudgetAxioms.lean` |  | new +48 |  | The axioms that the `Budget` prototypes depend on. |

## 20. Documents

Each section above names the document to read before its files. This table lists the documents in
that order, then the notes of the study, then `README.md`. This guide is new on `agent/fuel-study`
too and has no row.

Three documents record the study and do not describe the library: `fuel-modularity.md`,
`fuel-clocks.md` and `budget-questions.md`. The last one holds the questions that are open with the
owner.

The ranges did not change the documents of the logic without step-indexing: the notes
`ordinal-semantic-levels-for-higher-order-separation-logic.md`,
`positive-recursion-and-wp-inside-invariants.md`, `fixed-points-of-relational-tests.md` (with the
example `xv6-switch-poc.md`) and `self-referential-contracts-without-step-indexing.md`, their
digest `stratified-model-and-anchored-fixed-points-digest.md`, and
`trace-without-step-indexing.md`, the design that the trace layer follows; nor the documents of
the port, `docs/history/lantana/port-without-step-indexing.md` (the port and its decisions) and
`docs/history/lantana/port-redesign.md` (the two foundations in the port and the user's interface).

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `docs/temporal.md` | new +214 |  |  | The temporal layer: traces, trace properties, thread systems, and the attempt–grant theory of fairness. |
| `docs/model.md` | new +221 |  | +48 −5 | The obligation model behind the sealed interface: obligations, witnesses, the forest, the model update, and the interface (§7). The cleanup adds the ghost state of obligations and witnesses (§8), which the headers of `OSat.lean` and `OWit.lean` explained. |
| `docs/activity.md` | new +78 |  |  | The overview of crashed threads and the thread node; it points into `model.md`, `program-logic.md` and `adequacy.md`. |
| `docs/fairness.md` | new +392 |  | +1 −1 | Declared fairness assumptions and fairness witnesses, with the coin as the worked example. |
| `docs/program-logic.md` | new +421 | +12 −3 | +1 −1 | Configurations and runs with events, one step of `lWP`, its call specification and its coinduction hypotheses, evaluation contexts, the floor of stored code, call specifications and their closing, claims, the lifting lemmas, and HeapLang's instance and tactics. `agent/fuel-study` adds the forms `_mupd`. |
| `docs/adequacy.md` | new +550 |  | +11 −6 | Temporal formulas, guarantees, the atoms of the state and the events, the adequacy proof, the test of events (§2.1) and the crash test (§6). |
| `docs/crash-registry.md` | new +345 |  | +3 −2 | The crash registry: groups, promises, the members' operations, the crash, and the readings on traces. |
| `docs/toymach.md` | new +677 | +207 −78 | +101 −12 | The toy machine, from its language to its theorem. `agent/fuel-study` rewrites the parts on how the machine pays (boundaries, the entries of the ledger, laps) and points to `budget.md`, §10. The cleanup adds what the module headers explained, with the lemmas of each file, and a table of the files (§11). |
| `docs/naming.md` | new +206 | +2 −1 |  | The naming conventions, Lantana's own choices, the accepted exceptions, the lint and the rename tools. `agent/fuel-study` adds the exception for `Budgeted`. |
| `docs/rocq.md` | new +240 |  |  | The relation to the Rocq development, in prose: what is shared and what differs. It replaces the generated table. |
| `effc218:docs/rocq-correspondence.md` | deleted −3701 |  |  | The generated table of Rocq names, 3,701 lines. |
| `docs/paper-correspondence.md` | +52 −47 |  |  | The Lean name of each item of the paper, with the new names and paths. |
| `docs/history/lantana/iris-lean-proposal.md` | +26 −11 |  |  | The names and paths follow the tree, and one item is new: §7, the composition instances of evaluation contexts. |
| `docs/history/lantana/performance.md` | +9 −7 |  | +1 −1 | The names of modules follow the tree. The measurements are those of 2026-10-16. |
| `docs/history/lantana/fuel-modularity.md` |  | new +407 |  | Study note of 2026-12-03: what spec hypotheses cost in the context of a proof, and four ways to state the fuel of a spec. The measurements are in `docs/history/lantana/fuel-study/`. |
| `docs/history/lantana/fuel-clocks.md` |  | new +754 | +6 −5 | Study note: one unit per call, with depths, gas and clocks, on the prototypes. `budget.md` describes what was built from it. |
| `docs/budget.md` |  | new +741 | +32 −30 | The reference of the budget framework and the porting guide: units, depths, costs, funds, gas, the HeapLang part, the twenty ports, and ToyMach (§10). |
| `docs/history/lantana/budget-questions.md` |  | new +441 | +43 −32 | The 27 questions on the framework, open with the owner unless marked answered, each with what the work does in the meantime. Read it after `budget.md`. The cleanup extends questions 16 (rules that nothing uses) and 27 (proofs that are copies). |
| `docs/history/lantana/budget-machcsl.md` |  | new +88 | +13 −13 | Each budgeted rule of ToyMach with the declaration of MachCSL that would take the same form, and what the port shows for MachCSL. |
| `README.md` | +90 −90 | +10 −2 |  | `agent/machine`: the layers, the checks and the index of documents follow the tree. `agent/fuel-study`: the rows of `Lantana/Budget` and the budget documents. |

## 21. What the audit left open

The cleanup applied what follows from the conventions. It left the points below, because each is a
decision on a statement or on the design. They are findings of a reading, not of a proof; each names
where to look. `docs/history/lantana/budget-questions.md` holds the open questions on the budget framework, which
this list does not repeat.

### Statements

- An inherited trace property says less than its docstring: `clientSpec`
  (`Lantana/HeapLang/Examples/TicketLock2Client.lean:251`). It asks a property of some pair of
  locations, and the pair `next = curr` has it on every trace (section 12). A statement about the
  lock that the program creates would name it, as `fairLockStarvationFree` does for a lock value
  (`Lantana/HeapLang/Examples/TicketLock2.lean:1063`).

### Names

- `Th.carriers` is the bill of a thread and `Par.bill` the bill of a parent
  (`Lantana/ProgramLogic/OblForest.lean:55`, `Lantana/ProgramLogic/OblForest.lean:257`): two words
  for one notion. The notation of the first, `thCarriers`, has about six hundred uses.
- Six lemmas with the suffix `_mupd` take a base model update, whose rules elsewhere have the suffix
  `_mupdBase`: three in `Lantana/ProgramLogic/Lifting.lean`, one in `OwnedActions.lean`, and
  `lwp_stateInterp_mupd` and `lwp_stateInterp_mupd_gen` in `WeakestPre.lean`.
- The lemmas on `strongUntil` are named `until_*`, after the notation
  (`Lantana/Temporal/TracePropRules.lean`).
- `FlagFork` names its end-to-end theorems `main_adequacy`, `main_safety_adequacy` and
  `main_liveness_safety`, where the other examples say `adequacy`.
- In `Lantana/ToyMach/BaseLemmas.lean`, `lwp_step_gen` and `lwp_step_gen_mupd` are the toy's own
  lemmas with the names of general rules.

### Proofs written more than once

- ToyMach: the step of a dead thread is proved five times, four in `BaseLemmas.lean` and one in
  `RulesAt.lean`. The `_acc` rules of `RulesAt.lean` repeat the proofs of those of `Rules.lean`, and
  `wpPower_on_era` and `wpPower_cut_era` share the power thread's step.
- The budgeted ToyMach repeats proofs of the original (`docs/history/lantana/budget-questions.md`, question 27).
- Four adequacy theorems of `Lantana/Trace/Adequacy/Safety.lean` and
  `Lantana/Trace/Adequacy/Temporal.lean` (`lwp_adequacy_safety_dec_late_gen`,
  `lwp_adequacy_temporal_at_dec_late`, `lwp_adequacy_temporal_safety_at_dec_late`,
  `lwp_adequacy_temporal_notStuck_at_dec_late`) turn their premise into the premise of their form
  `_si_late` by the same lines.
- The tests of `Crash/` and `CrashGroup/` have the same helpers, and seven ToyMach tests start with
  the same power-on.
- The gas tactics restate parts of the step tactics of `Lantana/HeapLang/ProofMode.lean`
  (`Lantana/Budget/HeapLang/ProofMode.lean`).

### Structure

- A conjunction that recurs has no name in four places: the pieces of the threads that a step forks
  (`Lantana/ProgramLogic/Lifting.lean`), the pieces of the initial threads
  (`Lantana/Trace/Adequacy/Safety.lean`), the nodes of a group
  (`Lantana/Trace/CrashRegistry/Basic.lean`), and the six facts of a run in the one-step property
  (`Lantana/Trace/Guarantee.lean`).
- 60 files of `Lantana/` open `@[expose] public section`, without `noncomputable`, and 197 open
  `@[expose] public noncomputable section`.
- The credits of fairness witnesses are stored in the cameras of `OWit`, under keys typed `OblId`
  (`Lantana/BaseLogic/Model/OFair.lean:91`).
- General lemmas sit in examples: `Flag.ndot_subset_diff`, with copies in other examples, and the
  lemmas `guar_sep_drop*`, which belong with `Lantana/Trace/GuaranteeRules.lean`.
- `Lantana/ToyMach/SpecBytes.lean` has 32 lines and could join `Spec.lean`. Lemmas on the mirrors
  are in `Lantana/ToyMach/Ranks/Invariants.lean` and `Lantana/ToyMach/Ranks/EraRegistry.lean` as
  well as in `Lantana/ToyMach/Resources.lean`.

### Comments and documents

- The inherited proofs of the HeapLang examples keep about a hundred comments that narrate a proof
  step.
- Long inherited headers hold explanations that no document has: in `Lantana/Algebra/`, the
  Iris-level part of `Lantana/BaseLogic/`, the guarantee files of `Lantana/Trace/`, and the
  examples.
- No document describes `Lantana/Prelude/`, `Lantana/Algebra/` or the Iris-level part of
  `Lantana/BaseLogic/`.
- Of the 99 test files, 75 have no `# Title` header and 79 have no pointer to a document.

## 22. What the cleanup renamed, moved or deleted

The cleanup changes names, comments and the place of lemmas. This section lists every declaration
that it renamed, moved or deleted, and its few other changes of substance, so that a name from
before `84d98d7` can be found.

Not listed: module headers, docstrings and comments. Headers were shortened to name the main
declarations and to point to a section of a document; long docstrings were cut to one sentence;
comments that narrate a proof step were removed from the files that the two branches wrote.

### Renamed

The 81 renames, by part of the library. A name is given without the namespace that its part makes
plain: `Lantana`, `Lantana.HeapLang.Examples`, `Lantana.ToyMach` or `LantanaTest`.

| The layers below the languages: old name | New name |
|---|---|
| `guar.persistent` | `guar_persistent` |
| `guar.ne` | `guar_ne` |
| `simplEx_ghost` | `simplExists_ghost` |
| `simplEx_visible` | `simplExists_visible` |
| `simplEx_true` | `simplExists_true` |
| `TrSpec.mu_unfold_right_guarded` | `TrSpec.not_mu_unfold_right_guarded` |
| `untilCert_assigned` | `until_cert_assigned` |
| `untilCert_discharged` | `until_cert_discharged` |
| `get_obligationsThreadActive` | `modelInterp_obligationsThreadActive` |
| `UchainLogWf` | `UntilChainLogWf` |
| `uchainLogWf_fuel_lt_of_lt` | `untilChainLogWf_fuel_lt_of_lt` |
| `uchainLogWf_cons` | `untilChainLogWf_cons` |
| `uchainLogWf_app` | `untilChainLogWf_app` |
| `uchainLogWf_lt_of_fuel_lt` | `untilChainLogWf_lt_of_fuel_lt` |
| `UchainGpreS` | `UntilChainGpreS` |
| `UchainGS` | `UntilChainGS` |
| `uchainAuth` | `untilChainAuth` |
| `uchainAuth_unfold` | `untilChainAuth_unfold` |
| `uchainPin` | `untilChainPin` |
| `uchainPin_unfold` | `untilChainPin_unfold` |
| `Model.OPreds.mprog_step_kids` | `Model.OPreds.mprog_step_bill` |
| `Model.OFair.counts_take` | `Model.OFair.counts_delete` |
| `Fair.counts_take` | `Fair.counts_delete` |
| `Model.modelInterp_mupd_steps` | `Model.mupd_run` |
| `mupdBase_modelInterp_steps` | `mupdBase_modelInterp_run` |
| `mupd_modelInterp_steps` | `mupd_modelInterp_run` |
| `own_inv_persistent` | `ownInv_persistent` |
| `own_inv_acc` | `ownInv_acc` |
| `own_inv_alloc` | `ownInv_alloc` |
| `own_inv_alloc_open` | `ownInv_alloc_open` |
| `own_inv_to_inv` | `inv_of_ownInv` |
| `mapForall2_intro` | `MapForall2.intro` |
| `mapForall2_refl` | `MapForall2.refl` |
| `mapForall2_empty` | `MapForall2.empty` |
| `mapForall2_choice` | `MapForall2.choice` |
| `condRel_iff` | `condRel_congr` |
| `condRel_iff_lookup` | `condRel_congr_lookup` |
| `Fairness.Action.holds_strong` | `Fairness.Action.strong_holds_iff` |
| `Fairness.Action.holds_weak` | `Fairness.Action.weak_holds_iff` |
| `Fairness.Sched.holds_assumption` | `Fairness.Sched.assumption_holds_iff` |
| `lockLevel_get_lb` | `lockLevel_get_lockLevelLb` |
| `Model.FairInvLb.mono` | `Model.FairInvLb.anti` |
| `disjointList_cons_iff` | `disjointList_cons_iff_forall` |
| `disjointList_cons` | `disjointList_cons_iff` |
| `disjointList_cons_mpr` | `disjointList_cons` |
| `later_exists_timeless_pers` | `later_exists_timeless_persistent` |

| HeapLang and its examples: old name | New name |
|---|---|
| `TaskQueueFlagStableClient.guar_exists_flag` | `TaskQueueFlagStableClient.guar_exists_isFlag` |
| `Flag.guar_exists_flag` | `Flag.guar_exists_isFlag` |
| `Handoff.guar_exists_handoff` | `Handoff.guar_exists_isHandoff` |
| `TaskQueueClient.guar_exists_taskQueue` | `TaskQueueClient.guar_exists_isTaskQueue` |
| `Flag.flagResponse_ext` | `Flag.flagTrSpec_flagResponse` |
| `FlagStable.flagResponse_ext` | `FlagStable.flagTrSpec_flagResponse` |
| `Handoff.handoffInvTrSpec_ext` | `Handoff.handoffInvTrSpec_handoffTr` |
| `primStep_val_baseStep` | `baseStep_of_primStep_ofVal` |
| `fillItem_expToVal_none` | `toVal_fillItem` |
| `FlagClient.writerReturnN` | `FlagClient.returnN` |
| `ExtendedInt.ExtInt.ltRel_dec` | `ExtendedInt.ExtInt.ltRel_decidable` |
| `Paradox.loopRun_behavior` | `Paradox.loopRun_isBehavior` |
| `NonstrictMove.loopRun_behavior` | `NonstrictMove.loopRun_isBehavior` |
| `Paradox.loopRun_fair` | `Paradox.loopRun_fairScheduling` |
| `NonstrictMove.loopRun_fair` | `NonstrictMove.loopRun_fairScheduling` |

| ToyMach: old name | New name |
|---|---|
| `StoreMoves.counts_eq_of_not` | `StoreMoves.counts_eq_addGrant_of_not` |
| `TopMoves.counts_eq_of` | `TopMoves.counts_eq_addGrant_of` |
| `lap_refill` | `lapPackage_refill` |
| `lap_fair_refill` | `lapPackage_fair_refill` |
| `rep_large_le_unit` | `rep_large_le_rep_hartUnit_mul_large` |
| `eraSpec_link_delete_of_hartHalted` | `eraSpec_link_delete_secHalts` |

| The budget framework: old name | New name |
|---|---|
| `Handoff.Budgeted.guar_exists_handoff` | `Handoff.Budgeted.guar_exists_isHandoff` |
| `TaskQueueClient.Budgeted.guar_exists_taskQueue` | `TaskQueueClient.Budgeted.guar_exists_isTaskQueue` |
| `Queue.Budgeted.dequeueBody` | `Queue.Budgeted.dequeueCost` |
| `Budget.Cost.below_gas` | `Budget.Cost.gas_below` |

| Tests: old name | New name |
|---|---|
| `CrashGroup.link_groupS` | `CrashGroup.groupS_link` |
| `CrashGroup.dead_groupS` | `CrashGroup.groupS_dead` |
| `CrashGroup.guar_left` | `CrashGroup.guar_groupS_left` |
| `CrashGroup.factRec_mem` | `CrashGroup.mem_of_factRec` |
| `Crash.fin_of_work` | `Crash.fin_eq_false_of_work` |
| `Crash.Shape.work_of_fin` | `Crash.Shape.work_of_fin_eq_false` |
| `Crash.not_crashed_fin` | `Crash.not_crashed_of_fin` |
| `ToyMach.resvN` | `ToyMach.testResvN` |
| `ToyMach.eventsN` | `ToyMach.testEventsN` |
| `ToyMach.eventsN_subset` | `ToyMach.testEventsN_subset` |

### Moved

Paths are those of the tree at `84d98d7` (From) and at `3bb28fd` (To); a path that the development
does not have is cited in the tree of its commit. A moved declaration keeps its name unless the
last column gives another.

| Declaration | From | To |
|---|---|---|
| `MapForall2.insert_some`, `.delete_of_insert`, `.and`, `.eq_empty` | `Lantana/BaseLogic/Model/MapBigOp.lean` | `Lantana/Prelude/NatMap.lean` |
| `OblIds.exists_max_rank`, `OblIds.exists_leaf` | `Lantana/ProgramLogic/OblForestRules.lean` | `Lantana/Prelude/Ids.lean` |
| `OblIds.bigSepS_insert`, `.bigSepS_erase`, `.bigSepS_wand_intro` | `Lantana/BaseLogic/Model/OPreds.lean` | `Lantana/BaseLogic/BigOp.lean` |
| `Model.OPreds.bigSepM_restrict` | `Lantana/BaseLogic/Model/OPreds.lean` | `Lantana/BaseLogic/BigOp.lean`, as `bigSepM_restrict` |
| the private `bigSepS_union_2`, proved twice | `Lantana/ProgramLogic/OblForestRules.lean`, `Lantana/Budget/Core/Fund.lean` | `Lantana/BaseLogic/BigOp.lean`, as `OblIds.bigSepS_union_2` |
| the private `extends_delete` | `Lantana/BaseLogic/Model/OFair.lean` | `Lantana/BaseLogic/FairWitness.lean`, as `Model.FairWitnesses.Extends.delete` |
| `Model.OForest.oblPiece_of_fuel` | `Lantana/BaseLogic/Model/OPreds.lean` | `Lantana/BaseLogic/Model/OForest.lean` |
| the private `mupd_mono_of` | `Lantana/BaseLogic/Model/OPreds.lean` | `Lantana/BaseLogic/Model/MUpd.lean`, as `Model.mupd_mono` |
| `ToyMach.crashed_iff_mem_getElem?`, its `Decidable` instance, `ToyMach.crashed_set_eq` | `Lantana/ToyMach/Crash.lean` | `Lantana/ProgramLogic/Configuration.lean`, as `Cfg.crashed_iff_mem_getElem?` and `Cfg.crashed_set_eq`, for any language with a `Crash` instance |
| `Budget.fuels_insert` | `Lantana/Budget/Core/Fund.lean` | `Lantana/ProgramLogic/OblForestRules.lean`, as `Obl.fuels_singleton_insert` |
| `ToyMach.eraSpec_dead` | `84d98d7:Lantana/ToyMach/EraCut.lean` | `3bb28fd:Lantana/ToyMach/EraRegistry.lean` |
| `ToyMach.eraSpec_layer_flagStored`, `eraSpec_layer_secHalts`, `eraSpec_link_delete_flagStored` | `84d98d7:Lantana/ToyMach/Harts.lean` | `3bb28fd:Lantana/ToyMach/EraRegistry.lean` |
| `ToyMach.eraMirror_reset` | `84d98d7:Lantana/ToyMach/Programs.lean` | `Lantana/ToyMach/Resources.lean` |
| `Lantana.Nat.exists_min`, `Lantana.Nat.minWitness` and its two lemmas | `Lantana/Prelude/Nat.lean`, in the namespace `Lantana` | the same file, as `Nat.exists_min` and `Nat.minWitness` |

### Deleted

| Declaration | Why |
|---|---|
| `ToyMach.mem_oblIds_insert` | `OblIds.mem_insert` says the same. |
| the private `ghostVar_alloc_halves` of `3bb28fd:Lantana/ToyMach/World.lean` | `ghostVar_halves_alloc` of `Lantana/ToyMach/Resources.lean` says the same and is now public. |
| `ToyMach.wpHartAt_of_eraSpec_dead` | Its one use is `wpHartAt_of_eraOver` after a rewrite with `eraSpec_dead`. |
| `TicketLockMono.Budgeted.initDepth`, `releaseDepth`, `deleteDepth`, `acquireDepth` | The port opens the four depths of `TicketLock.Budgeted`, which they abbreviated. |
| `LantanaTest.ToyMach.outVar_quarters` | A copy of the library's lemma of that name. |
| `LantanaTest.Crash.insert_empty`, `LantanaTest.CrashGroup.insert_empty`, `LantanaTest.CrashGroup.erase_singleton` | `OblIds.insert_empty`, new in `Lantana/Prelude/Ids.lean`, and `OblIds.erase_singleton` of that file say the same. |
| `LantanaTest.StatementForms.main_liveness_safety` | Now an `example`: it had the name and the statement of `FlagFork.main_liveness_safety`. |
| four axiom checks and two instance examples of the tests | Each was in two test files; `power_spec`, `lwp_adequacy_temporal`, `lwp_adequacy_safety` and the `ThreadSystem` instances are checked once. |

### Other changes

The other changes of substance:

- Three namespaces of invariants have new labels: `toyN` is `nroot.@"toy"` (was `"toymach"`),
  `eraRegN` is `toyN.@"era_reg"` (was `"reg"`), and `FlagClient.returnN` is `nroot.@"return"` (was
  `"writer_return"`).
- `Cfg.crashed_set_eq` is stated for any language, and the tests' lemmas of that name follow from
  it. The `Decidable` instance of `Cfg.Crashed` asks that `Crash.crashed` is decidable.
- The proof of `bigSepM_restrict` no longer uses a lemma of the model; its statement is the same.
- `Lantana/ToyMach/Safety.lean` imports `Invariants` and no longer `Programs` (in the development
  it imports `Readings`). `Lantana/Prelude/FunMap.lean`, `Lantana/BaseLogic/BigOp.lean` and
  `3bb28fd:Lantana/BaseLogic/LaterPersistent.lean` import `Lantana.Init`, as every other module
  does.
- The 101 axiom checks of the tests that were bare `#print axioms` are under `#guard_msgs`, and the
  expected messages of axiom checks are wrapped at 100 columns.
