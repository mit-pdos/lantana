# Review guide: `agent/machine` and `agent/fuel-study`

This guide lists the 345 files that the two branches changed, in an order for a bottom-up review: a
file comes after every listed file that it imports. Each file has a short remark: what it holds,
what the branches changed, and for some files what to check.

`agent/fuel-study` contains `agent/machine`. One checkout of `agent/fuel-study` at `3bb28fd` shows
the state in which the three ranges end.

The remarks describe the files as they are in the development, on the logic without
step-indexing of `no-step-index/` (`no-step-index/README.md`): propositions on a tower of resource
worlds indexed by ranks, invariants at ranks and no later modality, and `lWP` a greatest fixpoint
with coinduction hypotheses. The row of a file that the development does not have says so, and
the introduction of each section names the files of its layer that the ranges did not change.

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

The sections, with the lines that each range added and removed:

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

- A study with measurements and prototypes: `docs/fuel-modularity.md`, `docs/fuel-clocks.md` and
  `scripts/fuel-study/` (sections 19 and 20).
- The budget core: a specification asks one unit of a depth at a layer, and names no measure
  (section 14).
- The HeapLang part and the ports of twenty examples (section 15).
- ToyMach pays at boundaries: every instruction is followed by a jump to the next label, a hart's
  entry in the ledger also pays a blocked store, and the device's entry holds fuel (the `fuel-study`
  column of section 13). Four lifting lemmas take a model update in front of the step (section 9).
- The ToyMach part and the port of the toy's theorem (section 16).
- The documents `docs/budget.md`, `docs/budget-questions.md` and `docs/budget-machcsl.md`.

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
     `Fairness/AttemptGrant.lean`, `FairnessAssumption.lean`, `Action.lean`, `OwnView.lean` and
     `Scheduling.lean`.
   - `Lantana/ProgramLogic/Language.lean` (the class `Crash`), `Configuration.lean`,
     `Fairness.lean`, and the definitions of `OwnedActions.lean`.
   - The statements of `Lantana/Trace/Adequacy/Temporal.lean` and `Adequacy/Safety.lean`, the atoms
     `TrProp.state` and `TrProp.stateEvents` of `Lantana/Trace/StateAtom.lean`, and `Cfg.NotStuck`
     in `Adequacy/RunStep.lean`, with which the ToyMach properties are written.
   - `Lantana/ToyMach/Lang.lean` (with its `Crash` instance), `Spec.lean`, `SpecBytes.lean`,
     `SpecNoStuck.lean`, `Fairness.lean`, and the statement of `toy_theorem` in `Liveness.lean`.
   - `Lantana/HeapLang/Fairness.lean`, the statement of `Coin.adequacy`, and the trace properties
     that the other examples' end-to-end theorems conclude (`rMain`, `rClient`, `clientSpec`).
2. **The interfaces that proofs are written against.** Read the statements.
   - The ranks of propositions and the floor in `Lantana/BaseLogic/IProp.lean` (`HasRank`, `Fits`,
     `IPropAt`, `floor`), the invariant state of the fancy update in `FUpd.lean` (`InvGS`), and the
     rules of invariants at ranks in `Invariants.lean`.
   - `Lantana/ProgramLogic/OblForest.lean`, `WeakestPre.lean` (`lwp.step`, and the coinduction
     hypotheses with `lwp_base`, `lwp_step_intro` and `lwp_coind`) and `Lifting.lean`.
   - The judgment against an interface and the specifications of operations, which libraries and
     their clients are written against: `Lantana/ProgramLogic/Interface.lean` and `Call.lean`.
   - The new rules of `Lantana/Trace/TemporalFormulaRules.lean`, and `Lantana/Trace/CrashRegistry/`.
   - `Lantana/ToyMach/Rules.lean` and `RulesAt.lean`, with the definitions `wpHartAt`, `wpDevAt` and
     `wpPower` of `BaseLemmas.lean` that they are stated in.
   - `Lantana/Budget/Core/Fund.lean` and `Gas.lean`, and `Lantana/Budget/ToyMach/Rules.lean`.
3. **The model behind the interface.** `Lantana/BaseLogic/Model/OForest.lean`, `OFair.lean`,
   `MUpd.lean` and `OPreds.lean` hold most of the model's new code. The end-to-end theorems mention
   the model only through the class `ModelGS` in the hypothesis of the adequacy theorems, so a
   definition there cannot change what a proved theorem says; read them for maintainability. The
   same holds of the model of the propositions, the tower of `no-step-index/NoStepIndex/Tower/`
   and the fancy update of `no-step-index/NoStepIndex/Mask/`, which the hypothesis reaches through
   `IProp GF` and the class `InvGS`.
4. **Renames and moves.** `Algebra`, the first part of `BaseLogic` apart from its three new files,
   the adapted files of `Trace`, and the examples of HeapLang. Skim the diffs.

## 5. The initial module and `Prelude`

All changes but the cleanup's are on `agent/machine`. The Rocq tracking leaves the initial module,
and four new modules collect general lemmas and types that the layers above had kept locally.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Init.lean` | +2 −4 |  |  | The module that every other module of the library imports, directly or through another. It no longer imports `Std/Porting`, so its only import is `Iris.Init`. |
| `Std/Porting.lean` | deleted −75 |  |  | It defined the attribute `lantana_alias` and the command `#lantana_ignore`, which tied a declaration to its Rocq name. `docs/rocq.md` now states the relation in prose. |
| `Std.lean` | deleted −7 |  |  | The aggregator of `Std/Porting`. |
| `Prelude/FunMap.lean` | new +39 |  | +1 −0 | `FunMap K V`: the functions `K → Option V` read as partial maps, so that Iris-Lean's `insert`, `delete` and `∅` elaborate on them. Three lemmas say what they are at a key. |
| `Prelude/List.lean` | new +70 |  | +4 −3 | General lemmas on `List` and `Option`, collected from the histories, the thread pools and `NatMap`. The audit found none that repeats a lemma of core Lean or of Batteries. |
| `Prelude/Nat.lean` | new +45 |  | +0 −4 | The least witness of a satisfiable predicate on `Nat`, classical: `Nat.exists_min` and `Nat.minWitness`. The fairness theory uses it for the next hit, a thread's next step and the least claim. |
| `Prelude/Ordinal.lean` | +7 −44 |  | +1 −2 | The Rocq annotations and the references to the Rocq files are removed. No declaration is added or removed. |
| `Prelude/NatMap.lean` | new +218 |  | +52 −17 | `NatMap` and `NatSet`, the carriers of the maps and sets of ids. The pointwise relations moved here from `BaseLogic/Obligation.lean`, generalised from `OidMap` and renamed `MapForall2`, `CondRel` and `RelPreservesCond`. `NatMap.fresh`, a key not in a map, replaces `freshOid` and `Obls.fresh`. Cleanup: the four lemmas on `MapForall2` that had stayed in `BaseLogic/Model/MapBigOp.lean` moved here. |
| `Prelude/Ids.lean` | +59 −14 |  | +41 −0 | `Oid`, `Oids`, `OidMap` are renamed `OblId`, `OblIds`, `OblMap`. New: `ThreadMap`, the ids of fairness witnesses (`FairWitId`, `FairWitIds`, `FairWitMap`) and lemmas on sets and maps of obligations. Cleanup: `OblIds.exists_max_rank` and `OblIds.exists_leaf` moved here from `ProgramLogic/OblForestRules.lean`, and `OblIds.insert_empty` is new. |
| `Prelude.lean` | +4 −0 |  |  | Aggregator: imports the four new modules. |

## 6. `Temporal`

New on `agent/machine`; `agent/fuel-study` touches it only in the cleanup. Read `docs/temporal.md`
first.

The layer knows neither Lantana's language nor Iris: it is about traces of any type of
configurations. It replaces `ProgramLogic/Trace.lean` and three files of `Lantana/Trace` (sections 9
and 10), whose traces carried the scheduled thread at each position. Here a trace carries no thread
label, and a schedule is a separate object.

The end-to-end theorems take `fairScheduling` and the declared fairness assumptions from this layer,
so its definitions are part of what those theorems say.

Tests: `LantanaTest/Temporal.lean`, `LantanaTest/LeadsTo.lean`, `LantanaTest/Fairness.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Trace.lean` | new +158 |  | +3 −3 | Traces `Trace C` over any type `C` of configurations, the atomic propositions, the trace properties `TrProp C` with the connectives of linear temporal logic, and entailment `R ⊆ S`. Read the definitions: every later statement about a run is written with them. |
| `TracePropRules.lean` | new +394 |  | +2 −2 | The rules of entailment: the connectives and atoms, coinduction for `□ₜ`, induction for `Uₜ`, the classical dualities, infinitely often and eventually always read at positions, the `Absolute` properties, and the fixpoints. It continues the deleted `Lantana/Trace/TracePropRules.lean`. |
| `Fairness/MissHit.lean` | new +323 |  | +3 −3 | The engine of the fairness theory, on two predicates of positions: infinitely many misses force infinitely many hits, which is the existence of a counter (`MissHit.fair_iff_counter`). It is not part of the theory's interface. |
| `LeadsTo.lean` | new +151 |  | +1 −0 | `P ⇝ₜ Q` is `□ₜ (P →ₜ ◇ₜ Q)`: its reading at positions, its rules, and the form with an exception, `P ⇝ₜ (Q ∨ₜ X)`. Items 4 and 5 of the ToyMach theorem are stated with it. |
| `ThreadSystem.lean` | new +92 |  | +1 −1 | The class `ThreadSystem C`: for each thread id, the thread's trace step and its activity. Over it: `stepOf i`, `active i`, the behaviors (`isBehavior`) and the schedules. Check `isBehavior`: the adequacy theorems quantify over it. |
| `Fairness/AttemptGrant.lean` | new +232 |  | +1 −1 | The core, over two trace properties, the attempts and the grants: `fair`, `isCounter`, `certain`. Its theorems hold for every instance: `fair_iff_attempt` gives the meaning and `fair_iff_counter` the counter. |
| `Fairness/FairnessAssumption.lean` | new +208 |  | +1 −1 | A `FairnessAssumption` is an attempt–grant pair decided by the transition at each position: the notion that a language declares. `holds` is its fairness, and the move of its counter depends on the transition alone. |
| `Fairness/Action.lean` | new +131 |  | +9 −9 | An `Action` is an enabling condition and a grant relation. `strongFair` and `weakFair` are the textbook statements, and the recipes `strong` and `weak` make assumptions that hold exactly when they do. Check the two textbook statements. |
| `Fairness/OwnView.lean` | new +130 |  | +8 −7 | `a.own i`, a thread's view of an action: the attempts are the thread's steps from a configuration where the action is enabled. The view is sound when every grant is a transition of the thread (`OwnGrant`, `own_holds_of_strongFair`). It is complete when the thread steps infinitely often and the enabling condition persists (`strongFair_iff_own_holds`). Check `own`: ToyMach's declared assumptions are owners' views (`OwnedActions`), so the hypothesis of the toy's theorem is read with it. |
| `Fairness/Scheduling.lean` | new +98 |  | +3 −2 | Fair scheduling as one more action for each thread, enabled where the thread is active. `fairScheduling := ∀ₜ i, Sched.strongFair i` is the hypothesis of the adequacy theorems. It continues the deleted `Lantana/Trace/FairScheduling.lean`. |
| `Fairness/FairLabel.lean` | new +212 |  | +1 −1 | A fairly scheduled behavior has a schedule that names every thread that is active infinitely often, infinitely often while it is active (`exists_fair_schedule`), by a diagonal construction. Adequacy uses the corollary `exists_fair_schedule_schedCounters`, which adds the counters under the schedule. Judgment: the hardest proof of the layer; its statement is short. |
| `Fairness.lean` | new +23 |  | +1 −1 | Aggregator of the fairness modules, with a one-paragraph overview of the theory. |
| `Lantana/Temporal.lean` | new +11 |  |  | Aggregator of the layer. |

## 7. `Algebra`

Six files, all modified on `agent/machine`; `agent/fuel-study` touches one, in the cleanup. The
diffs remove the Rocq annotations and rename declarations to Iris-Lean's conventions.

Judgment: skim the diffs; no file needs a full read. Tests: `LantanaTest/Algebra.lean` and
`LantanaTest/Measure.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `ListOfSets.lean` | +33 −85 |  | +6 −6 | `disjointList` is renamed `DisjointList`. Rocq annotations removed. The cleanup names the three lemmas on a cons `disjointList_cons`, `disjointList_cons_iff` and `disjointList_cons_iff_forall`. |
| `AuthMra.lean` | +26 −76 |  |  | Renames: `included` to `inc`, `lex` to `Lex`. Rocq annotations removed. |
| `Measure.lean` | +20 −60 |  |  | Rocq annotations removed. No declaration is added or removed. |
| `OCM.lean` | +15 −159 |  |  | Rocq annotations removed, with the section that related the order to Rocq's `quotient` and `partition` modules. No declaration is added or removed. |
| `BCred.lean` | +18 −61 |  |  | Renames: `included_iff` to `inc_iff`, `creditBound_included` to `creditBound_inc`. Rocq annotations removed. |
| `Bank.lean` | +17 −74 |  |  | Renames: the four lemmas `*_included` to `*_inc`. Rocq annotations removed. |

## 8. `BaseLogic`

All changes but the cleanup's are on `agent/machine`. The layer has two parts.

The first part is the logic library: the fancy update, invariants and ghost state in any universe,
over the propositions of `NoStepIndex`. The ranges renamed declarations, moved two files from the
examples and added three (`BigOp.lean`, `LaterPersistent.lean`, `CInvariants.lean`). The layer
also has `IProp.lean` (the propositions `IProp GF` at a world signature, their ranks and the
floor) and `ClosedWorld.lean` (the closed worlds `WorldSig.closed`). It has no file on the later,
later credits, the relational update or satisfiability, so the four rows of such files say "not in
the development".

The second part is the obligation model: `Obligation.lean`, `Witness.lean`, `ModelRel.lean`,
`Forest.lean`, `FairWitness.lean`, `Model/` and `Model.lean`. Three files of the first part
(`Satisfiable.lean`, `CInvariants.lean`, `InvHeap.lean`) sit among its rows because of the import
order. Read `docs/model.md` first, then `docs/activity.md` for crashed threads and
`docs/fairness.md` for fairness witnesses. Three things are new in the model: the bill of a thread
as ghost state, the nodes of crashed threads, and fairness witnesses with the counts of their
assumptions.

Judgment: read `Model/OForest.lean`, `Model/OFair.lean`, `Model/MUpd.lean` and `Model/OPreds.lean`
in full, and skim the rest. Program proofs see the model only through the interface of section 9.

Tests: `LantanaTest/Cameras.lean`, `ClosedWorld.lean`, `FUpd.lean`, `IrisIdioms.lean`,
`Model.lean`, `OSat.lean`, `OWit.lean`, `OForest.lean`, `OFair.lean`, `OPreds.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `BigOp.lean` | new +81 |  | +73 −4 | Facts on big separating conjunctions that Iris-Lean does not state: `bigSepM_skolem` chooses the witnesses of an existential as one function, and `bigSepM_insert_acc_2` takes two entries out and puts them back changed. Cleanup: `bigSepM_restrict` and the lemmas on sets of obligations (`OblIds.bigSepS_insert`, `OblIds.bigSepS_erase`, `OblIds.bigSepS_union_2`, `OblIds.bigSepS_wand_intro`) moved here from the layers above. |
| `LaterPersistent.lean` | new +81 |  | +4 −3 | Not in the development, which has no later. In the ranges: two cases in which a later commutes with `∗` or `∃`, for the crash registry. |
| `RUpd.lean` | +30 −90 |  |  | Not in the development: the fancy update is the tower's. In the ranges: renames to Iris-Lean's suffixes. |
| `LaterCredits.lean` | +77 −122 |  | +1 −1 | Not in the development, which has no later credits. In the ranges: renames, and Iris-Lean's credits over Lantana's update. |
| `FUpd.lean` | +51 −98 |  | +2 −2 | The fancy update `\|={E₁,E₂}=> P` of the tower at the class `InvGS GF`, the interpretation of the application labels; world satisfaction ranges over every name. In the ranges: renames, and Iris-Lean's credit classes in place of three lemmas on credits. |
| `GhostMapP.lean` | moved +47 −47 |  | +0 −2 | Moved from `Lantana/Examples/`. Ghost maps with values in any universe. `ghostMapP_auth` and `ghostMapP_elem` are renamed `ghostMapPAuth` and `ghostMapPElem`, with their lemmas. |
| `LockLevel.lean` | moved +10 −12 |  | +1 −1 | Moved from `Lantana/Examples/`. The ghost state of the levels of the ticket locks. Two renames: `lockLevelLb_of_lockLevel`, `lockLevel_lockLevelLb_valid`. |
| `MonoListP.lean` | +63 −63 |  |  | Renames: `MonoListGP` to `MonoListPG`, and `auth_own`, `lb_own`, `idx_own` with their lemmas to `authOwn`, `lbOwn`, `idxOwn`. Two lemmas keep the old words, as in Iris-Lean: `idx_agree` and `auth_idx_lookup`. |
| `Invariants.lean` | +76 −113 |  | +16 −16 | `inv N P` at the rank found by `HasRank P r`, its handle at `Rank.succ r`; Iris-Lean's rules without the later (`inv_alloc`, `inv_acc`, `inv_open_fupd`); the handle does not fit at the rank of its body (`not_fits_inv`, `floor_inv`). In the ranges: renames to Iris-Lean's suffixes, and Rocq annotations removed. |
| `Obligation.lean` | +90 −345 |  | +2 −2 | Twenty-eight declarations move out: the pointwise relations with their lemmas, and the fresh key, to `Prelude/NatMap.lean`, and `option_rel_inv` to `Prelude/List.lean` as `Option.Rel.inv`. `Obl` and `Obls` are renamed `Obligation` and `Obligations`, and their relations are capitalised (`Progress`, `Discharge`, `Step`, `Keep`, `CondOwner`, `Alloc`, `CondStep`, `CondProgress`). New: the `LE` instances of both. |
| `Satisfiable.lean` | +39 −68 |  | +7 −6 | Not in the development: the world satisfaction is the tower's. In the ranges: eight renames and one new law. |
| `CInvariants.lean` | new +266 |  | +5 −5 | Cancelable invariants: `cinv N γ P` is `inv N (P ∨ own γ 1)`. It is Iris-Lean's `CInvariants` instantiated again over Lantana's `inv`. Check: the statements are the original's without the later. |
| `InvHeap.lean` | +26 −60 |  | +5 −5 | Renames: `invHeapPreS` to `InvHeapGpreS`, `invHeapGS` to `InvHeapGS`. Rocq annotations removed. |
| `Model/MapBigOp.lean` | +25 −22 |  | +4 −35 | Two lemmas carry a big separating conjunction over a map along a pointwise relation `MapForall2 R m₁ m₂` (`bigSepM_mapForall2`, `bigSepM_mapForall2_bupd`). Follows the rename of `mapForall2` to `MapForall2`. Cleanup: its four lemmas on the relation alone moved to `Prelude/NatMap.lean`. |
| `Model/ModelHistory.lean` | +84 −134 |  | +1 −0 | The model history: an append-only list of events `(n, Ω)` with persistent snapshots `eventObl`. `eventLe` is renamed `EventLe`. Three lemmas on lists moved to `Prelude/List.lean`. |
| `Witness.lean` | +60 −85 |  | +5 −5 | The steps and relations of witnesses are capitalised (`Progress`, `Step`, `CondStep`, `Mono`), and `ndLe` is renamed `NoDischargeLe`. |
| `ModelRel.lean` | +117 −133 |  | +8 −8 | The round relations get full names: `ndf` and `lef` become `NoDischarge` and `StayOrStep`; `owitRel` and `owitInv` become `OWitRel` and `OWitInv`. Twenty-seven declarations renamed. |
| `Forest.lean` | +198 −267 |  | +2 −1 | The pure forest. Four renames (`Live`, `ChownRel`, `owned_insert_delete`, `noDischarge`) and one deletion, the unused `owned_prog`; the other changed lines follow the names of the files above. |
| `Model/OSat.lean` | +186 −305 |  | +13 −27 | The ghost state of obligations and the invariant `osat Ω`: for each obligation a bound, a state and a bank of fuel. Renames of `*_mon` to `*_mono`. Rocq annotations removed. Cleanup: the explanation of the header is now `docs/model.md`, §8. |
| `Model/OForest.lean` | +809 −494 |  | +17 −1 | The forest invariant is now `oforest Ω tc crashed`. New: the bill of each thread as ghost state (`bill`, `billAuth`, `parBill`, `BillMap`) and the nodes of crashed threads (`node`, `crashedInv`). `forestPiece` and `forestNode`, with their stepped and moved forms, are renamed `OForest.oblPiece` and `OForest.oblNode` (`oblPieceStepped`, `oblNodeStepped`, `oblNodeMoved`). Cleanup: `OForest.oblPiece_of_fuel` moved here from `OPreds.lean`. Read in full. |
| `Model/OInv.lean` | +14 −30 |  | +1 −0 | `oinv N k q P R`, an invariant that holds `P` while the obligation `k` is assigned and `R` once it is discharged. Rocq annotations removed and names followed. No declaration is added or removed. |
| `Model/OWit.lean` | +81 −120 |  | +5 −8 | The ghost state of witnesses and the invariant `owit W`: a bound and bounded credits for each witness. Renames of `*_mon` to `*_mono`. Rocq annotations removed. |
| `FairWitness.lean` | new +162 |  | +21 −3 | The pure part of fairness witnesses. A witness waits with a natural bound above the counter of its assumption, or is granted. `Move` is a step, `Extends` a round that adds witnesses, and `FairInvLb` the lower bound that adequacy keeps. Cleanup: `FairWitnesses.Extends.delete` moved here from `Model/OFair.lean`. |
| `Model/OPredsBase.lean` | +121 −128 |  | +2 −1 | The predicates of obligations and witnesses that do not involve the forest (`oblAssigned`, `oblFuel`, `witCred`, `witFuels`). Two new lemmas, `collectFuels_insert` and `collectFuels_decr`, are factored out of the proofs of `witFuels_add` and `witFuels_decr` so that `OFair.lean` can use them; the other changed lines follow renames. |
| `Model/OFair.lean` | new +803 |  | +9 −20 | The ghost state of fairness witnesses. The grants of every assumption are counted: `counts` and `count` are the user's half of the exact counts, `granted` a lower bound. A witness records the count at its allocation and its bound. The invariant is `ofair FW`. Check: the credits of fairness witnesses live in the cameras of `OWit`, under a name map of their own whose keys are typed `OblId`. Read in full, with `docs/fairness.md`. Cleanup: its private `extends_delete` moved to `FairWitness.lean` as `FairWitnesses.Extends.delete`. |
| `Model/MUpd.lean` | +365 −258 |  | +11 −3 | `ModelGS Idx` indexes the fairness assumptions, and `modelInterp` takes the fairness witnesses and the crash map. `mupd n` no longer fixes the thread count, and a round may add fairness witnesses. `mprog` moves the counters of the assumptions, and `mphys` ends with a model update and the crash round `mcrash`. New: `mprog_run`, `mphys_run`. Cleanup: `Model.mupd_mono` is public. Read in full. |
| `Model/OPreds.lean` | +533 −303 |  | +16 −73 | The forest operations as model updates, behind the rules of section 9. New: `thActive`, the updates of the bill (`bill_kids_subset_mupd`, `bill_resync_mupd`, `bill_erase_discharged_mupd`), the rank of a forest (`kids_rank_mupd`), the allocation of a fairness witness (`fair_alloc_mupd`), and the rounds of a step with crashes and forks. `mprog_step_kids` takes the thread's bill instead of its children, and the cleanup names it `mprog_step_bill`. Read in full. |
| `Model.lean` | +8 −5 |  |  | Aggregator, with the overview of the model's modules. |
| `Lantana/BaseLogic.lean` | +5 −0 |  |  | Aggregator: imports the five new or moved modules. |

## 9. `ProgramLogic`

Read `docs/program-logic.md` first.

On `agent/machine` the layer takes Iris-Lean's language classes in place of its own copies. It adds
crashed threads, steps that emit events, and fairness assumptions that a language declares, and it
gains the lifting lemmas in several shapes. `agent/fuel-study` adds four lifting lemmas with a model
update in front of the step, in `Lifting.lean` and `OwnedActions.lean`. The layer also has
`Coind.lean` (the tactic `lwp_coind`), `Interface.lean` (the judgment against an interface `lwpI`
and linking) and `Call.lean` (the specification of an operation `lwp.CallSpec`); see
`docs/program-logic.md`, §2.

Judgment: `OblForest.lean` is the interface that every program proof uses, so read each new
statement there. `WeakestPre.lean` holds the definition of the logic.

Tests: `LantanaTest/Notation.lean`, `OblForestRules.lean`, `FairRules.lean`, `WeakestPre.lean`,
`Coind.lean`, `Registry.lean`, `OwnedActions.lean`, `LiftingShapes.lean`, `Custody.lean`,
`Interface.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `EctxLanguage.lean` | deleted −329 |  |  | Lantana's copy of the languages with evaluation contexts; Iris-Lean's `EctxLanguage` replaces it. |
| `EctxiLanguage.lean` | deleted −168 |  |  | Lantana's copy of the languages with context items; Iris-Lean's `EctxItemLanguage` replaces it. |
| `Trace.lean` | deleted −160 |  |  | Thread pools, traces with the scheduled thread at each position, and behaviors. `Temporal/Trace.lean`, `Temporal/ThreadSystem.lean` and `Configuration.lean` replace it. |
| `Language.lean` | +65 −256 |  |  | Only Lantana's additions to Iris-Lean's language interface: the class `Crash` of the crashed threads of a language, `Stuckness.MaybeReducible`, instances for evaluation contexts and `EctxItemLanguage.fill_ctx_step_inj`. Of the thirty-three declarations on `main`, `maybeReducible` and `instComp` survive as `Stuckness.MaybeReducible` and `Language.Context.comp`; the other thirty-one give way to Iris-Lean's. Check `Crash`: it is what a language adds. |
| `Notation.lean` | +8 −9 |  | +1 −0 | The Rocq annotations are removed and two lines are wrapped. |
| `Configuration.lean` | new +392 |  | +36 −6 | `Cfg`, the step of a thread `ThreadStep` and the trace step `TraceStep`, indexed by the events they emit. `EventCfg` is a position of a run and `Trace.events` the events so far. Crashed and active threads, the thread-system instances, `Cfg.active_convex`, and fair scheduling as weak fairness (`Cfg.sched_strongFair_iff_weakFair`). Check `Cfg.Active` and `TraceStep`: a stuck thread counts as active and its step is a stutter, while a crashed thread is inactive; fair scheduling reads both. Cleanup: `Cfg.crashed_iff_mem_getElem?` and `Cfg.crashed_set_eq` moved here from ToyMach, stated for any language. |
| `Fairness.lean` | new +107 |  |  | `Fairness.Assumptions Idx Expr State`: the fairness assumptions that a language declares, with one law, `stutter_ungranted`: a stutter grants nothing. `hold` is their conjunction and `counters` their counters along a run; `move` and `Ungranted` describe a step. `NeverGranted i e₁` says that no step of thread `i` from `e₁` is a granted attempt. |
| `HistoryInterp.lean` | +151 −99 |  | +2 −3 | The history of configurations as ghost state, the class `StateInterp` and the history interpretation `historyInterp`. Each entry `HistEntry` now holds the events of the step into it, and `histEvents` collects the events of a history. New: the snapshot of a prefix, `histLb`. The state interpretation of a language receives the events so far. |
| `TemporalRegistry.lean` | +58 −102 |  | +1 −0 | The registry takes the event type: `RegGpreS`, `RegGS`, `regEntries` and `reg_register` gain `Event`. An entry `RegEntry` holds the rank of its content and its trace properties over runs with events (`docs/trace-without-step-indexing.md`, §2), and the base `regBase` is a prefix of the registry owned in fractions. Renames: `regWf` to `RegWf`, `regRegister` to `reg_register`. Rocq annotations removed. |
| `TemporalClass.lean` | +25 −27 |  | +1 −2 | Follows `ModelGS Idx` and the history with events. No declaration is added or removed. |
| `OblForest.lean` | +779 −374 |  | +22 −15 | The sealed interface of the model. Ninety-three declaration names are new. Among them: `Th.active`, the bill `Th.carriers` (`Par.bill` for a parent), the counted grants `Fair.count`, `Fair.counts`, `Fair.granted`, the fairness witnesses `Fair.wit`, `Fair.cred`, `Fair.fuels`, and `Th.nodes`. `step_progress` now takes the counts of a step's grants. `parBelow` and `parLe` become `Par.below` and `Par.le`. Read the new statements. |
| `OblForestRules.lean` | +1051 −421 |  | +9 −51 | The derived rules. New: the discharge of a whole forest `Obl.discharge_forest`, `Fair.countsOn` and the rules of fairness witnesses, the step rules with counts and for crashed threads (`mprog_step_fair`, `mprog_step_crashed`, `mphys_step_crash`), and the rules of `Th.nodes`. About forty names changed (`Obl.fuel_mult` to `Obl.fuel_mul`, `mupd_idemp` to `mupd_idem`). Cleanup: `Obl.fuels_singleton_insert` moved here from `Budget/Core/Fund.lean`. |
| `WeakestPre.lean` | +226 −269 |  |  | `lWP⟨r, g⟩` is generalized parameterized coinduction over `lwp.pre`, whose step is `lwp.step`, up to a closure (bind, weakening, model updates, custody of the state interpretation): `r` is usable at once (`lwp_base`), `g` after a step (`lwp_step_intro`), and loops are proved by `lwp_coind`; the plain `lWP` is the greatest fixed point of `lwp.pre` (`lwp_unfold`). In the ranges, `lwp.step` changes: its progress round takes the move of the step under the declared fairness assumptions and the crashed threads, its base model update loses the thread count, and its history entry holds the step's events; `lwpStep` becomes `lwp.step`. New: the custody of the state interpretation, `lwp_stateInterp_mupd` and `lwp_stateInterp_mupd_gen`. Check `lwp.step`: it defines the logic. |
| `Lifting.lean` | +766 −196 | +155 −29 |  | `agent/machine`: `lwp_lift_step_gen` takes the counts of the assumptions that a step grants. Forms for steps that grant nothing, for crashed threads (`lwp_lift_step_crashed`, `lwp_lift_step_or_crashed`), over the state interpretation (`_si`, `_si_late`) and in the shape of Iris's `wp_lift_step` (`_fupd`, here without the later). `KeepsCrashed`, defined here, says that every step keeps the crash statuses; the forms without `_gen`, other than the stuck and the pure ones, take it. `agent/fuel-study`: three forms `_mupd` with a base model update in front of the step; the forms without the suffix are now their corollaries. |
| `EctxLifting.lean` | +100 −87 |  | +4 −2 | The lifting lemmas with base steps and base reducibility, for an Iris-Lean `EctxLanguage`. Restated after `Lifting.lean`. |
| `OwnedActions.lean` | new +423 | +50 −11 | +9 −16 | `Fairness.OwnedActions`: actions that a language declares as data, each owned by a thread. `toAssumptions` gives the declared assumptions; `hold_of_strongFair` and `hold_iff_strongFair` relate them to strong fairness. The owned lifting lemmas rest on `grantsOnly_move`. `agent/fuel-study` adds `lwp_lift_step_or_crashed_fupd_owned_mupd` and derives `lwp_lift_step_or_crashed_fupd_owned` from it. Check the laws `ownGrant` and `grant_changes`: a language proves them of its actions. |
| `Lantana/ProgramLogic.lean` | +3 −3 |  |  | Aggregator: three imports removed, three added. |

## 10. `Trace`

All changes but the cleanup's are on `agent/machine`. Read `docs/adequacy.md` first, then
`docs/crash-registry.md`; `docs/trace-without-step-indexing.md` gives the design of records,
guarantees and the registry over ranks.

The generic part of the layer moved to `Lantana/Temporal`. What stays is adapted to runs with
events, crashed threads and declared fairness assumptions. The crash registry is new: four files of
about 1,850 lines. Guarantees conclude trace properties, so the layer has no trace specification:
the five rows of the files on step-indexed trace predicates, trace specifications and until chains
say "not in the development". The layer also has `GuaranteeAtInfer.lean`, the inference of
guarantees at a rank (`GuarOfAt`, `IntoGuarAt`; `docs/port-without-step-indexing.md`, §4).

Judgment: read the statements of `Adequacy/Temporal.lean` and `Adequacy/Safety.lean`, the new rules
of `TemporalFormulaRules.lean`, and `CrashRegistry/` in full. Skim the files whose remark reports
renames.

Tests: `LantanaTest/TrProp.lean`, `ModelAlloc.lean`, `Guarantee.lean`, `GuaranteeInfer.lean`,
`GuaranteeAtInfer.lean`, `GuaranteeSaved.lean`, `TemporalFormula.lean`, `TraceCore.lean`, `TraceRules.lean`,
`TraceRun.lean`, `StatementForms.lean`, and the end-to-end tests `Events/`, `Crash/`, `CrashRegistry/` and
`CrashGroup/`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `TraceProp.lean` | deleted −131 |  |  | Trace properties over Lantana's configurations. `Temporal/Trace.lean` holds the generic form and `StateAtom.lean` the atoms. |
| `TracePropRules.lean` | deleted −336 |  |  | `Temporal/TracePropRules.lean` holds the rules, for any type of configurations. |
| `FairScheduling.lean` | deleted −157 |  |  | `Temporal/Fairness/Scheduling.lean` and `Temporal/Fairness/FairLabel.lean` replace it. |
| `StateAtom.lean` | new +63 |  | +1 −6 | The atoms of Lantana's trace properties: `TrProp.stateEvents`, a predicate on the state, the events so far and the thread pool, and its case `TrProp.state`, which ignores the events. |
| `TrIProp.lean` | +55 −67 |  | +4 −5 | Not in the development. In the ranges: two renames, and the generic traces followed. |
| `Adequacy/Alloc.lean` | +27 −30 |  | +1 −1 | `adequacy_alloc_names` now takes the crashed threads and the first events. It hands out each initial thread's bill, its running handle and children only if it is not crashed, and the counts of all fairness assumptions at `0`. No declaration is added or removed. |
| `Adequacy/Step.lean` | +120 −123 |  | +7 −8 | Six renames: `oblsDrop` to `ObligationsDrop`, `oblsThreadActive` to `ObligationsThreadActive`, and their lemmas. The lemmas now take a schedule and its counters (`schedCounters`) instead of a labelled trace. `modelInterp_obligationsThreadActive` rules out a crashed owner through the model (`Th.crashed_modelInterp_not_owner`). |
| `TrSpec.lean` | +146 −193 |  | +3 −4 | Not in the development: guarantees conclude trace properties (`Temporal/Trace.lean`), whose atoms are in `StateAtom.lean`. In the ranges: renames, and the atom of the state and the events. |
| `TrSpecFixpoint.lean` | +187 −240 |  |  | Not in the development. In the ranges: ten renames to Iris-Lean's suffixes. |
| `Guarantee.lean` | +285 −208 |  | +4 −3 | The guarantee at a rank `guarAt` (`P ⊨ₜ[s] G`) and `guar` at the rank found for its proposition, `HistTrace`, which relates a history with events to a run, the one-step property `sysStep` at a rank, the records `record` and their floors `recordAt`, and the classes of state facts `StateFact` and `StateEventsFact`. In the ranges: `Guar` and `histTrace` are renamed `guar` and `HistTrace`, and the one-step property ranges over a schedule, its counters, the counters of the declared assumptions and the fairness witnesses. |
| `Adequacy/RunStep.lean` | +231 −209 |  | +7 −8 | `run_step` simulates one step of a fair behavior with events, with the fairness witnesses above the counters of the declared assumptions; the named thread steps whether it is crashed or not. `TraceState.notStuck`, which asked it of the scheduled thread, becomes `Cfg.NotStuck`, which asks it of every thread of the pool. Read the statement. |
| `GuaranteeRules.lean` | +239 −160 |  | +6 −4 | New rules: `guar_false`, `histLb_record`, the atoms of the state and the events and their facts (`guar_stateEvents`, `guar_stateEventsFact`), and implications with an atom as antecedent (`guar_imp_state`, `guar_imp_stateEvents`). Renames: `_all`, `_ex` to `_forall`, `_exists`, `guar_state_fact` to `guar_stateFact`. |
| `TemporalFormula.lean` | +111 −164 |  |  | Follows the registry and the model; in the ranges no declaration is added or removed. The file has the full temporal layer `regStateFull` and the class `TemporalRegister` of the layers that register (`docs/port-without-step-indexing.md`, §3). |
| `TemporalFormulaRun.lean` | +191 −180 |  | +14 −13 | Eleven renames to snake case: `regCheck` to `reg_check`, `alwaysRun` to `always_run`, `untilRun` to `until_run`. The run lemmas follow the new one-step property: they take the schedule, the counters of the declared assumptions and the fairness witnesses. |
| `UntilChain.lean` | +52 −78 |  | +39 −39 | Not in the development. In the ranges: three renames, and the cleanup spelled the abbreviation out in every name of the file. |
| `Adequacy/Temporal.lean` | +169 −102 |  | +9 −16 | Theorem 1, `lwp_adequacy_temporal`, over runs with events and under the declared fairness assumptions; its hypothesis asks the judgments and a resource `P : IPropAt GF s` with `P ⊨ₜ G`, and `lwp_adequacy_temporal_at` takes the rank `s` of `P ⊨ₜ[s] G` instead. New: `lwp_adequacy_temporal_si_late`, which asks for the state interpretation after it hands out the initial pieces. Read the statements. |
| `TemporalFormulaRules.lean` | +797 −237 |  | +10 −18 | Thirty-five new rules, most in three forms (`untilIGuar`, `untilI`, `finallyI`). Access to an assigned until and the record of a discharged one. Discharge with the invariant open, for one until, a set and a forest (`untilIGuar_discharge_opened_forest`). An until taken apart into its share and its persistent part (`untilIGuar_split`, `untilIGuarPers_*`); the crash registry stands on this group. |
| `Adequacy/Safety.lean` | +333 −103 |  | +18 −23 | Safety with crashed threads: no thread is ever stuck, and a terminated initial thread satisfies its postcondition (`Cfg.IfTermVal`). New: `lwp_adequacy_temporal_safety`, `lwp_adequacy_temporal_notStuck`, and a form `_si_late` of each theorem. |
| `CrashRegistry/Basic.lean` | new +1143 |  | +12 −46 | The registry: one always formula for each group of threads that one step can crash together. `Spec` and `Readings`, allocation, registration, opening, and the guarantee. The largest new file of the layer; read with `docs/crash-registry.md`. |
| `GuaranteeInfer.lean` | +172 −208 |  | +3 −3 | Guarantees are inferred at a rank in the development (`GuarOfAt`, `IntoGuarAt`; `docs/port-without-step-indexing.md`, §4). In the ranges: renames of the inference instances and of the examples (`ex_*` to `example_*`), and an instance for the facts of the state and the events. |
| `TrSpecModel.lean` | +38 −38 |  | +6 −6 | Not in the development. In the ranges: one rename, and `ModelGS Idx` followed. |
| `CrashRegistry/Crash.lean` | new +270 |  | +12 −30 | The crash of a group. The killer holds `members γ js`. `crash_acc` takes the nodes and the promises' shares out of the opened registry, and `crash` discharges the whole forest in one model update. `crash_open`, `crash_close` and `crash_close_si` are the shapes around a step. |
| `CrashRegistry/Operations.lean` | new +431 |  | +7 −13 | The members' operations on an opened registry: `promise_create`, `promise_create_true`, `promise_discharge`, `promise_discharge_drop`, `promise_discharge_mupd`, `promise_acc`, `promise_move`, `member_add`, `member_end`. |
| `CrashRegistry/Traces.lean` | new +56 |  | +5 −4 | Response properties from a group's reading, with no ghost state in the statement: `eventually_of_spec` at one position and `leadsTo_of_groups` across the groups of a run. Items 4 and 5 of the ToyMach theorem come from these. |
| `GuaranteeRec.lean` | +70 −98 |  |  | Follows renames. No declaration is added or removed. |
| `GuaranteeSaved.lean` | +26 −34 |  |  | Now over ranked saved propositions, for a world with saved labels: `savedGuar k P G` is one rank above `P`, `savedGuar_alloc` is a fancy update, `savedGuar_agree` concludes an equation, and `requestMapInv s γm G` takes the rank bound `s` of its formulas. In the ranges: renames. |
| `CrashRegistry.lean` | new +10 |  |  | Aggregator of the crash registry. |
| `Lantana/Trace.lean` | +2 −3 |  |  | Aggregator: three imports removed; `StateAtom` and `CrashRegistry` added. |

## 11. `HeapLang`: the language and its logic

All changes but the cleanup's are on `agent/machine`. See `docs/program-logic.md`, §4 and §5, and
`docs/fairness.md`.

The language keeps its behavior: labels and `chooseNat`, no events, no crashed thread. It becomes an
instance of Iris-Lean's `EctxItemLanguage`, and a program may declare which `chooseNat` is fair.

Tests: `LantanaTest/HeapLang/Language.lean`, `Laws.lean`, `FairnessDecl.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Syntax.lean` | +28 −119 |  | +4 −6 | Renames: `loc_add_*` to `Loc.add_*`, and the constructors `Exp.unop`, `Exp.binop` to `Exp.unOp`, `Exp.binOp`, which Iris-Lean spells `unop`, `binop`. Rocq annotations removed. |
| `Notation.lean` | +31 −28 |  |  | Renames: `unexpBinop`, `unexpUnop` to `unexpBinOp`, `unexpUnOp`. |
| `Semantics.lean` | +34 −79 |  |  | The state predicates are capitalised: `PointsToSat`, `ThreadExprSat`, `FreedSat`. Rocq annotations removed. |
| `Instances.lean` | +70 −108 |  | +3 −3 | HeapLang as an Iris-Lean `EctxItemLanguage`, with no events (`events_eq_nil`) and no crashed thread (`instCrash`, `not_crashed`). The lemmas on the values of base steps are renamed. |
| `Fairness.lean` | new +141 |  | +2 −2 | `FairChoices Idx`: the fair choices that a program declares, each a thread's `chooseNat` granted by some results. `toAssumptions` derives the declared assumptions, and `hold_iff_strongFair` relates them to strong fairness. `MovesAt` gives the moves of a `chooseNat` step. |
| `PrimitiveLaws.lean` | +290 −240 |  |  | The primitive laws under the program's fair choices. `lwp_heap_step` now excludes `chooseNat`, and `lwp_chooseNat` holds only for a thread with no declared fair choice. New: `lwp_chooseNat_gen`, `lwp_chooseNat_fair`, `lwp_chooseNat_count`, and `lwp_heap_step_of_ungranted` for the steps that grant nothing. Four helpers are gone. |
| `ProofMode.lean` | +87 −163 |  |  | The step tactics find the fuel on the bill: `findKidsFuel` becomes `findBillFuel`. Three helper lemmas are gone. |
| `TemporalLaws.lean` | +24 −30 |  | +1 −0 | One rename, `state_pointsToSat_freedSat`. |
| `Lantana/HeapLang.lean` | +8 −5 |  | +2 −2 | Aggregator, with the overview of the directory. It imports `Fairness`. |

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

`Coin.lean` is the only new example.

Judgment: read `Coin.lean` and one client, for instance `FlagClient.lean`, in full. For the others,
compare the statements of the end-to-end theorems before and after.

A task of the handoff is stored in an invariant as the floor of its judgment at the task rank
`rt` (`Handoff`, `HandoffClient`). The task queue stores a task as the floor of its judgment in a
family `X` (`Task.lean`, which the ranges do not have, and `TaskQueue.lean`), and its tasks are
client code against the interface of its `putTask`; the reentrant client, in
`TaskQueueClient.lean` and `TaskQueueFlagStableClient.lean`, puts its successor into the queue
that stores it and is client code by coinduction (`docs/port-without-step-indexing.md`, §4). The
ticket lock also has an interface, with two clients proved against it
(`TicketLock2Iface.lean`, `TicketLock2IfaceClient.lean`, `TicketLock2IfaceContended.lean`, which
the ranges do not have).

Check: a trace property that end-to-end theorems conclude is weaker than its docstring says,
`TicketLock2Client.clientSpec`. It is inherited from `main`; the row of its file says why.

Tests: `LantanaTest/HeapLang/Examples*.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana/Examples.lean` | deleted −31 |  |  | The aggregator; `Lantana/HeapLang/Examples.lean` replaces it. |
| `Lantana/Examples/World.lean` | deleted −188 |  |  | Deleted here; it continues as `World.lean` below (34% of the lines are the same). |
| `Lantana/Examples/NonstrictMove.lean` | deleted −205 |  |  | Deleted here; it continues as `NonstrictMove.lean` below (41%). |
| `Lantana/Examples/TicketLock2Client.lean` | deleted −372 |  |  | Deleted here; it continues as `TicketLock2Client.lean` below (49%). |
| `ExtendedInt.lean` | moved +20 −33 |  | +1 −3 | Integers extended with `±∞` and the comparison `lt`. One rename, `LtRel`. |
| `Flag.lean` | moved +115 −137 |  | +5 −5 | The flag: `0` until it is set to `1`, with `wait` fair by induction on the witness layer. Namespaces renamed; `flagTrSpec_impl` becomes `flagTrSpec_external_subset`. |
| `Lib.lean` | moved +39 −50 |  | +2 −2 | Lemmas shared by the examples, and HeapLang's ghost state for the adequacy corollaries: `HeapStateGpreS`, `heapState_init`, and `HeapStateGS.ofNames`, now declared in `Lantana.HeapLang` through `_root_`. `init_threads` is new; `oblFuels_subset` and `bigSepS_insert_oids` are gone. |
| `FlagStable.lean` | moved +112 −141 |  | +4 −4 | The flag whose set state is an invariant of its own, so that the guarantee says it stays `1`. Namespaces renamed. |
| `Handoff.lean` | moved +103 −106 |  | +6 −10 | A handoff cell with a higher-order specification of tasks, stored in its invariant as the floors of their judgments at the task rank `rt` (`floor rt (taskAt ℓt μ f a K)`). Namespaces renamed; `guar_exHandoff` becomes `guar_exists_isHandoff`. |
| `Nondet.lean` | moved +69 −71 |  | +3 −7 | Waits nested to a depth chosen by `chooseNat`, whose caller's fuel is at layer `ω`. No declaration is added or removed. |
| `TicketLock.lean` | moved +356 −408 |  | +10 −12 | The ticket lock that can be deleted (§7.1 of the paper), about 2,000 lines. Eleven renames of namespaces and lemmas; the other changed lines follow the interface. |
| `TicketLock2.lean` | moved +162 −210 |  | +4 −8 | The starvation-free ticket lock. Six renames; `fairLockSf` becomes `fairLockStarvationFree`. |
| `Queue.lean` | moved +232 −254 |  | +2 −4 | The queue protected by a ticket lock (§7.2). Three renames. |
| `TicketLockMono.lean` | moved +251 −319 |  | +2 −4 | The ticket lock whose guarantee records that `next` never decreases. Six renames. |
| `TaskQueue.lean` | moved +142 −148 |  | +5 −12 | The task queue with a forked worker (§7.3). It stores each task as the floor of its judgment in a family `X` (`isTaskQueueOf r X ql γ ℓ`); its tasks are client code against the interface of `putTask` (`putCall`, `taskQ`), and `taskQ_link` runs them with the queue's handle. In the ranges: `taskQueue_release_progress` becomes `release_progress`, and the helper `oblFuels_empty` is gone. |
| `World.lean` | new +210 |  | +1 −1 | The closed world of the adequacy corollaries, now `ExFairGF Idx` at the index type of the declared assumptions (`ExGF` at `Empty`), with slots for the bill map and the fairness witnesses. |
| `CertDischarge.lean` | moved +111 −113 |  | +1 −1 | A test of the adequacy proof: a commitment discharged in the pre-step modality of a store. The end-to-end theorems are renamed. |
| `FlagClient.lean` | moved +147 −142 |  | +10 −10 | One thread sets the flag and another waits for it. The reference client: `pre`, `init`, `adequacy`, `safety_of`, `safety_adequacy`, `liveness_safety`. |
| `FlagFork.lean` | moved +115 −110 |  | +5 −5 | The program `main` of §2 of the paper: a flag set by a forked thread. Three renames. |
| `HandoffClient.lean` | moved +149 −143 |  | +6 −10 | The program `handoffMain` of §5.2. The end-to-end theorems are renamed. |
| `NonstrictMove.lean` | new +216 |  | +4 −4 | A move below an obligation of the same layer is unsound: a loop that never pays, and its refutation. `N`, `nonstrictMove_unsound` and `nonstrictMove_absurd` become `nonstrictN`, `unsound` and `absurd`, and `loopRun_traceStep` is new, as in `Paradox`. |
| `Paradox.lean` | moved +183 −204 |  | +12 −11 | The no-fuel rule `LwpNoLc`, a pure step that pays no fuel, and two loops `rec loop _ := loop ()`. No theorem assumes the rule: thread `0`'s loop by the rule would need the coinduction hypothesis after a step whose continuation is a plain `lWP`. The schedule `sched` is gone and `loopRun_traceStep` is new, since a run carries no thread label. |
| `TaskQueueClient.lean` | moved +189 −184 |  | +6 −9 | The reentrant task of §7.3: client code against the queue's `putTask` at every argument, by coinduction (`decrReentrant_taskQ`). In the ranges: the end-to-end theorems are renamed, and `taskQueueClient_init` becomes `init`. Check: `rQueue` asks release progress of some pair of locations `next`, `curr`. The pair `next = curr` satisfies it on every trace, because its premise `c < n` is then false. So the theorems say nothing about the queue's lock, though the docstring says they do. |
| `TicketLock2Client.lean` | new +377 |  | +2 −10 | A client that exports the starvation freedom of the lock through a commitment. `Nr`, `Nc` and `gMain_impl` are renamed; the end-to-end theorems keep their names `ticketLockClient_*`. Check: `clientSpec` asks starvation freedom of some pair of locations, and the pair `next = curr` satisfies it on every trace, because `c < t ≤ n` is then false. So the lock's starvation freedom is not in the statement. |
| `Coin.lean` | new +319 |  | +6 −6 | Thread `0`'s `chooseNat` is the program's one fair choice, granted when it returns `0`. `waitZero` flips until `0`, and the flag client whose writer waits for `0` twice is live under fair scheduling and the coin's strong fairness. It is the worked example of `docs/fairness.md`. |
| `FlagStableClient.lean` | moved +136 −132 |  | +10 −10 | `FlagClient` over the stable flag. One rename. |
| `HandoffFlagStableClient.lean` | moved +147 −141 |  | +4 −6 | `HandoffClient` over the stable flag. Its task registers the formula that the flag stays set, at the temporal layer of the thread that runs it, at task rank three. One rename. |
| `TaskQueueFlagStableClient.lean` | moved +177 −175 |  | +6 −7 | `TaskQueueClient` over the stable flag, at task rank three. Two renames. Its end-to-end theorems conclude the same `rQueue`; see the check on `TaskQueueClient.lean`. |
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

The files fall into four groups:

- the language and its runs, with no logic: `Lang.lean` to `SpecNoStuck.lean`;
- the ghost state and the rules: `Resources.lean` to `RulesAt.lean`;
- the proofs of the threads: `EraCut.lean` to `Programs.lean`;
- the theorem: `Safety.lean` and `Liveness.lean`.

Judgment: `Lang.lean`, `Spec.lean`, `SpecBytes.lean`, `SpecNoStuck.lean`, `Fairness.lean` and the
statement of `toy_theorem` say what is proved, so read them in full. The other files of the first
group are proofs about the runs.

Tests: `LantanaTest/ToyMach/`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lang.lean` | new +207 | +35 −12 | +7 −17 | The language: the expressions of the three kinds of thread, the state, the steps and their events, and the `Crash` instance. `agent/fuel-study`: each of eight labels holds one instruction followed by the jump to the next label, `stop` excepted, in the order of the old programs, and a hart's program starts with a jump. Check: `instCrash` counts the power thread as crashed in every state, so fair scheduling asks nothing of it. |
| `Prog.lean` | new +88 | +33 −1 | +1 −1 | `Prog.Below`: what is left of a program after an instruction that moves on; the order is well-founded. `agent/fuel-study` adds `DevProg.Below` for the device's two program points, and `below_or_of_devStep`. |
| `Step.lean` | new +351 |  | +7 −11 | The step of each kind of thread as an `iff` to rewrite with, a hart's step by instruction and the device's by arm, and what a step emits and forks. No thread is stuck: `MState.ViewOk` holds after a reset and every step keeps it, so every thread can step (`reducible_of_viewOk`). |
| `Shape.lean` | new +251 |  | +3 −2 | `Shape tp σ`: the pool is the power thread followed by the three threads of each generation powered on. It holds initially and every step keeps it. |
| `Spec.lean` | new +238 |  | +8 −15 | Items 2 to 4 of the theorem as trace properties, over the language and the trace definitions only: the events are well formed, eras of `powerOn`, bytes, `powerOff` with the bytes of each a prefix of `1, 2` (`eventsWellFormed`); `resvSafe`; `secHaltsLive`. Also the initial configuration `initState`, `initPool`. Read in full. |
| `Runs.lean` | new +204 |  | +12 −23 | Facts of the machine's behaviors that need no logic, stated with the trace operators. No step lowers the generation; a step from a live era keeps it live, or is the cut. |
| `SpecBytes.lean` | new +33 |  | +1 −2 | Item 5 as a trace property with no ghost state: whenever era `g` is live and has sent more than `n` bytes, eventually it has emitted more than `n` bytes or the power is off. |
| `BytesLive.lean` | new +115 |  | +5 −5 | Item 5 on a behavior, from the trace reading of the device's promises, by induction on the bytes not yet emitted. |
| `Crash.lean` | new +266 |  | +4 −33 | The crashed threads under the toy's `Crash` instance. A step of a hart or of the device keeps the statuses, the power thread is crashed wherever it is, and the cut crashes the three threads of the current generation. Cleanup: the lemmas on the crashed threads of a configuration moved to `ProgramLogic/Configuration.lean`. |
| `Fairness.lean` | new +421 |  | +14 −22 | The declared assumptions, three families of actions, each owned by a thread: a store becomes visible to a hart at a load, a hart at a store progresses, the device at its loop head takes its pop arm. Read the three actions: they are hypotheses of the theorem. |
| `SpecNoStuck.lean` | new +28 |  | +1 −1 | Item 1 as a trace property: always, no thread of the pool is stuck. It is stated apart because `Cfg.NotStuck` is defined in the adequacy layer. |
| `Resources.lean` | new +1158 | +479 −61 | +25 −80 | The ghost state and the state interpretation, with a ledger that holds an entry for each thread. `agent/fuel-study`: a hart's entry holds fuel at the rank of its program scaled by `hartUnit`, the count of `progress i`, which `ThOwns` leaves out of the weakest precondition, and a reserve that pays a blocked store (`hartFair`, `hartFair_refresh`). Also new: the unit `hartLarge`, and fuel at the rank of the program in the device's entry. Cleanup: `eraMirror_reset` moved here from `Programs.lean`, `ghostVar_halves_alloc` is public, and `mem_oblIds_insert` is deleted. |
| `BaseLemmas.lean` | new +770 | +287 −102 | +20 −70 | The weakest preconditions `wpHartAt`, `wpDevAt` and `wpPower`, and the base lemmas from the lifting lemmas. `agent/fuel-study`: `wpHartAt` holds every count but `progress i` (`ThOwns`). The entry's reserve pays a blocked store, `hartLarge` pays a jump or a halt, the entry pays the device's step to the pop arm and a large unit its other steps. New: `lwp_step_gen_mupd`, `wpHartAt_congr`, `hart_not_enabled`. |
| `EraRegistry.lean` | new +580 | +3 −4 | +32 −46 | Each era is a group of the crash registry, and the power thread is its killer. Three kinds of promise: `FlagStored`, `SecHalted`, and the device's standing promise `devPops m`. `agent/fuel-study`: three lines of one proof. Cleanup: the lemmas on `eraSpec` that were in `EraCut.lean` and `Harts.lean` are gathered here. |
| `Rules.lean` | new +384 |  | +8 −18 | One rule for each instruction of a hart and each program point of the device, at any counts and the empty bill. A rule that takes a fragment of the mirrors has a form `_acc` that opens invariants. |
| `World.lean` | new +350 |  | +15 −38 | The closed world `ToyGF` of 31 slots, the allocation `toyGS_alloc`, and `toy_adequacy`, the adequacy theorem at the toy. Cleanup: its private `ghostVar_alloc_halves` is deleted; it uses `ghostVar_halves_alloc` of `Resources.lean`. |
| `Invariants.lean` | new +400 |  | +6 −23 | The invariants of the safety properties: `sendInv` for each era, on what was sent and emitted; the always formula `resvAlways` on the reservation; and the global always formula `toyAlways`. Its reading `toySpec` is that the events are well formed and that the current era's formulas hold. |
| `RulesAt.lean` | new +809 | +245 −118 | +21 −49 | The rules at exact counts and a bill, for the proofs that wait. `agent/fuel-study`: the hart's rules take `hartLarge` where they took `ℵ`, and the device's rules a large unit where they took a unit. `wpHartAt_store_acc` replaces `wpHartAt_store_wit_acc`, since the ledger pays a blocked store, and `wpHartAt_wit_alloc` asks `ThOwns`. New: the fuel of a lap of boundaries (`lapFuels`, `lapMeasure`, `lapPackage`, `lapPackage_refill`, `lapPackage_fair_refill`). |
| `EraCut.lean` | new +168 |  | +13 −30 | The power cut on the era's registry: the cut crashes the era's three threads, and the registry hands the power thread what discharges their promises (`wpPower_cut_era`). Cleanup: `eraSpec_dead` moved to `EraRegistry.lean`. |
| `Wait.lean` | new +248 | +78 −60 | +3 −5 | The secondary's wait for the flag: each stale load gives a credit to a fairness witness of the visibility of store `1`. `agent/fuel-study`: the witness's package pays the three boundaries of the next lap, and `spin_exit` is the way from the exit to the halt. |
| `Device.lean` | new +280 | +32 −34 | +12 −36 | The device with its standing promise, discharged and made anew at every pop (`dev_spec_era`). `agent/fuel-study`: `deviceReserve` becomes a large unit and a package of large units. The large unit pays the loop head's first attempt, comes back when the device takes its pop arm, which the ledger pays, and then pays the pop. |
| `Harts.lean` | new +553 | +188 −166 | +20 −55 | `primary_spec` and `secondary_spec`, with their promises and the invariant on the flag. `agent/fuel-study`: the reserves `primaryReserve` and `secondaryReserve` pay the boundaries, and `wpHartAt_discharge` discharges a promise in front of an instruction. Cleanup: its three lemmas on `eraSpec` moved to `EraRegistry.lean`, and `wpHartAt_of_eraSpec_dead` is deleted. |
| `Programs.lean` | new +184 |  | +5 −15 | The power thread (`power_spec`), which runs the threads of each era with their promises, and the start `toy_start`, the premise of `toy_adequacy`. Cleanup: `eraMirror_reset` moved to `Resources.lean`. |
| `Safety.lean` | new +44 |  | +2 −2 | The two safety items on traces, from the reading of the global formula `toySpec`: the events are always well formed, and while the power is on the primary does not hold the reservation. |
| `Liveness.lean` | new +192 | +25 −13 | +15 −34 | Items 4 and 5 from the readings of the eras' groups, then `toy_theorem` with its five items, `toy_theorem_of_strongFair` and `toy_corollary`. `agent/fuel-study`: the corollary follows from the lemma `eventually_plain_of_live`. Read the statements. |
| `Lantana/ToyMach.lean` | new +52 |  | +4 −17 | Aggregator. Cleanup: the overview of the directory that its header held is now the table of `docs/toymach.md`, §11. |

## 14. `Budget/Core`

New on `agent/fuel-study`. Read `docs/budget.md`, §1 to §6, first; `docs/budget-questions.md` lists
what is open.

A specification asks one assertion, `Budget.unit G L d`, where it used to ask fuel of a measure that
the prover chose. The core is generic in the language, and `scripts/check-imports.sh` treats it as a
layer of its own. The first four files hold the definitions, their order lemmas, the tactics that
compare layers and depths, and `Cost.measure_le_unit`; `Fund.lean` and `Gas.lean` hold the rules.

Judgment: read `Fund.lean` and `Gas.lean` in full, about 540 lines together.

Test: `LantanaTest/Budget.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Layer.lean` |  | new +132 |  | The tactics `layer_lt` and `layer_le`, which prove the comparisons of layers that the rules ask: a hypothesis, numerals and `succ`, a numeral and `ω`, and chains through hypotheses. |
| `Measure.lean` |  | new +77 |  | The order of measures, `μ₁ < μ₂` and `μ₁ ≤ μ₂`, compared at every layer. The depths of functions and the sizes of code are compared with it. |
| `Depth.lean` |  | new +97 |  | The depth of a function is a measure above the depths of the functions it calls (`Depth.above`); the gas of its body is of a depth between them (`Depth.inner`). `Depth.unit` is the measure that a spec asks for each obligation of the bill. |
| `Cost.lean` |  | new +203 | +2 −2 | `Budget.Cost` describes what a piece of code needs: steps, calls, loops and waits. `Cost.measure` pays it. `Cost.measure_le_unit`: the unit of a depth pays every cost whose calls are of lower depths. Check this statement: the framework rests on it. |
| `Fund.lean` |  | new +347 | +4 −19 | `Budget.fund`, `Budget.unit`, `Budget.paid` and `Budget.seed`, with `Budget.pay` from a unit to a paid cost. A paid cost is spent by its parts (`paid_steps`, `paid_call`, `paid_seq`). The other rules: parts of a bill (`_subset`, `_union`, `_insert`), layers, waits (`_wait_ind`, `_fair_ind`), forks (`unit_fork`), seeds (`seed_unit`, `seed_paid`) and new obligations (`new_paid`). Cleanup: `Budget.fuels_insert` moved to `ProgramLogic/OblForestRules.lean` as `Obl.fuels_singleton_insert`, and the private `bigSepS_union_2` to `BaseLogic/BigOp.lean`. |
| `Gas.lean` |  | new +202 | +14 −10 | `Budget.gas G L d μ` holds a unit for each step of code of a size below `μ`; `Budget.clock` pays a pass of a loop for each step down a rank. Five rules `enter*` start a function, `gas_part` gives a carried obligation its own gas, and `gas_wait_ind` and `gas_fair_ind` run waits. |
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
| `Size.lean` |  | new +55 | +2 −1 | `Exp.size e` counts the nodes of `e` that are not values or variables. The gas tactics choose the sizes they record with it; no rule depends on it. |
| `ProofMode.lean` |  | new +468 | +15 −11 | `tac_gas_step` and the tactics `gas_step`, `gas_pures`, `gas_fuel`, `gas_unit`: a step, the fuel of a step rule or the unit of a call is taken from the gas of the thread's bill. An insertion or a union is paid by one gas for each part, and `S.erase k` or `S \ K` by the gases of `S`. |
| `Lantana/Budget/HeapLang.lean` |  | new +8 |  | Aggregator of the HeapLang part. |
| `Examples/ExtendedInt.lean` |  | new +45 |  | `lwp_lt` with a unit: `lt` has a depth and holds with funds of every layer. |
| `Examples/Flag.lean` |  | new +290 | +5 −1 | `init`, `set` and `wait` each have a depth. `wait` holds with funds of the layers above the flag's obligation, and a new flag carries one unit of fuel at its layer. The first port; start here. |
| `Examples/FlagStable.lean` |  | new +307 |  | The stable flag with units. The code is `Flag`'s, so the depths are `Flag.Budgeted`'s. |
| `Examples/Handoff.lean` |  | new +376 | +1 −1 | The handoff at a layer `ℓ`, for tasks of a depth `d`. A task asks a unit of the depth `d` at a layer below `ℓ`; inboxes and containers are obligations of the layer `ℓ` with one unit of fuel. The invariant is restated with this fuel. |
| `Examples/Nondet.lean` |  | new +272 |  | `nest x n` holds with funds at the layers from `2 n` up, and `nondet` at the layers from `ω` up. The obligation of a pass's flag pays the forked thread that sets it. |
| `Examples/TicketLock.lean` |  | new +1331 | +8 −2 | The four specifications of the lock that can be deleted. The next owner's unlock obligation holds one unit, so the lock invariant and `isFairLock` are restated. The loop of `acquire` is a clock on the tickets ahead, with a wait for each holder. The largest port, about 1,300 lines. |
| `Examples/TicketLock2.lean` |  | new +623 | +4 −2 | The starvation-free lock. `acquire` has its funds at a layer at or above `ℓ + ω` for a lock of the level `ℓ`, and runs the spin as a call at the layer of its ticket. |
| `Examples/Queue.lean` |  | new +898 | +14 −13 | The queue against `TicketLock.Budgeted`, with the lock at `lockLayer`. The invariant stores a paid cost of one step for each move of an element, and `dequeue` returns the new obligations with a seed and a cost that the caller chooses. |
| `Examples/TicketLockMono.lean` |  | new +1238 | +2 −7 | The lock with a monotone `next`. The invariant holds the holder's part of `TicketLock.Budgeted`, so it and `isFairLock` are restated; `acquire` is that of `TicketLock.Budgeted` with the mono cell. Cleanup: the four depths that abbreviated those of `TicketLock.Budgeted` are deleted, and the port opens the originals. |
| `Examples/TaskQueue.lean` |  | new +461 |  | The task queue against `Queue.Budgeted`, for tasks of a depth `d`, a parameter of the queue. It stores each task as the floor of its judgment in a family `X`, a unit of the depth `d` under the wand (`Task.Budgeted.taskAt`, in `Examples/Task.lean`, which the ranges do not have), and its tasks are client code against the interface of `putTask`. `worker_spec` renews the worker's inbox on each pass. |
| `Examples/CertDischarge.lean` |  | new +269 | +0 −1 | The main thread with a unit. Its two obligations are created with their seeds, so `mainRes` and `main_pre` name no measure. |
| `Examples/FlagClient.lean` |  | new +343 | +10 −11 | The writer has its funds at the layer `0` and the reader at `2`, and the flag's obligation is at `flagLayer`, which is `1`. The obligations are created with `Budget.seed`, so `clientRes` and `pre` name no measure. |
| `Examples/FlagFork.lean` |  | new +306 | +1 −1 | The main thread's funds are at a layer above the flag's. While it carries the flag's obligation, that obligation has its own gas (`Budget.gas_part`), from which the fork takes the unit of the new thread (`Budget.unit_fork`). |
| `Examples/HandoffClient.lean` |  | new +399 |  | The handoff at a layer `ℓh`, the flag at a layer above it, and the thread's funds above the flag. The inbox and the container have their own gas while the thread carries them. |
| `Examples/TaskQueueClient.lean` |  | new +514 | +1 −1 | The reentrant task with funds at `taskLayer`, between the queue's lock and the queue, client code against its queue's `putTask` by coinduction (`decrReentrant_taskQ`). The flag's obligation holds one paid move into the queue for each re-enqueue. |
| `Examples/TicketLock2Client.lean` |  | new +302 |  | The lock at the level `1`, and the main thread's funds at `1 + ω`. The unlock obligation has its own gas for the critical section. |
| `Examples/Coin.lean` |  | new +296 | +5 −5 | `waitZero` and the writer with units. The wait for the coin is `Budget.gas_fair_ind`: each pass has the gas of the body. The only port that waits on a fairness witness. |
| `Examples/FlagStableClient.lean` |  | new +345 | +8 −8 | `FlagClient.Budgeted` over the stable flag, with the same depths and layers. |
| `Examples/HandoffFlagStableClient.lean` |  | new +401 |  | `HandoffClient.Budgeted` over the stable flag; the proof of `main_spec` is its proof. |
| `Examples/TaskQueueFlagStableClient.lean` |  | new +503 |  | `TaskQueueClient.Budgeted` over the stable flag. The flag's obligation pays its moves into the queue with a paid cost of `n` steps. |
| `Examples.lean` |  | new +26 |  | Aggregator of the twenty ports, and of `Examples/Task.lean`. |

## 16. `Budget/ToyMach`

New on `agent/fuel-study`. Read `docs/budget.md`, §10; `docs/budget-machcsl.md` lists what each rule
would replace in MachCSL.

Each file restates the file of the same name in `Lantana/ToyMach` (section 13), in the namespace
`Budgeted`, except `Rules.lean`, which restates the rules of `RulesAt.lean` that ask raw fuel and
`bill_obl_new` of `BaseLemmas.lean`. A unit of a depth takes the place of the reserves, the packages
and the large units. `Liveness.lean` proves the theorem with the statements of the original.
`docs/budget.md`, §10 says which statements still name a measure.

Judgment: read `Rules.lean` in full, then compare `Harts.lean` and `Device.lean` with their
originals side by side.

Test: `LantanaTest/ToyMach/Budget.lean`.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Rules.lean` |  | new +189 | +2 −1 | `instr` is the cost of one instruction; a unit of any depth pays it (`instr_below`), and a paid instruction is a hart's large unit for each obligation (`paid_instr`). `rank` ranks a label by its place in its block. A boundary takes one instruction from the gas of the block (`wpHartAt_jump_gas`, by the tactic `gas_jump`) or one that is paid (`wpHartAt_jump_paid`). The device's rules take a paid `.large`, and `bill_obl_new_paid` makes an obligation with a cost. |
| `EraRegistry.lean` |  | new +136 |  | `eraPromise γr g j k t d`: what a thread holds of its promise, with a unit of the depth `d` at the promise's layer in place of a reserve. `eraPromise_create`, `eraRegistry_start`, and the power-on `wpPower_on_era` with depths in place of measures. |
| `Wait.lean` |  | new +154 | +3 −5 | The secondary's waits with `Budget.unit` in place of packages and large units. A unit pays the boundary in front of the first load and a wait on a fairness witness of `visible i 1`. |
| `Device.lean` |  | new +234 | +5 −7 | The device with a unit in place of the reserve and the package. `dev_top_wit` is the wait at the loop head, paid by `.wait .large`. `dev_loop` pays each round from the promise's unit of the depth `deviceDepth`, and makes the next promise with a unit of its own. Check: the proofs of `dev_loop` and `dev_spec_era` are the original's but for three lines (`docs/budget-questions.md`, question 27). |
| `Harts.lean` |  | new +275 | +10 −16 | The harts with a unit in each promise. The unit of the primary's promise is the gas of its three boundaries (`primary_spec`). The secondary waits on the primary's promise, then for the flag to become visible, and leaves its loop (`secondary_spec`). |
| `Programs.lean` |  | new +171 |  | `power_spec`: the power-on gives the harts and the device their promises with a unit of the depth of each (`primaryDepth`, `secondaryDepth`, `deviceDepth`). `toy_start` is the premise of `toy_adequacy`. |
| `Liveness.lean` |  | new +63 |  | `toy_theorem`, `toy_theorem_of_strongFair` and `toy_corollary`, from `toy_start` with units. Check: the three statements are those of `Lantana/ToyMach/Liveness.lean`. |
| `Lantana/Budget/ToyMach.lean` |  | new +13 |  | Aggregator of the ToyMach part. |

## 17. The root of the library

One file. It imports every layer above, so it closes the library part of the review.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Lantana.lean` | +3 −2 | +4 −0 | +5 −5 | `agent/machine`: imports `Temporal`, `HeapLang.Examples` and `ToyMach`; `Examples` and `Std` are gone. `agent/fuel-study`: imports `Budget.Core`, `Budget.HeapLang`, `Budget.HeapLang.Examples` and `Budget.ToyMach`. The cleanup orders the imports by layer. |

## 18. Tests

`lake test` builds `LantanaTest`. A test file holds `example`s and `#guard_msgs` checks; the axiom
checks print the axioms that the main theorems depend on. The groups below follow the sections
above, so that each group can be reviewed with its layer. About half of the test files import the
whole library; the others import the module they test, or the earlier files of their own test.

The tests also have files that the ranges did not change: the closed world of the tests
(`Cameras.lean`) and closed worlds (`ClosedWorld.lean`), loops by coinduction (`Coind.lean`,
`HeapLang/Loops.lean`), the judgment against an interface (`Interface.lean`,
`HeapLang/FlagInterface.lean`), the trace layer (`TraceCore.lean`, `TraceRules.lean`,
`TraceRun.lean`), guarantee inference at a rank (`GuaranteeAtInfer.lean`), saved guarantees at a
world with saved labels (`GuaranteeSaved.lean`), and a use of the task queue by a client that is
not reentrant (`HeapLang/TaskQueueUse.lean`).

`agent/machine` removes the tests of the `RocqLantana` aliases from the eight test files that had
them, and the Rocq file names from their headers.

The cleanup puts 101 axiom checks under `#guard_msgs`: they were bare `#print axioms`, which check
nothing. Seventeen are in `OwnedActions.lean` and 84 in seven files of `ToyMach/`.

Judgment: the tests worth reading as specifications are the end-to-end ones: `Events/`, `Crash/`,
`CrashGroup/`, `ToyMach/Liveness.lean` and `ToyMach/Budget.lean`.

### Base logic and the model

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Basic.lean` | +1 −10 |  |  | Smoke test. The test of the Rocq attribute is removed, with its declaration `testDecl`. |
| `Algebra.lean` | +8 −8 |  |  | Follows the renames of the cameras' lemmas. |
| `Credits.lean` | +8 −8 |  |  | Not in the development, which has no later credits. |
| `FUpd.lean` | +7 −7 |  |  | The closed world of the fancy update and the invariants. Follows renames. |
| `IrisIdioms.lean` | new +233 |  | +3 −6 | Proofs written as for Iris-Lean, over Lantana's fancy update, with unqualified names: invariants whose body's rank is found by instance search or needs a hint, an invariant that stores an invariant, big operators, pure facts read under updates, and cancelable invariants. |
| `Model.lean` | +28 −26 |  |  | The pure model. Follows the renames of its types and relations: `Obl` and `Obls` become `Obligation` and `Obligations`, `Oid` becomes `OblId`, `ndf` and `lef` become `NoDischarge` and `StayOrStep`, and `Par₀` becomes `par₀`. |
| `OSat.lean` | +7 −6 |  |  | The ghost state of obligations. Follows renames. |
| `OWit.lean` | +4 −4 |  |  | The ghost state of witnesses. Follows renames. |
| `OForest.lean` | +51 −41 |  |  | The closed world gains the bill map (slot 6); the tests follow the forest invariant with bills and crashed threads. |
| `OFair.lean` | new +245 |  | +2 −2 | A closed world with the records and the counts of fairness witnesses: the allocation of `ofair` with the initial counts, a round that adds a witness, a count out of the initial counts and back, a drop, a reset and a stay, one round of the induction package, and axiom checks. |
| `OPreds.lean` | +107 −51 |  | +3 −3 | A closed world with all the ghost state of the model, with the bill (slot 13) and the records and counts of fairness witnesses (slots 14 and 15) added. The tests follow the bill, and a new one steps a crashed thread through `mprog_step_crashed`. |

### The temporal layer

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Temporal.lean` | new +97 |  | +3 −2 | The connectives and their notations at any type of configurations, the thread systems and their behaviors, and Lantana's language as an instance. |
| `LeadsTo.lean` | new +149 |  |  | The rules of leads-to on small properties, a run on which the form with an exception holds and the plain form fails, and axiom checks. |
| `Fairness.lean` | new +123 |  | +33 −27 | Axiom checks of the fairness theory: the main theorems depend on the standard axioms only, and the convex case on `propext` alone. The recipes and fair scheduling as assumptions, and, on Lantana's runs, fair scheduling of a thread as weak fairness while crashed threads stay crashed, as in HeapLang. |

### The program logic

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Notation.lean` | +2 −1 |  |  | The `lWP` notations with a dummy instance. One example is wrapped. |
| `OblForestRules.lean` | +91 −16 |  |  | The proof-mode instances of the model update and derived rules in use. The allocation of an obligation now enters the thread's bill, and new tests discharge a whole forest below a thread by `Obl.discharge_forest_threads` and read `Th.nodes`. |
| `FairRules.lean` | new +285 |  | +3 −3 | The interface `Fair.*`: a count out of the initial counts and back, the allocation of a witness, the package of a witness, and steps run against the model. |
| `WeakestPre.lean` | +28 −21 |  |  | The proof-mode instances and the structural rules of `lWP` over an arbitrary language. Follows the new definition. |
| `Registry.lean` | +23 −19 |  |  | The temporal registry. Follows the event type of the traces (`Empty` here) and the rename of `regRegister` to `reg_register`. |
| `OwnedActions.lean` | new +548 | +82 −2 | +102 −13 | A language of its own with a picker and a tosser that own fairness assumptions. `agent/fuel-study` adds `lwp_skip_wit`: a skip by `lwp_lift_step_or_crashed_fupd_owned_mupd` that allocates a fairness witness and hands it on. |
| `LiftingShapes.lean` | new +553 | +14 −0 | +10 −8 | The lifting lemmas with the bill after the step and in the shape of Iris's `wp_lift_step`. `agent/fuel-study` adds the axiom checks of two `_mupd` forms. |
| `Custody.lean` | new +562 |  | +9 −19 | The custody of the state interpretation: a ledger that holds the bill of every thread, with `lwp_stateInterp_mupd`, `lwp_stateInterp_mupd_gen` and `mupd_of_stateInterp`. A child gets a `finallyI` while an invariant is open, and `lwp_adequacy_safety_si_late` gives safety from the ledger. Axiom checks cover the `_si_late` adequacy theorems and the `_mupdBase` base forms. |

### Trace, adequacy and the crash registry

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Trace.lean` | deleted −66 |  |  | Renamed `TrSpec.lean`: the same examples at the new parameters of `TrSpec`, with `TrSpec.ex` renamed `TrSpec.exists`, so that only 41% of the lines are the same. |
| `TrSpec.lean` | new +71 |  |  | Now `TrProp.lean`. Trace properties: existentials elaborate over small types and over larger universes. |
| `TrSpecModel.lean` | +80 −56 |  | +1 −1 | Now `ModelAlloc.lean`. The model at the closed world of `LantanaTest/Cameras.lean` over HeapLang: its allocation at ghost names, over the interpretation of the world. |
| `Guarantee.lean` | +11 −9 |  |  | Temporal guarantees: small uses of the rules and of the canonical trace property. |
| `GuaranteeInfer.lean` | +7 −5 |  |  | Guarantee inference. Follows the event, crash and fairness parameters of `TrSpec` and the rename of `TrSpec.ex` to `TrSpec.exists`. |
| `TemporalFormula.lean` | +59 −8 |  |  | The temporal formulas: `iinv` on an `alwaysI`, fractions of an until, inferred guarantees, and axiom checks. `agent/machine` adds the opening of a set of untils and of a set of finallys at the namespaces `N₀.@k`, by `untilI_acc_assigned_set_ndot` and `finallyI_acc_assigned_set_ndot`. |
| `Events/Lang.lean` | new +203 |  | +1 −0 | A language whose steps emit events: one thread, the counter, over a state `n`. A step emits the event `n`, except every third step. No value, no crash, no declared assumption. |
| `Events/Run.lean` | new +103 |  | +1 −0 | Runs of the counter in the thread system of runs: `run es₀` is a behavior and is fairly scheduled, and a run that records a wrong event is not a behavior. |
| `Events/Step.lean` | new +119 |  | +3 −6 | `lwp_step`, the library's `lwp_lift_step_si` for this language, and `counter_spec`: the counter runs for ever, by coinduction (`lwp_coind`). |
| `Events/Adequacy.lean` | new +127 |  | +1 −0 | `gEvents`: always, the events so far are those that the state determines. `adequacy` gives it on every fairly scheduled behavior of the counter. |
| `Events.lean` | new +14 |  |  | Aggregator of the test of events. |
| `StatementForms.lean` | new +334 |  | +1 −8 | Three statement forms: an implication whose antecedent is a state atom, state facts under `◇`, and the temporal property with safety from one premise, on `FlagFork` and on the counter of `Events`. Cleanup: `main_liveness_safety`, which had the name of the theorem of `FlagFork`, is an `example`. |
| `Crash/Lang.lean` | new +258 |  |  | A worker with `n` steps of work left, a killer and a reviver, over a boolean state that says the worker is alive. The worker is crashed while the state is `false`. Also the closed world `CrashGF`, the state interpretation `crashInterp`, and the state fact `doneOrCrashed`, the goal of the worker's promises. |
| `Crash/Step.lean` | new +201 |  | +6 −18 | `lwp_step`, the library's `lwp_lift_step_gen_si` for this language, and which threads a step crashes or recovers. |
| `Crash/Kill.lean` | new +403 |  | +7 −16 | The shared invariant `crashInv` and `killer_spec`: the step that crashes the worker discharges its whole forest inside the physical round and hands the worker's node in. |
| `Crash/Reviver.lean` | new +117 |  | +4 −7 | `reviver_spec`: reviving a crashed worker receives its node from the physical round and puts it back in the shared invariant. |
| `Crash/Worker.lean` | new +261 |  | +7 −14 | `worker_spec`: the worker pays its bill while alive, discharges its obligations when it finishes, and steps for free while crashed. |
| `Crash/Adequacy.lean` | new +355 |  | +2 −5 | `adequacy` and `revive_adequacy`: on every fairly scheduled behavior of the two closed systems, eventually the worker has finished or is crashed. Cleanup: its `insert_empty` gives way to the library's `OblIds.insert_empty`. |
| `Crash.lean` | new +16 |  |  | Aggregator of the crash test; see `docs/adequacy.md`, §6. |
| `CrashRegistry/Basic.lean` | new +206 |  |  | The registry's foundation: a small group allocated, registered, opened and closed; its guarantee; the layer lookup; lent children; an until taken apart into its share and its persistent part. |
| `CrashRegistry/Operations.lean` | new +315 |  | +1 −1 | The members' operations: a promise made below a member thread with `Obl.new` between the two halves of its creation, a nested one, a promise whose left side is `True`, the discharges, the read, a move, a member added and a member that ends (`member_add`, `member_end`), and a promise made in a registered registry. |
| `CrashRegistry/Crash.lean` | new +221 |  | +3 −3 | A group crashed by `crash_acc`, `crash` and `crash_nodes` in order; `crash_open` composed with `crash_close` and with `crash_close_si`; and the response property of a group, by `eventually_of_spec` in each group and `leadsTo_of_groups` across the groups. |
| `CrashRegistry.lean` | new +16 |  |  | Aggregator of the tests of the crash registry. |
| `CrashGroup/Lang.lean` | new +349 |  | +4 −3 | Workers and a killer over a boolean state that says the workers are alive. The tags of the group's promises, the closed world `GroupGF`, and the state interpretation. |
| `CrashGroup/Step.lean` | new +259 |  | +8 −18 | `lwp_step`, the library's `lwp_lift_step_gen_si_late` for this language; which threads a step crashes; how the steps keep the state interpretation. |
| `CrashGroup/Group.lean` | new +275 |  | +6 −5 | The group of the two workers as a crash registry `groupS`, on its readings, and the membership invariant `memInv`. |
| `CrashGroup/Killer.lean` | new +194 |  | +8 −14 | `killer_spec`: the step that sets the state to `false` crashes the group, by `crash_open` before the step and `crash_close` in the step's update. |
| `CrashGroup/Worker.lean` | new +396 |  | +15 −22 | `worker_spec`: worker `i` holds the promise `done i`, which pays its steps, and makes a nested promise `mid i` whose left side is a resource of its own. Cleanup: its `insert_empty` and `erase_singleton` give way to the library's `OblIds.insert_empty` and `OblIds.erase_singleton`. |
| `CrashGroup/Adequacy.lean` | new +212 |  | +6 −11 | `init`, the start of the group inside the premise of the adequacy theorem, and `adequacy`, the liveness of the closed system on every fair run. |
| `CrashGroup.lean` | new +17 |  |  | Aggregator of the end-to-end test of the crash registry. |

### HeapLang and its examples

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `ExamplesAdequacy.lean` | deleted −86 |  |  | Deleted here; it continues as `HeapLang/ExamplesAdequacy.lean` (45% of the lines are the same). |
| `HeapLang/Language.lean` | new +77 |  |  | The smoke tests that were in `LantanaTest/HeapLang.lean`: programs written with the notation elaborate, the language instance is found, and redexes are atomic. |
| `HeapLang/Laws.lean` | moved +54 −45 |  | +1 −1 | Moved from `LantanaTest/HeapLangLaws.lean`. The step laws with the bookkeeping of the bill, laws in an evaluation context, and the step tactics. |
| `HeapLang/FairnessDecl.lean` | new +242 |  | +3 −18 | A declaration with one fair choice: the steps that are never granted, the moves of a `chooseNat` step, the counters along a run, the rules for `chooseNat`, and axiom checks. |
| `HeapLang/Examples.lean` | moved +23 −47 |  | +8 −6 | Moved from `LantanaTest/Examples.lean`. The trace-level facts of the flags, the programs of `nondet`, of `FlagFork` and of the handoff, the closed world, the end-to-end statements of `FlagFork` and of the flag clients, `ExtendedInt`, and axiom checks. |
| `HeapLang/ExamplesAdequacy.lean` | new +83 |  |  | `CertDischarge`, `NonstrictMove` and `Paradox`: the programs, the runs, the end-to-end corollaries of `CertDischarge`, the refutation of the non-strict move, and their axioms. |
| `HeapLang/ExamplesCoin.lean` | new +53 |  | +2 −1 | The end-to-end statement of the coin, the world at the index type `Unit`, and axiom checks. |
| `HeapLang/ExamplesQueue.lean` | moved +27 −35 |  | +4 −4 | Moved from `LantanaTest/ExamplesQueue.lean`. The lists of sets (`DisjointList`, `unionList`), then the queue, the task queue and its two clients: the programs, the trace-level corollaries, the end-to-end statements and axiom checks. |
| `HeapLang/ExamplesTicketLock.lean` | moved +19 −20 |  | +8 −4 | Moved from `LantanaTest/ExamplesTicketLock.lean`. A world with the lock's cameras, the trace-level corollaries, and axiom checks. |
| `HeapLang/ExamplesTicketLock2.lean` | moved +13 −18 |  | +2 −2 | Moved from `LantanaTest/ExamplesTicketLock2.lean`. The starvation-free lock and its client: the end-to-end corollaries and their axioms. |
| `HeapLang/ExamplesTicketLockMono.lean` | moved +21 −26 |  |  | Moved from `LantanaTest/ExamplesTicketLockMono.lean`. Starvation freedom with no hypothesis about `next`, and axiom checks. |
| `HeapLang.lean` | +15 −74 |  |  | Now the aggregator of `LantanaTest/HeapLang/`; its own tests moved to `HeapLang/Language.lean`. |

### The budget core and the ports of HeapLang

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `Budget.lean` |  | new +340 | +12 −11 | What the gas tactics refuse, with the messages; the size of code with a function that is a variable; the comparisons of layers; the axioms of the core and of the ported end-to-end corollaries. |

### ToyMach

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `ToyMach/Runs.lean` | new +197 |  | +3 −3 | The facts of the runs and item 5 on traces, along an assumed behavior. |
| `ToyMach/World.lean` | new +134 |  |  | Concrete events parsed into eras, the instances of the world, `toy_adequacy` at the trivial specification, and axiom checks. |
| `ToyMach/Out.lean` | new +162 |  | +0 −9 | The bytes an era has emitted as a monotone list: halves and quarters that agree, join and take an append together, and snapshots across pops. Cleanup: `outVar_quarters`, a copy of the library's lemma, is deleted. |
| `ToyMach/Bill.lean` | new +319 | +126 −62 | +85 −5 | The bill and its fuel: instructions paid by the ledger, the secondary's laps, the primary's store, the device's loop head, and the ledger's operations as model updates. `agent/fuel-study` fills the laps' package with `lapPackage_fair_fill`, has the ledger pay the primary's blocked store with no witness and the device's step to its pop arm, and adds the fuel of a lap (`lapFuels`, `lapPackage_refill`). |
| `ToyMach/Era.lean` | new +274 |  | +2 −2 | The crash registry of an era: the guarantees of the era's group, of its link and of its dead state, a secondary at `halt`, and the primary's half of the stores after its store. Then the power-on on the registry, a hart reading its promise's layer, and the power thread's loop of power-on and cut on the eras' registries. |
| `ToyMach/Fair.lean` | new +191 | +30 −36 | +60 −0 | The rules at exact counts and the wait on a fairness witness. `agent/fuel-study`: the primary's store takes no witness (`wpHartAt_store_acc`). |
| `ToyMach/Halted.lean` | new +111 |  | +26 −0 | The mirror of a halted hart: a hart that halts records it, and the power thread reads the record back against the state interpretation. |
| `ToyMach/Device.lean` | new +171 |  | +28 −3 | The device's standing promise: the reading of the device's part of the link, snapshots after a pop, and the power-on on the registry. |
| `ToyMach/Harts.lean` | new +125 | +7 −0 | +39 −2 | The two harts with their promises from the power-on. `agent/fuel-study` adds the axiom check of `wpHartAt_discharge`. |
| `ToyMach/Liveness.lean` | new +160 |  | +0 −6 | Items 4 and 5 and the theorem, read item by item at positions; item 4 in the plain form where the power stays on; the corollary; axiom checks. |
| `ToyMach/Safety.lean` | new +61 |  | +1 −1 | The safety items of the theorem read at a position, and the axioms of the power thread's program and of the start. |
| `ToyMach/Lang.lean` | new +254 | +41 −25 | +99 −1 | Concrete steps of each kind of thread, the harts' code, the shape of the pool, the crashed threads around a cut, and the moves of the declared assumptions at a load, a store and the device's loop head. `agent/fuel-study`: the code with one instruction at each label, and `DevProg.Below` with the axiom check of `DevProg.below_or_of_devStep`. |
| `ToyMach/Rules.lean` | new +289 | +38 −3 | +120 −9 | Each rule on a small program, the secondary's loop and the device's loop by coinduction, the same loops and the primary's store with the fragments in invariants through the `_acc` forms, and axiom checks. `agent/fuel-study` adds a jump after each instruction of the secondary's loop, in both forms. |
| `ToyMach/Budget.lean` |  | new +567 | +13 −14 | ToyMach with units: a block of boundaries paid from the gas of a unit, the boundary that the gas refuses, an obligation made with a unit, the device and the harts from the power-on, the power thread's loop, and the axioms of the port's theorems except three small lemmas. |
| `ToyMach.lean` | new +35 | +1 −0 | +4 −15 | Aggregator of the ToyMach tests; `agent/fuel-study` adds `Budget`. |

### The root of the tests

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `LantanaTest.lean` | +16 −8 | +1 −0 |  | `agent/machine` adds the new test modules and follows the moves; `agent/fuel-study` adds `Budget`. |

## 19. Scripts

`scripts/naming/` is the naming lint and the rename tools of `docs/naming.md`. `scripts/fuel-study/`
holds the experiments and the prototypes behind the two study notes. It is not part of the build,
and `Lantana/Budget` supersedes its prototypes. The checks also cover the library `NoStepIndex`,
which the ranges did not change: `check-imports.sh` makes it the first layer and `audit.sh` scans
`no-step-index/`; `scripts/no-step-index/` holds prototypes of that library.

Judgment: review `check-imports.sh` and `naming/lint.py`, which are checks of every change. The
prototypes need no review beyond their `README.md`.

### The checks and the tools

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `check-imports.sh` | +33 −12 | +15 −8 |  | `agent/machine`: the layer `Temporal`, and the two languages above the layers, neither importing the other. `agent/fuel-study`: the layer `Budget.Core`, which no language may enter; `Budget.HeapLang` and `Budget.ToyMach` belong to their language. |
| `profile.py` | +6 −6 |  |  | The layers of the profile follow the tree: `Temporal` and `ToyMach` added, `Std` and `Examples` removed. |
| `RocqTable.lean` | deleted −622 |  |  | It generated the table of `docs/rocq-correspondence.md` from the Rocq annotations. |
| `rocq-table.sh` | deleted −48 |  |  | The driver of `RocqTable.lean`. |
| `naming/Dump.lean` | new +99 |  |  | Prints one row for each declaration of the given modules: name, kind, module and flags. It is the input of the lint. |
| `naming/lint.py` | new +253 | +8 −3 |  | The lint of `docs/naming.md` over a dump. `agent/fuel-study`: a name in a namespace `Budgeted` is compared without that component, so that a port may restate the theorem of its original. |
| `naming/lint.sh` | new +19 |  |  | Dumps the declarations of `Lantana` and of every test module, then runs `lint.py`. It takes more than three minutes. |
| `naming/captures.py` | new +143 |  |  | Finds the usages that a rename would capture, from the `.ilean` data of the tree before the rename. |
| `naming/rename.py` | new +518 |  |  | Renames declarations across the library from a table of old and new names, driven by the `.ilean` reference data of the build. |

### The fuel study

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `fuel-study/README.md` |  | new +37 |  | What the files are and how to run them. Read this one. |
| `fuel-study/.gitignore` |  | new +1 |  | Ignores the directory's build output. |
| `fuel-study/env.sh` |  | new +10 |  | Points `lean` at the built library and at the two helper modules. |
| `fuel-study/Seal.lean` |  | new +41 |  | The command `seal_spec T as N`, which turns a spec `∃ μ, B μ` into an irreducible constant with its two lemmas. |
| `fuel-study/Sealed.lean` |  | new +53 |  | The sealed forms of the specs of the flag, the handoff and the stable flag, for the measurements. |
| `fuel-study/run.py` |  | new +27 |  | The least CPU time of `lean --profile` on a file over several runs. |
| `fuel-study/gen_client.py` |  | new +129 |  | Writes `HandoffClient.main_spec` with K more callee specs in its context, in a chosen form. |
| `fuel-study/gen_tactic.py` |  | new +83 |  | Writes N calls of one closing tactic under K callee specs in the context. |
| `fuel-study/all.sh` |  | new +41 |  | Runs every measurement and checks the first three prototypes; about ten minutes. |
| `fuel-study/summarize.py` |  | new +29 |  | Turns the output of `all.sh` into the two tables of `docs/fuel-modularity.md`. |
| `fuel-study/results-2026-12-03.txt` |  | new +114 |  | The recorded output of `all.sh`. |
| `fuel-study/proto.sh` |  | new +10 |  | Compiles the named prototypes in order. |
| `fuel-study/budget.sh` |  | new +12 |  | Compiles the `Budget` prototypes and prints the axioms they depend on. |
| `fuel-study/proto/Classes.lean` |  | new +126 |  | Scheme: a spec asks for a unit of a class, and the body's count stays inside the proof. |
| `fuel-study/proto/ClassClient.lean` |  | new +94 | +3 −3 | The class scheme on the caller's side: `writer` calls `Flag.set` with no spec hypothesis and no measure of the callee. |
| `fuel-study/proto/ClassLock.lean` |  | new +38 |  | The class scheme for a function that waits: the ticket lock's `acquire`. |
| `fuel-study/proto/Inferred.lean` |  | new +71 |  | Scheme: the measure of a spec is found by unification. |
| `fuel-study/proto/Axioms.lean` |  | new +13 |  | The axioms that the theorems of the first prototypes depend on. |
| `fuel-study/proto/Budget.lean` |  | new +584 |  | The prototype of the unit: one unit pays code, calls, loops and waits. `Lantana/Budget/Core` supersedes it. |
| `fuel-study/proto/BudgetFlag.lean` |  | new +519 | +8 −8 | The flag and its client against the prototype: no proof opens a callee's spec or counts steps. |
| `fuel-study/proto/BudgetLoop.lean` |  | new +76 |  | A loop against the prototype: each step down the variant pays one pass. |
| `fuel-study/proto/BudgetObl.lean` |  | new +106 |  | A function that gets a new obligation while it runs; the gas takes its unit in. |
| `fuel-study/proto/BudgetTree.lean` |  | new +112 |  | A branching recursion whose variant is in its depth; `grow` has a depth above `ℵ`. |
| `fuel-study/proto/BudgetApply.lean` |  | new +62 |  | A function that calls a function it is given, whose depth is a parameter of the spec. |
| `fuel-study/proto/BudgetMach.lean` |  | new +100 |  | The toy machine against the prototype: one rule pays every jump. `Lantana/Budget/ToyMach/Rules.lean` supersedes it. |
| `fuel-study/proto/GasFail.lean` |  | new +78 |  | What the gas refuses, with the message checked. |
| `fuel-study/proto/SizeBench.lean` |  | new +42 |  | What the size check costs, for functions of the examples and for synthetic bodies. |
| `fuel-study/proto/BudgetAxioms.lean` |  | new +48 |  | The axioms that the `Budget` prototypes depend on. |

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
`trace-without-step-indexing.md`, the design that the trace layer follows.

| File | `machine` | `fuel-study` | `cleanup` | Remark |
|---|---|---|---|---|
| `temporal.md` | new +214 |  |  | The temporal layer: traces, trace properties, thread systems, and the attempt–grant theory of fairness. |
| `model.md` | new +221 |  | +48 −5 | The obligation model behind the sealed interface: obligations, witnesses, the forest, the model update, and the interface (§7). The cleanup adds the ghost state of obligations and witnesses (§8), which the headers of `OSat.lean` and `OWit.lean` explained. |
| `activity.md` | new +78 |  |  | The overview of crashed threads and the thread node; it points into `model.md`, `program-logic.md` and `adequacy.md`. |
| `fairness.md` | new +392 |  | +1 −1 | Declared fairness assumptions and fairness witnesses, with the coin as the worked example. |
| `program-logic.md` | new +421 | +12 −3 | +1 −1 | Configurations and runs with events, one step of `lWP` and its coinduction hypotheses, evaluation contexts, the floor of stored code, the judgment against an interface, the lifting lemmas, and HeapLang's instance and tactics. `agent/fuel-study` adds the forms `_mupd`. |
| `adequacy.md` | new +550 |  | +11 −6 | Temporal formulas, guarantees, the atoms of the state and the events, the adequacy proof, the test of events (§2.1) and the crash test (§6). |
| `crash-registry.md` | new +345 |  | +3 −2 | The crash registry: groups, promises, the members' operations, the crash, and the readings on traces. |
| `toymach.md` | new +677 | +207 −78 | +101 −12 | The toy machine, from its language to its theorem. `agent/fuel-study` rewrites the parts on how the machine pays (boundaries, the entries of the ledger, laps) and points to `budget.md`, §10. The cleanup adds what the module headers explained, with the lemmas of each file, and a table of the files (§11). |
| `naming.md` | new +206 | +2 −1 |  | The naming conventions, Lantana's own choices, the accepted exceptions, the lint and the rename tools. `agent/fuel-study` adds the exception for `Budgeted`. |
| `rocq.md` | new +240 |  |  | The relation to the Rocq development, in prose: what is shared and what differs. It replaces the generated table. |
| `rocq-correspondence.md` | deleted −3701 |  |  | The generated table of Rocq names, 3,701 lines. |
| `paper-correspondence.md` | +52 −47 |  |  | The Lean name of each item of the paper, with the new names and paths. |
| `iris-lean-proposal.md` | +26 −11 |  |  | The names and paths follow the tree, and one item is new: §7, the composition instances of evaluation contexts. |
| `performance.md` | +9 −7 |  | +1 −1 | The names of modules follow the tree. The measurements are those of 2026-10-16. |
| `fuel-modularity.md` |  | new +407 |  | Study note of 2026-12-03: what spec hypotheses cost in the context of a proof, and four ways to state the fuel of a spec. The measurements are in `scripts/fuel-study/`. |
| `fuel-clocks.md` |  | new +754 | +6 −5 | Study note: one unit per call, with depths, gas and clocks, on the prototypes. `budget.md` describes what was built from it. |
| `budget.md` |  | new +741 | +32 −30 | The reference of the budget framework and the porting guide: units, depths, costs, funds, gas, the HeapLang part, the twenty ports, and ToyMach (§10). |
| `budget-questions.md` |  | new +441 | +43 −32 | The 27 questions on the framework, open with the owner unless marked answered, each with what the work does in the meantime. Read it after `budget.md`. The cleanup extends questions 16 (rules that nothing uses) and 27 (proofs that are copies). |
| `budget-machcsl.md` |  | new +88 | +13 −13 | Each budgeted rule of ToyMach with the declaration of MachCSL that would take the same form, and what the port shows for MachCSL. |
| `README.md` | +90 −90 | +10 −2 |  | `agent/machine`: the layers, the checks and the index of documents follow the tree. `agent/fuel-study`: the rows of `Lantana/Budget` and the budget documents. |

## 21. What the audit left open

The cleanup applied what follows from the conventions. It left the points below, because each is a
decision on a statement or on the design. They are findings of a reading, not of a proof; each names
where to look. `docs/budget-questions.md` holds the open questions on the budget framework, which
this list does not repeat.

### Statements

- An inherited trace property says less than its docstring: `clientSpec`
  (`Lantana/HeapLang/Examples/TicketLock2Client.lean:250`). It asks a property of some pair of
  locations, and the pair `next = curr` has it on every trace (section 12). A statement about the
  lock that the program creates would name it, as `fairLockStarvationFree` does for a lock value
  (`Lantana/HeapLang/Examples/TicketLock2.lean:1060`).

### Names

- `Th.carriers` is the bill of a thread and `Par.bill` the bill of a parent
  (`Lantana/ProgramLogic/OblForest.lean:56`, `Lantana/ProgramLogic/OblForest.lean:317`): two words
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
- The budgeted ToyMach repeats proofs of the original (`docs/budget-questions.md`, question 27).
- Four adequacy theorems of `Lantana/Trace/Adequacy/Safety.lean` and `Temporal.lean` turn their
  premise into the premise of the form `_si_late` by the same fourteen lines, and the two theorems
  `_si_late` share their setup.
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
- Fifty files of `Lantana/` open `@[expose] public section`, without `noncomputable`, and 124 open
  `@[expose] public noncomputable section`.
- The credits of fairness witnesses are stored in the cameras of `OWit`, under keys typed `OblId`
  (`Lantana/BaseLogic/Model/OFair.lean:91`).
- General lemmas sit in examples: `Flag.ndot_subset_diff`, with copies in other examples, and the
  lemmas `guar_sep_drop*`, which belong with `Lantana/Trace/GuaranteeRules.lean`.
- `Lantana/ToyMach/SpecBytes.lean` has 32 lines and could join `Spec.lean`. Lemmas on the mirrors
  are in `Invariants.lean` and `EraRegistry.lean` as well as in `Resources.lean`.

### Comments and documents

- The inherited proofs of the HeapLang examples keep about a hundred comments that narrate a proof
  step.
- Long inherited headers hold explanations that no document has: in `Lantana/Algebra/`, the
  Iris-level part of `Lantana/BaseLogic/`, the guarantee files of `Lantana/Trace/`, and the
  examples.
- No document describes `Lantana/Prelude/`, `Lantana/Algebra/` or the Iris-level part of
  `Lantana/BaseLogic/`.
- Of the 92 test files, 75 have no `# Title` header and 72 have no pointer to a document.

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

Paths are below `Lantana/`. A moved declaration keeps its name unless the last column gives another.

| Declaration | From | To |
|---|---|---|
| `MapForall2.insert_some`, `.delete_of_insert`, `.and`, `.eq_empty` | `BaseLogic/Model/MapBigOp.lean` | `Prelude/NatMap.lean` |
| `OblIds.exists_max_rank`, `OblIds.exists_leaf` | `ProgramLogic/OblForestRules.lean` | `Prelude/Ids.lean` |
| `OblIds.bigSepS_insert`, `.bigSepS_erase`, `.bigSepS_wand_intro` | `BaseLogic/Model/OPreds.lean` | `BaseLogic/BigOp.lean` |
| `Model.OPreds.bigSepM_restrict` | `BaseLogic/Model/OPreds.lean` | `BaseLogic/BigOp.lean`, as `bigSepM_restrict` |
| the private `bigSepS_union_2`, proved twice | `ProgramLogic/OblForestRules.lean`, `Budget/Core/Fund.lean` | `BaseLogic/BigOp.lean`, as `OblIds.bigSepS_union_2` |
| the private `extends_delete` | `BaseLogic/Model/OFair.lean` | `BaseLogic/FairWitness.lean`, as `Model.FairWitnesses.Extends.delete` |
| `Model.OForest.oblPiece_of_fuel` | `BaseLogic/Model/OPreds.lean` | `BaseLogic/Model/OForest.lean` |
| the private `mupd_mono_of` | `BaseLogic/Model/OPreds.lean` | `BaseLogic/Model/MUpd.lean`, as `Model.mupd_mono` |
| `ToyMach.crashed_iff_mem_getElem?`, its `Decidable` instance, `ToyMach.crashed_set_eq` | `ToyMach/Crash.lean` | `ProgramLogic/Configuration.lean`, as `Cfg.crashed_iff_mem_getElem?` and `Cfg.crashed_set_eq`, for any language with a `Crash` instance |
| `Budget.fuels_insert` | `Budget/Core/Fund.lean` | `ProgramLogic/OblForestRules.lean`, as `Obl.fuels_singleton_insert` |
| `ToyMach.eraSpec_dead` | `ToyMach/EraCut.lean` | `ToyMach/EraRegistry.lean` |
| `ToyMach.eraSpec_layer_flagStored`, `eraSpec_layer_secHalts`, `eraSpec_link_delete_flagStored` | `ToyMach/Harts.lean` | `ToyMach/EraRegistry.lean` |
| `ToyMach.eraMirror_reset` | `ToyMach/Programs.lean` | `ToyMach/Resources.lean` |
| `Lantana.Nat.exists_min`, `Lantana.Nat.minWitness` and its two lemmas | `Prelude/Nat.lean`, in the namespace `Lantana` | the same file, as `Nat.exists_min` and `Nat.minWitness` |

### Deleted

| Declaration | Why |
|---|---|
| `ToyMach.mem_oblIds_insert` | `OblIds.mem_insert` says the same. |
| the private `ghostVar_alloc_halves` of `ToyMach/World.lean` | `ghostVar_halves_alloc` of `ToyMach/Resources.lean` says the same and is now public. |
| `ToyMach.wpHartAt_of_eraSpec_dead` | Its one use is `wpHartAt_of_eraOver` after a rewrite with `eraSpec_dead`. |
| `TicketLockMono.Budgeted.initDepth`, `releaseDepth`, `deleteDepth`, `acquireDepth` | The port opens the four depths of `TicketLock.Budgeted`, which they abbreviated. |
| `LantanaTest.ToyMach.outVar_quarters` | A copy of the library's lemma of that name. |
| `LantanaTest.Crash.insert_empty`, `LantanaTest.CrashGroup.insert_empty`, `LantanaTest.CrashGroup.erase_singleton` | `OblIds.insert_empty`, new in `Prelude/Ids.lean`, and `OblIds.erase_singleton` of that file say the same. |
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
- `Lantana/ToyMach/Safety.lean` imports `Invariants` and no longer `Programs`.
  `Lantana/Prelude/FunMap.lean`, `Lantana/BaseLogic/BigOp.lean` and
  `Lantana/BaseLogic/LaterPersistent.lean` import `Lantana.Init`, as every other module does.
- The 101 axiom checks of the tests that were bare `#print axioms` are under `#guard_msgs`, and the
  expected messages of axiom checks are wrapped at 100 columns.
