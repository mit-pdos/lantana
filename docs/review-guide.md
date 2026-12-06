# Review guide: `agent/machine` and `agent/fuel-study`

This guide lists the 345 files that the two branches changed, in an order for a bottom-up review: a
file comes after every listed file that it imports. Each file has a short remark: what it holds,
what the branch changed, and for some files what to check.

`agent/fuel-study` contains `agent/machine`. One checkout of `agent/fuel-study` at `84d98d7` shows
the final state of every file below.

## 1. Scope

| Branch | Range | Commits | Dates | Files | Lines |
|---|---|--:|---|--:|---|
| `agent/machine` | `effc218..d5b9b18` | 335 | 2026-11-08 to 2026-11-30 | 271 | +45896 −19616 |
| `agent/fuel-study` | `d5b9b18..84d98d7` | 105 | 2026-12-03 to 2026-12-05 | 102 | +20583 −834 |

`effc218` is `main`. 28 files are changed on both branches, so the guide has 345 rows.

Proved, at `84d98d7`: `lake build --wfail` and `lake test` pass. `scripts/audit.sh` finds no
`sorry`, no `axiom` and no `native_decide`. `scripts/check-imports.sh` and `scripts/naming/lint.sh`
pass.

The commands for one file:

```
git diff effc218..d5b9b18 -- <path>              # what agent/machine did
git diff d5b9b18..84d98d7 -- <path>              # what agent/fuel-study did
git diff -M30% effc218..d5b9b18 -- <old> <new>   # a file that moved
git log --oneline effc218..84d98d7 -- <path>     # its commits
```

## 2. How to read the tables

- The columns `machine` and `fuel-study` say what each branch did to the file: `new +n` (added, with
  n lines), `+a −r` (modified), `moved +a −r` (renamed from a path that the remark or the section
  names), or `deleted −r`. An empty cell means that the branch did not touch the file.
- Within a section the files are in import order, so definitions come before their uses. An
  aggregator, a file that only imports the others, is the last row. A deleted file is listed where
  its content used to sit.
- A remark that reports only renames means this: the declaration lines of the diff show the same
  declarations before and after, under new names. Statements and proofs changed where they mention a
  renamed name.
- "Rocq annotations removed" refers to the attributes `@[lantana_alias …]` and the commands
  `#lantana_ignore …`, which tied a declaration to its Rocq name. `agent/machine` removed 741 such
  lines from `Lantana/`.
- "Check:" and "Judgment:" mark an opinion of this guide. The rest describes the files.
- The remarks come from each file's header, its diff and the log of its branch. The guide is not an
  audit: no remark claims that a proof was read line by line.

The sections, with the lines that each branch added and removed:

| § | Section | Files | `machine` | `fuel-study` |
|--:|---|--:|---|---|
| 5 | The initial module and `Prelude` | 10 | +444 −144 |  |
| 6 | `Temporal` | 13 | +2163 −0 |  |
| 7 | `Algebra` | 6 | +129 −515 |  |
| 8 | `BaseLogic` | 29 | +4508 −3302 |  |
| 9 | `ProgramLogic` | 17 | +4154 −2500 | +205 −40 |
| 10 | `Trace` | 28 | +5224 −3099 |  |
| 11 | `HeapLang`: the language and its logic | 9 | +713 −772 |  |
| 12 | `HeapLang`: the examples | 29 | +4107 −4017 |  |
| 13 | `ToyMach` | 26 | +8374 −0 | +1405 −571 |
| 14 | `Budget/Core` | 7 |  | +1070 −0 |
| 15 | `Budget/HeapLang` | 24 |  | +10076 −0 |
| 16 | `Budget/ToyMach` | 8 |  | +1235 −0 |
| 17 | The root of the library | 1 | +3 −2 | +4 −0 |
| 18 | Tests | 81 | +11485 −721 | +1247 −128 |
| 19 | Scripts | 37 | +1071 −688 | +2679 −11 |
| 20 | Documents | 20 | +3521 −3856 | +2662 −84 |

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
  assumptions owned by threads (sections 8 and 9).
- Runs with events: a step emits events, the state interpretation receives the events so far, and
  trace properties read them (sections 9 and 10).
- Lifting lemmas in new shapes: the bill presented after the step, the shape of Iris's
  `wp_lift_step`, owned forms, and the custody of the state interpretation (section 9).
- The crash registry, a library for threads that one step crashes together (section 10).
- One directory for each language. HeapLang and its examples move (sections 11 and 12), and ToyMach
  is built from its language to a theorem of five items (section 13).
- Names follow Iris-Lean's conventions, with a lint and rename tools (section 19). The Rocq tracking
  is removed, and `docs/rocq.md` replaces the generated table.

### `agent/fuel-study`

The branch asks how a specification should state its fuel, and builds the answer:

- A study with measurements and prototypes: `docs/fuel-modularity.md`, `docs/fuel-clocks.md` and
  `scripts/fuel-study/` (sections 19 and 20).
- The budget core: a specification asks one unit of a depth at a layer, and names no measure
  (section 14).
- The HeapLang part and the ports of twenty examples (section 15).
- ToyMach pays at boundaries, with the fuel of a thread's instructions in its entry of the ledger
  (the `fuel-study` column of section 13). Four lifting lemmas take a model update in front of the
  step (section 9).
- The ToyMach part and the port of the toy's theorem (section 16).
- The documents `docs/budget.md`, `docs/budget-questions.md` and `docs/budget-machcsl.md`.

## 4. Where the review time should go

Judgment: Lean checks every proof, so a reviewer's time is best spent on what Lean cannot check:
that the definitions and the statements say what is meant. The files fall into four classes, in
decreasing order of what a mistake would cost.

1. **What the end-to-end theorems are read with.** A mistake here changes what is proved.
   - `Lantana/Temporal/Trace.lean`, `ThreadSystem.lean`, and the definitions of
     `Fairness/AttemptGrant.lean`, `FairnessAssumption.lean`, `Action.lean` and `Scheduling.lean`.
   - `Lantana/ProgramLogic/Language.lean` (the class `Crash`), `Configuration.lean`,
     `Fairness.lean`, and the definitions of `OwnedActions.lean`.
   - The statements of `Lantana/Trace/Adequacy/Temporal.lean` and `Adequacy/Safety.lean`.
   - `Lantana/ToyMach/Lang.lean`, `Step.lean`, `Spec.lean`, `SpecBytes.lean`, `SpecNoStuck.lean`,
     `Fairness.lean`, and the statement of `toy_theorem` in `Liveness.lean`.
   - `Lantana/HeapLang/Fairness.lean` and the statement of `Coin.adequacy`.
2. **The interfaces that proofs are written against.** Read the statements.
   - `Lantana/ProgramLogic/OblForest.lean`, `WeakestPre.lean` (`lwp.step`) and `Lifting.lean`.
   - The new rules of `Lantana/Trace/TemporalFormulaRules.lean`, and `Lantana/Trace/CrashRegistry/`.
   - `Lantana/ToyMach/Rules.lean` and `RulesAt.lean`.
   - `Lantana/Budget/Core/Fund.lean` and `Gas.lean`, and `Lantana/Budget/ToyMach/Rules.lean`.
3. **The model behind the interface.** `Lantana/BaseLogic/Model/OForest.lean`, `OFair.lean`,
   `MUpd.lean` and `OPreds.lean` hold the largest proofs. No end-to-end theorem mentions the model,
   so a definition there cannot change what is proved; read them for maintainability.
4. **Renames and moves.** `Algebra`, the first part of `BaseLogic`, the adapted files of `Trace`,
   and the examples of HeapLang. Skim the diffs.

## 5. The initial module and `Prelude`

All changes are on `agent/machine`. The Rocq tracking leaves the initial module, and four new
modules collect general lemmas and types that the layers above had kept locally.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Init.lean` | +2 −4 |  | The module that every other imports. It no longer imports `Std/Porting`. |
| `Std/Porting.lean` | deleted −75 |  | It defined the attribute `lantana_alias` and the command `#lantana_ignore`, which tied a declaration to its Rocq name. `docs/rocq.md` now states the relation in prose. |
| `Std.lean` | deleted −7 |  | The aggregator of `Std/Porting`. |
| `Prelude/FunMap.lean` | new +39 |  | `FunMap K V`: the functions `K → Option V` read as partial maps, so that Iris-Lean's `insert`, `delete` and `∅` elaborate on them. Three lemmas say what they are at a key. |
| `Prelude/List.lean` | new +70 |  | General lemmas on `List` and `Option`, collected from the histories, the thread pools and `NatMap`. Check: none repeats a lemma of core Lean. |
| `Prelude/Nat.lean` | new +45 |  | The least witness of a satisfiable predicate on `Nat`, classical. The fairness theory uses it for the next hit, a thread's next step and the least claim. |
| `Prelude/Ordinal.lean` | +7 −44 |  | The Rocq annotations and the references to the Rocq files are removed. No declaration is added or removed. |
| `Prelude/NatMap.lean` | new +218 |  | `NatMap` and `NatSet`, the carriers of the maps and sets of ids. The pointwise relations `MapForall2`, `CondRel` and `RelPreservesCond` moved here from `BaseLogic/Obligation.lean`. `NatMap.fresh` is a key not in a map. |
| `Prelude/Ids.lean` | +59 −14 |  | `Oid`, `Oids`, `OidMap` are renamed `OblId`, `OblIds`, `OblMap`. New: `ThreadMap`, the ids of fairness witnesses (`FairWitId`, `FairWitIds`, `FairWitMap`) and six lemmas on sets and maps of obligations. |
| `Prelude.lean` | +4 −0 |  | Aggregator: imports the four new modules. |

## 6. `Temporal`

New on `agent/machine`; `agent/fuel-study` does not touch it. Read `docs/temporal.md` first.

The layer knows neither Lantana's language nor Iris: it is about traces of any type of
configurations. It replaces `ProgramLogic/Trace.lean` and three files of `Lantana/Trace` (sections 9
and 10), whose traces carried the scheduled thread at each position. Here a trace carries no thread
label, and a schedule is a separate object.

The end-to-end theorems take `fairScheduling` and the declared fairness assumptions from this layer,
so its definitions are part of what those theorems say.

Tests: `LantanaTest/Temporal.lean`, `LantanaTest/LeadsTo.lean`, `LantanaTest/Fairness.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Trace.lean` | new +158 |  | Traces `Trace C` over any type `C` of configurations, the atomic propositions, the trace properties `TrProp C` with the connectives of linear temporal logic, and entailment `R ⊆ S`. Read the definitions: every later statement about a run is written with them. |
| `TracePropRules.lean` | new +394 |  | The rules of entailment: the connectives and atoms, coinduction for `□ₜ`, induction for `Uₜ`, the classical dualities, infinitely often and eventually always read at positions, the `Absolute` properties, and the fixpoints. It continues the deleted `Lantana/Trace/TracePropRules.lean`. |
| `Fairness/MissHit.lean` | new +323 |  | The engine of the fairness theory, on two predicates of positions: infinitely many misses force infinitely many hits, which is the existence of a counter (`MissHit.fair_iff_counter`). It is not part of the theory's interface. |
| `LeadsTo.lean` | new +151 |  | `P ⇝ₜ Q` is `□ₜ (P →ₜ ◇ₜ Q)`: its reading at positions, its rules, and the form with an exception, `P ⇝ₜ (Q ∨ₜ X)`. Items 4 and 5 of the ToyMach theorem are stated with it. |
| `ThreadSystem.lean` | new +92 |  | The class `ThreadSystem C`: for each thread id, the thread's trace step and its activity. Over it: `stepOf i`, `active i`, the behaviors (`isBehavior`) and the schedules. Check `isBehavior`: the adequacy theorems quantify over it. |
| `Fairness/AttemptGrant.lean` | new +232 |  | The core, over two trace properties, the attempts and the grants: `fair`, `isCounter`, `certain`. Its theorems hold for every instance: `fair_iff_attempt` gives the meaning and `fair_iff_counter` the counter. |
| `Fairness/FairnessAssumption.lean` | new +208 |  | A `FairnessAssumption` is an attempt–grant pair decided by the transition at each position: the notion that a language declares. `holds` is its fairness, and the move of its counter depends on the transition alone. |
| `Fairness/Action.lean` | new +131 |  | An `Action` is an enabling condition and a grant relation. `strongFair` and `weakFair` are the textbook statements, and the recipes `strong` and `weak` make assumptions that hold exactly when they do. Check the two textbook statements. |
| `Fairness/OwnView.lean` | new +130 |  | `a.own i`, a thread's view of an action: the attempts are the thread's steps from a configuration where the action is enabled. The view is sound when every grant is a transition of the thread (`OwnGrant`, `own_holds_of_strongFair`). |
| `Fairness/Scheduling.lean` | new +98 |  | Fair scheduling as one more action for each thread, enabled where the thread is active. `fairScheduling := ∀ₜ i, Sched.strongFair i` is the hypothesis of the adequacy theorems. It continues the deleted `Lantana/Trace/FairScheduling.lean`. |
| `Fairness/FairLabel.lean` | new +212 |  | A fairly scheduled behavior has a schedule that names every active thread infinitely often (`exists_fair_schedule`), by a diagonal construction. Judgment: the hardest proof of the layer; its statement is short. |
| `Fairness.lean` | new +23 |  | Aggregator of the fairness modules, with a one-paragraph overview of the theory. |
| `Lantana/Temporal.lean` | new +11 |  | Aggregator of the layer. |

## 7. `Algebra`

Six files, all modified on `agent/machine` and none on `agent/fuel-study`. The diffs remove the Rocq
annotations and rename declarations to Iris-Lean's conventions.

Judgment: skim the diffs; no file needs a full read. Test: `LantanaTest/Algebra.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `ListOfSets.lean` | +33 −85 |  | `disjointList` is renamed `DisjointList`, and `disjointList_cons_2` is renamed `disjointList_cons_mpr`. Rocq annotations removed. |
| `AuthMra.lean` | +26 −76 |  | Renames: `included` to `inc`, `lex` to `Lex`. Rocq annotations removed. |
| `Measure.lean` | +20 −60 |  | Rocq annotations removed. No declaration is added or removed. |
| `OCM.lean` | +15 −159 |  | Rocq annotations removed, with the section that related the order to Rocq's `quotient` and `partition` modules. No declaration is added or removed. |
| `BCred.lean` | +18 −61 |  | Renames: `included_iff` to `inc_iff`, `creditBound_included` to `creditBound_inc`. Rocq annotations removed. |
| `Bank.lean` | +17 −74 |  | Renames: the four lemmas `*_included` to `*_inc`. Rocq annotations removed. |

## 8. `BaseLogic`

All changes are on `agent/machine`. The layer has two parts.

The first part is the logic library: updates, credits, invariants and ghost state in any universe.
Its changes are renames, two files moved from the examples, and three new files (`BigOp.lean`,
`LaterPersistent.lean`, `CInvariants.lean`).

The second part is the obligation model, from `Obligation.lean` to `Model.lean`. Read
`docs/model.md` first, then `docs/activity.md` for crashed threads and `docs/fairness.md` for
fairness witnesses. Three things are new in the model: the bill of a thread as ghost state, the
nodes of crashed threads, and fairness witnesses with the counts of their assumptions.

Judgment: read `Model/OForest.lean`, `Model/OFair.lean`, `Model/MUpd.lean` and `Model/OPreds.lean`
in full, and skim the rest. Program proofs see the model only through the interface of section 9.

Tests: `LantanaTest/Credits.lean`, `FUpd.lean`, `IrisIdioms.lean`, `Model.lean`, `OSat.lean`,
`OWit.lean`, `OForest.lean`, `OFair.lean`, `OPreds.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `BigOp.lean` | new +81 |  | Two facts on big separating conjunctions over maps that Iris-Lean does not state: `bigSepM_skolem` chooses the witnesses of an existential as one function, and `bigSepM_insert_acc_2` takes two entries out and puts them back changed. |
| `LaterPersistent.lean` | new +81 |  | With transfinite step indices a later commutes with neither `∗` nor `∃`. Two cases hold anyway: `later_sep_persistent_right` and `later_exists_timeless_pers`, with the instance `later_exists_auth_own` for the authority of a monotone list. |
| `RUpd.lean` | +30 −90 |  | Renames to Iris-Lean's suffixes: `_l` and `_r` to `_left` and `_right`, `rupd_idemp` to `rupd_idem`, `except_0_rupd` to `except0_rupd`. Rocq annotations removed. |
| `LaterCredits.lean` | +77 −122 |  | `ALC` is renamed `alc`, with its rules and proof-mode instances. New: `uPred_bi_lc`, `lc_eq` and `uPred_bi_bupd_lc`, which give Iris-Lean's credits `£ n` over Lantana's update. |
| `FUpd.lean` | +51 −98 |  | `uPred_fupd` is renamed `uPredFUpd` and `ALCb` is renamed `alcIf`. The three lemmas `lc_fupd_*` are gone and the instance `uPred_bi_fupd_lc` is new. Check: the instance states what the three lemmas did. |
| `GhostMapP.lean` | moved +47 −47 |  | Moved from `Lantana/Examples/`. Ghost maps with values in any universe. `ghostMapP_auth` and `ghostMapP_elem` are renamed `ghostMapPAuth` and `ghostMapPElem`, with their lemmas. |
| `LockLevel.lean` | moved +10 −12 |  | Moved from `Lantana/Examples/`. The ghost state of the levels of the ticket locks. Two renames: `lockLevelLb_of_lockLevel`, `lockLevel_lockLevelLb_valid`. |
| `MonoListP.lean` | +63 −63 |  | Renames: `MonoListGP` to `MonoListPG`, and `auth_own`, `lb_own`, `idx_own` with their lemmas to `authOwn`, `lbOwn`, `idxOwn`. |
| `Invariants.lean` | +76 −113 |  | Renames: `own_inv` to `ownInv`, `except_0_inv` to `except0_inv`, and the suffixes `_l`, `_r` to `_left`, `_right`. Rocq annotations removed. |
| `Obligation.lean` | +90 −345 |  | Forty declarations on pointwise relations of maps moved to `Prelude/NatMap.lean`. The relations that stay are capitalised: `Progress`, `Discharge`, `Step`, `Keep`, `Alloc`, `CondStep`, `CondProgress`. |
| `Satisfiable.lean` | +39 −68 |  | Renames (`sat_impl` to `sat_imp`, `sat_ALC` to `sat_alc`, and six more) and one new law, `sat_except0`. |
| `CInvariants.lean` | new +266 |  | Cancelable invariants: `cinv N γ P` is `inv N (P ∨ own γ 1)`. It is Iris-Lean's `CInvariants` instantiated again over Lantana's `inv`. Check: the statements are the original's. |
| `InvHeap.lean` | +26 −60 |  | Renames: `invHeapPreS` to `InvHeapGpreS`, `invHeapGS` to `InvHeapGS`. Rocq annotations removed. |
| `Model/MapBigOp.lean` | +25 −22 |  | Follows the rename of `mapForall2` to `MapForall2`. |
| `Model/ModelHistory.lean` | +84 −134 |  | `eventLe` is renamed `EventLe`. Three lemmas on lists moved to `Prelude/List.lean`. |
| `Witness.lean` | +60 −85 |  | The steps and relations of witnesses are capitalised (`Progress`, `Step`, `CondStep`, `Mono`), and `ndLe` is renamed `NoDischargeLe`. |
| `ModelRel.lean` | +117 −133 |  | The round relations get full names: `ndf` and `lef` become `NoDischarge` and `StayOrStep`; `owitRel` and `owitInv` become `OWitRel` and `OWitInv`. Twenty-seven declarations renamed. |
| `Forest.lean` | +198 −267 |  | The pure forest. Four renames (`Live`, `ChownRel`, `owned_insert_delete`, `noDischarge`); the other changed lines follow the names of the files above. |
| `Model/OSat.lean` | +186 −305 |  | Renames of `*_mon` to `*_mono`. Rocq annotations removed. |
| `Model/OForest.lean` | +809 −494 |  | The forest invariant is now `oforest Ω tc crashed`. New: the bill of each thread as ghost state (`bill`, `billAuth`, `parBill`, `BillMap`) and the nodes of crashed threads (`node`, `crashedInv`). `forestPiece` and `forestNode`, with their stepped and moved forms, are gone. Read in full. |
| `Model/OInv.lean` | +14 −30 |  | Rocq annotations removed and names followed. No declaration is added or removed. |
| `Model/OWit.lean` | +81 −120 |  | Renames of `*_mon` to `*_mono`. Rocq annotations removed. |
| `FairWitness.lean` | new +162 |  | The pure part of fairness witnesses. A witness waits with a natural bound above the counter of its assumption, or is granted. `Move` is a step, `Extends` a round that adds witnesses, and `FairInvLb` the lower bound that adequacy keeps. |
| `Model/OPredsBase.lean` | +121 −128 |  | Two new lemmas, `collectFuels_insert` and `collectFuels_decr`; the other changed lines follow renames. |
| `Model/OFair.lean` | new +803 |  | The ghost state of fairness witnesses. The grants of every assumption are counted: `counts` and `count` are the user's half of the exact counts, `granted` a lower bound. A witness records the count at its allocation and its bound. The invariant is `ofair FW`. Read in full, with `docs/fairness.md`. |
| `Model/MUpd.lean` | +365 −258 |  | `ModelGS Idx` indexes the fairness assumptions. `modelInterp` takes the fairness witnesses and the set of crashed threads, and a round of `mupd` may add fairness witnesses. New: `mcrash`, `mprog_run`, `mphys_run`. Read in full. |
| `Model/OPreds.lean` | +533 −303 |  | New: `thActive`, the updates of the bill (`bill_kids_subset_mupd`, `bill_resync_mupd`, `bill_erase_discharged_mupd`), the rank of a forest (`kids_rank_mupd`), the allocation of a fairness witness (`fair_alloc_mupd`), and the rounds of a step with crashes and forks. Read in full. |
| `Model.lean` | +8 −5 |  | Aggregator, with the overview of the model's modules. |
| `Lantana/BaseLogic.lean` | +5 −0 |  | Aggregator: imports the five new or moved modules. |

## 9. `ProgramLogic`

Read `docs/program-logic.md` first.

On `agent/machine` the layer takes Iris-Lean's language classes in place of its own copies. It adds
crashed threads, steps that emit events, and fairness assumptions that a language declares, and it
gains the lifting lemmas in several shapes. `agent/fuel-study` adds four lifting lemmas with a model
update in front of the step, in `Lifting.lean` and `OwnedActions.lean`.

Judgment: `OblForest.lean` is the interface that every program proof uses, so read each new
statement there. `WeakestPre.lean` holds the definition of the logic.

Tests: `LantanaTest/Notation.lean`, `OblForestRules.lean`, `FairRules.lean`, `WeakestPre.lean`,
`Registry.lean`, `OwnedActions.lean`, `LiftingShapes.lean`, `Custody.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `EctxLanguage.lean` | deleted −329 |  | Lantana's copy of the languages with evaluation contexts; Iris-Lean's `EctxLanguage` replaces it. |
| `EctxiLanguage.lean` | deleted −168 |  | Lantana's copy of the languages with context items; Iris-Lean's `EctxItemLanguage` replaces it. |
| `Trace.lean` | deleted −160 |  | Thread pools, traces with the scheduled thread at each position, and behaviors. `Temporal/Trace.lean`, `Temporal/ThreadSystem.lean` and `Configuration.lean` replace it. |
| `Language.lean` | +65 −256 |  | Now only Lantana's additions to Iris-Lean's language interface: the class `Crash` of the crashed threads of a language, `Stuckness.MaybeReducible`, and instances for evaluation contexts. Thirty-three declarations are gone in favour of Iris-Lean's. Check `Crash`: it is what a language adds. |
| `Notation.lean` | +8 −9 |  | The Rocq annotations are removed and two lines are wrapped. |
| `Configuration.lean` | new +392 |  | `Cfg`, the step of a thread `ThreadStep` and the trace step `TraceStep`, indexed by the events they emit. `EventCfg` is a position of a run and `Trace.events` the events so far. Crashed and active threads, the thread-system instances, `Cfg.active_convex`, and fair scheduling as weak fairness (`Cfg.sched_strongFair_iff_weakFair`). |
| `Fairness.lean` | new +107 |  | `Fairness.Assumptions Idx Expr State`: the fairness assumptions that a language declares. `hold` is their conjunction; `counters`, `move` and `Ungranted` describe a step; `NeverGranted i e₁` says that no step of thread `i` from `e₁` is a granted attempt. |
| `HistoryInterp.lean` | +151 −99 |  | Each entry of the history has the events of the step into it (`histEvents`). New: the snapshot of a prefix, `histLb`. The state interpretation of a language receives the events so far. |
| `TemporalRegistry.lean` | +58 −102 |  | Renames: `regWf` to `RegWf`, `regRegister` to `reg_register`. Rocq annotations removed. |
| `TemporalClass.lean` | +25 −27 |  | Follows `ModelGS Idx` and the history with events. No declaration is added or removed. |
| `OblForest.lean` | +779 −374 |  | The sealed interface of the model. Ninety-three declaration names are new. Among them: `Th.active`, `Th.carriers`, the bill `Par.bill`, and the predicates of fairness witnesses `Fair.counts`, `Fair.count`, `Fair.granted`, `Fair.wit`, `Fair.cred`, `Fair.fuels`. `parBelow` and `parLe` become `Par.below` and `Par.le`. Read the new statements. |
| `OblForestRules.lean` | +1051 −421 |  | The derived rules. New: `OblIds.exists_max_rank` and `OblIds.exists_leaf`, the discharge of a whole forest `Obl.discharge_forest`, the rules of fairness witnesses, and the nodes `Th.nodes` that physical steps hand in and out. About forty names changed (`Obl.fuel_mult` to `Obl.fuel_mul`, `mupd_idemp` to `mupd_idem`). |
| `WeakestPre.lean` | +226 −269 |  | `lWP` is defined under the declared fairness assumptions and structured as Iris-Lean's `TotalWeakestPre`: `lwpStep` and `lwpPre` become `lwp.step` and `lwp.pre`. New: the custody of the state interpretation, `lwp_stateInterp_mupd` and `lwp_stateInterp_mupd_gen`. Check `lwp.step`: it defines the logic. |
| `Lifting.lean` | +766 −196 | +155 −29 | `agent/machine`: `lwp_lift_step_gen` takes the counts of the assumptions that a step grants. Forms for steps that grant nothing, for crashed threads (`KeepsCrashed`), over the state interpretation (`_si`, `_si_late`) and in the shape of Iris's `wp_lift_step` (`_later`). `agent/fuel-study`: three forms `_mupd` with a base model update in front of the step; the forms without the suffix are now their corollaries. |
| `EctxLifting.lean` | +100 −87 |  | The lifting lemmas with base steps and base reducibility, for an Iris-Lean `EctxLanguage`. Restated after `Lifting.lean`. |
| `OwnedActions.lean` | new +423 | +50 −11 | `Fairness.OwnedActions`: actions that a language declares as data, each owned by a thread. `toAssumptions` gives the declared assumptions; `hold_of_strongFair` and `hold_iff_strongFair` relate them to strong fairness. The lifting lemmas in owned forms. `agent/fuel-study` adds `lwp_lift_step_or_crashed_later_owned_mupd`. |
| `Lantana/ProgramLogic.lean` | +3 −3 |  | Aggregator: three imports removed, three added. |

## 10. `Trace`

All changes are on `agent/machine`. Read `docs/adequacy.md` first, then `docs/crash-registry.md`.

The generic part of the layer moved to `Lantana/Temporal`. What stays is adapted to runs with
events, crashed threads and declared fairness assumptions. The crash registry is new: four files of
about 1,900 lines.

Judgment: read the statements of `Adequacy/Temporal.lean` and `Adequacy/Safety.lean`, the new rules
of `TemporalFormulaRules.lean`, and `CrashRegistry/` in full. Skim the files whose remark reports
renames.

Tests: `LantanaTest/TrSpec.lean`, `TrSpecModel.lean`, `Guarantee.lean`, `GuaranteeInfer.lean`,
`TemporalFormula.lean`, `StatementForms.lean`, and the end-to-end tests `Events/`, `Crash/`,
`CrashRegistry/` and `CrashGroup/`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `TraceProp.lean` | deleted −131 |  | Trace properties over Lantana's configurations. `Temporal/Trace.lean` holds the generic form and `StateAtom.lean` the atoms. |
| `TracePropRules.lean` | deleted −336 |  | `Temporal/TracePropRules.lean` holds the rules, for any type of configurations. |
| `FairScheduling.lean` | deleted −157 |  | `Temporal/Fairness/Scheduling.lean` and `Temporal/Fairness/FairLabel.lean` replace it. |
| `StateAtom.lean` | new +63 |  | The atoms of Lantana's trace properties: `TrProp.stateEvents`, a predicate on the state, the events so far and the thread pool, and its case `TrProp.state`, which ignores the events. |
| `TrIProp.lean` | +55 −67 |  | Renames: `all` and `ex` to `«forall»` and `«exists»`. The file follows the generic traces. |
| `Adequacy/Alloc.lean` | +27 −30 |  | `adequacy_alloc_names` follows the ghost state of the model. No declaration is added or removed. |
| `Adequacy/Step.lean` | +120 −123 |  | Six renames: `oblsDrop` to `ObligationsDrop`, `oblsThreadActive` to `ObligationsThreadActive`, and their lemmas. |
| `TrSpec.lean` | +146 −193 |  | Renames (`all`, `ex` to `«forall»`, `«exists»`; the suffixes `_l`, `_r` to `_left`, `_right`). New: the atom `stateEvents`, with `stateEvents_complete` and `ext_stateEvents`. |
| `TrSpecFixpoint.lean` | +187 −240 |  | Ten renames to the same suffixes (`mono_forall`, `nu_unfold_left`). |
| `Guarantee.lean` | +285 −208 |  | `Guar` is renamed `guar`. `HistTrace` relates a history with events to a trace. New classes of state facts: `StateEventsFact`, and the forms under `◇`, `StateFactExcept0` and `StateEventsFactExcept0`. |
| `Adequacy/RunStep.lean` | +231 −209 |  | `run_step` simulates one step of a fair behavior with events, with the fairness witnesses above the counters of the declared assumptions. `TraceState.notStuck` becomes `Cfg.NotStuck`. Read the statement. |
| `GuaranteeRules.lean` | +239 −160 |  | New rules: `guar_false`, the atoms of the state and the events (`guar_stateEvents`, `guar_stateEventsFact`, and the forms `_except0`), implications with an atom as antecedent (`guar_imp_state`, `guar_imp_stateEvents`), and `histLb_record`. |
| `TemporalFormula.lean` | +111 −164 |  | Follows the registry and the model. No declaration is added or removed. |
| `TemporalFormulaRun.lean` | +191 −180 |  | Eleven renames to snake case: `regCheck` to `reg_check`, `alwaysRun` to `always_run`, `untilRun` to `until_run`. |
| `UntilChain.lean` | +52 −78 |  | Three renames: `UchainLogWf` and its two lemmas. |
| `Adequacy/Temporal.lean` | +169 −102 |  | Theorem 1, `lwp_adequacy_temporal`, over runs with events and under the declared fairness assumptions. New: `lwp_adequacy_temporal_si_late`, which asks for the state interpretation after it hands out the initial pieces. Read the statements. |
| `TemporalFormulaRules.lean` | +797 −237 |  | Thirty-eight new rules. Access to an assigned until and the record of a discharged one. Discharge with the invariant open, for one until, a set and a forest (`untilIGuar_discharge_opened_forest`). An until taken apart into its share and its persistent part (`untilIGuar_split`, `untilIGuarPers_*`); the crash registry stands on this group. |
| `Adequacy/Safety.lean` | +333 −103 |  | Safety with crashed threads: no thread is ever stuck, and a terminated initial thread satisfies its postcondition (`Cfg.IfTermVal`). New: `lwp_adequacy_temporal_safety`, `lwp_adequacy_temporal_notStuck`, and a form `_si_late` of each theorem. |
| `CrashRegistry/Basic.lean` | new +1143 |  | The registry: one always formula for each group of threads that one step can crash together. `Spec` and `Readings`, allocation, registration, opening, and the guarantee. The largest new file of the layer; read with `docs/crash-registry.md`. |
| `GuaranteeInfer.lean` | +172 −208 |  | Renames (`guarOf_exists`, `guarOf_forall`; the examples `ex_*` become `example_*`). New: `intoGuar_stateEventsFact`. |
| `TrSpecModel.lean` | +38 −38 |  | One rename, `mu_unfold_right_guarded`. The file follows `ModelGS Idx`. |
| `CrashRegistry/Crash.lean` | new +270 |  | The crash of a group. The killer holds `members γ js`. `crash_acc` takes the nodes and the promises' shares out of the opened registry, and `crash` discharges the whole forest in one model update. `crash_open`, `crash_close` and `crash_close_si` are the shapes around a step. |
| `CrashRegistry/Operations.lean` | new +431 |  | The members' operations on an opened registry: `promise_create`, `promise_create_true`, `promise_discharge`, `promise_discharge_drop`, `promise_discharge_mupd`, `promise_acc`, `promise_move`, `member_add`, `member_end`. |
| `CrashRegistry/Traces.lean` | new +56 |  | Response properties from a group's reading, with no ghost state in the statement: `eventually_of_spec` at one position and `leadsTo_of_groups` across the groups of a run. Items 4 and 5 of the ToyMach theorem come from these. |
| `GuaranteeRec.lean` | +70 −98 |  | Follows renames. No declaration is added or removed. |
| `GuaranteeSaved.lean` | +26 −34 |  | Follows renames. No declaration is added or removed. |
| `CrashRegistry.lean` | new +10 |  | Aggregator of the crash registry. |
| `Lantana/Trace.lean` | +2 −3 |  | Aggregator: three imports removed; `StateAtom` and `CrashRegistry` added. |

## 11. `HeapLang`: the language and its logic

All changes are on `agent/machine`. See `docs/program-logic.md`, §4 and §5, and `docs/fairness.md`.

The language keeps its behaviour: labels and `chooseNat`, no events, no crashed thread. It becomes
an instance of Iris-Lean's `EctxItemLanguage`, and a program may declare which `chooseNat` is fair.

Tests: `LantanaTest/HeapLang/Language.lean`, `Laws.lean`, `FairnessDecl.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Syntax.lean` | +28 −119 |  | Renames of `loc_add_*` to `Loc.add_*`. Rocq annotations removed. |
| `Notation.lean` | +31 −28 |  | Renames: `unexpBinop`, `unexpUnop` to `unexpBinOp`, `unexpUnOp`. |
| `Semantics.lean` | +34 −79 |  | The state predicates are capitalised: `PointsToSat`, `ThreadExprSat`, `FreedSat`. Rocq annotations removed. |
| `Instances.lean` | +70 −108 |  | HeapLang as an Iris-Lean `EctxItemLanguage`, with no events (`events_eq_nil`) and no crashed thread (`instCrash`, `not_crashed`). The lemmas on the values of base steps are renamed. |
| `Fairness.lean` | new +141 |  | `FairChoices Idx`: the fair choices that a program declares, each a thread's `chooseNat` granted by some results. `toAssumptions` derives the declared assumptions, and `hold_iff_strongFair` relates them to strong fairness. `MovesAt` gives the moves of a `chooseNat` step. |
| `PrimitiveLaws.lean` | +290 −240 |  | The primitive laws under the program's fair choices. New: `lwp_chooseNat_gen`, `lwp_chooseNat_fair`, `lwp_chooseNat_count`, and `lwp_heap_step_of_ungranted` for the steps that grant nothing. Four helpers are gone. |
| `ProofMode.lean` | +87 −163 |  | The step tactics find the fuel on the bill: `findKidsFuel` becomes `findBillFuel`. Three helper lemmas are gone. |
| `TemporalLaws.lean` | +24 −30 |  | One rename, `state_pointsToSat_freedSat`. |
| `Lantana/HeapLang.lean` | +8 −5 |  | Aggregator, with the overview of the directory. It imports `Fairness`. |

## 12. `HeapLang`: the examples

`agent/machine` moved the examples from `Lantana/Examples/` to `Lantana/HeapLang/Examples/`;
`agent/fuel-study` does not touch them. Git pairs each moved file with its source, except three that
it reports as a deletion and an addition, because less than half of their lines are the same.

The same changes recur in every file:

- The Rocq annotations are removed.
- The namespaces of invariants get full names: `N` becomes `flagN`, `Na` becomes `alwaysN`.
- `*_impl` becomes `*_external_subset`. The end-to-end theorems are named `adequacy`,
  `safety_adequacy` and `liveness_safety` inside the namespace of the example.
- An end-to-end theorem is about a behavior of the thread system of runs,
  `Trace (EventCfg Exp State Empty)`, under `fairScheduling` and the declared assumptions. The
  declared assumptions are empty in every example but the coin.

`Coin.lean` is the only new example.

Judgment: read `Coin.lean` and one client, for instance `FlagClient.lean`, in full. For the others,
compare the statements of the end-to-end theorems before and after.

Tests: `LantanaTest/HeapLang/Examples*.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Lantana/Examples.lean` | deleted −31 |  | The aggregator; `Lantana/HeapLang/Examples.lean` replaces it. |
| `Lantana/Examples/World.lean` | deleted −188 |  | Deleted here; it continues as `World.lean` below (34% of the lines are the same). |
| `Lantana/Examples/NonstrictMove.lean` | deleted −205 |  | Deleted here; it continues as `NonstrictMove.lean` below (41%). |
| `Lantana/Examples/TicketLock2Client.lean` | deleted −372 |  | Deleted here; it continues as `TicketLock2Client.lean` below (49%). |
| `ExtendedInt.lean` | moved +20 −33 |  | Integers extended with `±∞` and the comparison `lt`. One rename, `LtRel`. |
| `Flag.lean` | moved +115 −137 |  | The flag: `0` until it is set to `1`, with `wait` fair by induction on the witness layer. Namespaces renamed; `flagTrSpec_impl` becomes `flagTrSpec_external_subset`. |
| `Lib.lean` | moved +39 −50 |  | Lemmas shared by the examples. `init_threads` is new; two helpers are gone. |
| `FlagStable.lean` | moved +112 −141 |  | The flag whose set state is an invariant of its own, so that the guarantee says it stays `1`. Namespaces renamed. |
| `Handoff.lean` | moved +103 −106 |  | A handoff cell with a higher-order specification of tasks. Namespaces renamed; `guar_exHandoff` becomes `guar_exists_handoff`. |
| `Nondet.lean` | moved +69 −71 |  | Waits nested to a depth chosen by `chooseNat`: the only use of an infinite layer. No declaration is added or removed. |
| `TicketLock.lean` | moved +356 −408 |  | The ticket lock that can be deleted (§7.1 of the paper), 2,029 lines. Eleven renames of namespaces and lemmas; the other changed lines follow the interface. |
| `TicketLock2.lean` | moved +162 −210 |  | The starvation-free ticket lock. Six renames; `fairLockSf` becomes `fairLockStarvationFree`. |
| `Queue.lean` | moved +232 −254 |  | The queue protected by a ticket lock (§7.2). Three renames. |
| `TicketLockMono.lean` | moved +251 −319 |  | The ticket lock whose guarantee records that `next` never decreases. Six renames. |
| `TaskQueue.lean` | moved +142 −148 |  | The task queue with a forked worker (§7.3). `taskQueue_release_progress` becomes `release_progress`. |
| `World.lean` | new +210 |  | The closed world of the adequacy corollaries, now `ExFairGF Idx` at the index type of the declared assumptions (`ExGF` at `Empty`), with slots for the bill map and the fairness witnesses. |
| `CertDischarge.lean` | moved +111 −113 |  | A test of the adequacy proof: a commitment discharged in the pre-step modality of a store. The end-to-end theorems are renamed. |
| `FlagClient.lean` | moved +147 −142 |  | One thread sets the flag and another waits for it. The reference client: `pre`, `init`, `adequacy`, `safety_of`, `safety_adequacy`, `liveness_safety`. |
| `FlagFork.lean` | moved +115 −110 |  | The program `main` of §2 of the paper: a flag set by a forked thread. Three renames. |
| `HandoffClient.lean` | moved +149 −143 |  | The program `handoffMain` of §5.2. The end-to-end theorems are renamed. |
| `NonstrictMove.lean` | new +216 |  | A move below an obligation of the same layer is unsound: a loop that never pays, and its refutation. |
| `Paradox.lean` | moved +183 −204 |  | The rule without credits is unsound: two loops prove that eventually `False`. The schedule `sched` is gone and `loopRun_traceStep` is new, since a run carries no thread label. |
| `TaskQueueClient.lean` | moved +189 −184 |  | The reentrant task of §7.3. The end-to-end theorems are renamed. |
| `TicketLock2Client.lean` | new +377 |  | A client that exports the starvation freedom of the lock through a commitment. |
| `Coin.lean` | new +319 |  | Thread `0`'s `chooseNat` is the program's one fair choice, granted when it returns `0`. `waitZero` flips until `0`, and the flag client whose writer waits for `0` twice is live under fair scheduling and the coin's strong fairness. It is the worked example of `docs/fairness.md`. |
| `FlagStableClient.lean` | moved +136 −132 |  | `FlagClient` over the stable flag. One rename. |
| `HandoffFlagStableClient.lean` | moved +147 −141 |  | `HandoffClient` over the stable flag. One rename. |
| `TaskQueueFlagStableClient.lean` | moved +177 −175 |  | `TaskQueueClient` over the stable flag. Two renames. |
| `Lantana/HeapLang/Examples.lean` | new +30 |  | Aggregator of the examples. |

## 13. `ToyMach`

Read `docs/toymach.md` first.

ToyMach is new on `agent/machine`: a power thread and, in each era, two harts and one device, which
crash together at a power cut. It is the first language other than HeapLang, and it uses events,
crashed threads, owned fairness assumptions and the crash registry together.

`agent/fuel-study` changes how the machine pays, in ten files. Every instruction ends at a boundary,
a jump to the next label, which the proof pays. The entry of a thread in the ledger pays the
instructions that move on, a hart's blocked store included.

The files fall into four groups:

- the language and its runs, with no logic: `Lang.lean` to `SpecNoStuck.lean`;
- the ghost state and the rules: `Resources.lean` to `RulesAt.lean`;
- the proofs of the threads: `EraCut.lean` to `Programs.lean`;
- the theorem: `Safety.lean` and `Liveness.lean`.

Judgment: the first group and the statement of `toy_theorem` say what is proved, so read them in
full.

Tests: `LantanaTest/ToyMach/`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Lang.lean` | new +207 | +35 −12 | The language: the expressions of the power thread, a hart and the device, the state of an era, the steps and their events. `agent/fuel-study`: the code has one instruction at each of eight labels, followed by the jump to the next label, and a hart's program starts with a jump. |
| `Prog.lean` | new +88 | +33 −1 | `Prog.Below`: what is left of a program after an instruction that moves on; the order is well-founded. `agent/fuel-study` adds `DevProg.Below` for the device's two program points, and `below_or_of_devStep`. |
| `Step.lean` | new +351 |  | The step of each kind of thread as an `iff` to rewrite with, a hart's step by instruction and the device's by arm, and what a step emits and forks. |
| `Shape.lean` | new +251 |  | `Shape tp σ`: the pool is the power thread followed by the three threads of each generation powered on. It holds initially and every step keeps it. |
| `Spec.lean` | new +238 |  | The trace properties of the theorem, over the language and the trace definitions only. The events are eras of `powerOn`, bytes, `powerOff`, and the bytes of every era are a prefix of `1, 2`. Read in full. |
| `Runs.lean` | new +204 |  | Facts of the machine's behaviours that need no logic, stated with the trace operators. No step lowers the generation; a step from a live era keeps it live, or is the cut. |
| `SpecBytes.lean` | new +33 |  | Item 5 as a trace property with no ghost state: whenever era `g` is live and has sent more than `n` bytes, eventually it has emitted more than `n` bytes or the power is off. |
| `BytesLive.lean` | new +115 |  | Item 5 on a behaviour, from the trace reading of the device's promises, by induction on the bytes not yet emitted. |
| `Crash.lean` | new +266 |  | The crashed threads under the toy's `Crash` instance. A step of a hart or of the device keeps the statuses, the power thread is crashed wherever it is, and the cut crashes the three threads of the current generation. |
| `Fairness.lean` | new +421 |  | The declared assumptions, three families of actions, each owned by a thread: a store becomes visible to a hart at a load, a hart at a store progresses, the device at its loop head takes its pop arm. Read the three actions: they are hypotheses of the theorem. |
| `SpecNoStuck.lean` | new +28 |  | Item 1 as a trace property: always, no thread of the pool is stuck. It is stated apart because `Cfg.NotStuck` is defined in the adequacy layer. |
| `Resources.lean` | new +1158 | +479 −61 | The ghost state and the state interpretation, a ledger with an entry for each thread. `agent/fuel-study`: a hart's entry holds the count of its own progress assumption (`ThOwns`) and pays a blocked store; the units `hartUnit` and `hartLarge`; the package of a hart's witness (`hartFair`, `hartFair_refresh`); the device's entry holds fuel at the rank of its program. |
| `BaseLemmas.lean` | new +770 | +287 −102 | The weakest preconditions `wpHartAt`, `wpDevAt` and `wpPower`, and the base lemmas from the lifting lemmas. `agent/fuel-study`: `wpHartAt` holds every count but the hart's own progress count; new `lwp_step_gen_mupd`, `wpHartAt_congr`, `hart_not_enabled`. |
| `EraRegistry.lean` | new +580 | +3 −4 | Each era is a group of the crash registry, and the power thread is its killer. Three kinds of promise: `FlagStored`, `SecHalted`, and the device's standing promise `devPops m`. `agent/fuel-study`: three lines of one proof. |
| `Rules.lean` | new +384 |  | One rule for each instruction of a hart and each program point of the device, at any counts and the empty bill. A rule that takes a fragment of the mirrors has a form `_acc` that opens invariants. |
| `World.lean` | new +350 |  | The closed world `ToyGF` of 31 slots, the allocation `toyGS_alloc`, and `toy_adequacy`, the adequacy theorem at the toy. |
| `Invariants.lean` | new +400 |  | The invariants of the safety properties: `sendInv` for each era, on what was sent and emitted, and the always formula `resvAlways` on the reservation. |
| `RulesAt.lean` | new +809 | +245 −118 | The rules at exact counts and a bill, for the proofs that wait. `agent/fuel-study`: `wpHartAt_store_acc` replaces `wpHartAt_store_wit_acc`, since the ledger pays a blocked store; the fuel of a lap of boundaries (`lapFuels`, `lapMeasure`, `lapPackage`, `lap_refill`, `lap_fair_refill`). |
| `EraCut.lean` | new +168 |  | The power cut on the era's registry: the cut crashes the era's three threads, and the registry hands the power thread what discharges their promises (`wpPower_cut_era`). |
| `Wait.lean` | new +248 | +78 −60 | The secondary's wait for the flag: each stale load gives a credit to a fairness witness of the visibility of store `1`. `agent/fuel-study`: the witness's package pays the three boundaries of the next lap, and `spin_exit` is the way from the exit to the halt. |
| `Device.lean` | new +280 | +32 −34 | The device with its standing promise, discharged and made anew at every pop (`dev_spec_era`). `agent/fuel-study`: adapted to the device's entry, which holds fuel at the rank of its program. |
| `Harts.lean` | new +553 | +188 −166 | `primary_spec` and `secondary_spec`, with their promises and the invariant on the flag. `agent/fuel-study`: the reserves `primaryReserve` and `secondaryReserve` pay the boundaries, and `wpHartAt_discharge` discharges a promise in front of an instruction. |
| `Programs.lean` | new +184 |  | The power thread (`power_spec`), which runs the threads of each era with their promises, and the start `toy_start`, the premise of `toy_adequacy`. |
| `Safety.lean` | new +44 |  | The two safety items on traces, from the reading of the global formula: the events are well formed, and the primary never holds the reservation. |
| `Liveness.lean` | new +192 | +25 −13 | Items 4 and 5 from the readings of the eras' groups, then `toy_theorem` with its five items, `toy_theorem_of_strongFair` and `toy_corollary`. `agent/fuel-study`: the corollary follows from the lemma `eventually_plain_of_live`. Read the statements. |
| `Lantana/ToyMach.lean` | new +52 |  | Aggregator, with the overview of the directory. |

## 14. `Budget/Core`

New on `agent/fuel-study`. Read `docs/budget.md`, §1 to §6, first; `docs/budget-questions.md` lists
what is open.

A specification asks one assertion, `Budget.unit G L d`, where it used to ask fuel of a measure that
the prover chose. The core is generic in the language, and `scripts/check-imports.sh` treats it as a
layer of its own. The first four files are pure definitions and tactics; `Fund.lean` and `Gas.lean`
hold the rules.

Judgment: read `Fund.lean` and `Gas.lean` in full, 550 lines together.

Test: `LantanaTest/Budget.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Layer.lean` |  | new +132 | The tactics `layer_lt` and `layer_le`, which prove the comparisons of layers that the rules ask: a hypothesis, numerals and `succ`, a numeral and `ω`, and chains through hypotheses. |
| `Measure.lean` |  | new +77 | The order of measures, `μ₁ < μ₂` and `μ₁ ≤ μ₂`, compared at every layer. The depths of functions and the sizes of code are compared with it. |
| `Depth.lean` |  | new +97 | The depth of a function is a measure above the depths of the functions it calls (`Depth.above`); the gas of its body is of a depth between them (`Depth.inner`). `Depth.unit` is the measure that a spec asks for each obligation of the bill. |
| `Cost.lean` |  | new +203 | `Budget.Cost` describes what a piece of code needs: steps, calls, loops and waits. `Cost.measure` pays it. `Cost.measure_le_unit`: the unit of a depth pays every cost whose calls are of lower depths. Check this statement: the framework rests on it. |
| `Fund.lean` |  | new +347 | `Budget.fund`, `Budget.unit`, `Budget.paid` and `Budget.seed`, with `Budget.pay` from a unit to a paid cost. The rules by family: parts of a bill (`_subset`, `_union`, `_insert`), layers, waits (`_wait_ind`, `_fair_ind`), forks (`unit_fork`), and new obligations (`new_paid`). |
| `Gas.lean` |  | new +202 | `Budget.gas G L d μ` holds a unit for each step of code of a size below `μ`, and `Budget.clock` pays one pass of a loop for each step down a rank. `enter`, `enter_wait`, `enter_wait_gas` and `enter_loop` start a function. `gas_step` is a corollary of `gas_pay`. |
| `Lantana/Budget/Core.lean` |  | new +12 | Aggregator of the core. |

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

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Size.lean` |  | new +55 | `Exp.size e` counts the nodes of `e` that are not values or variables. The gas tactics choose the sizes they record with it; no rule depends on it. |
| `ProofMode.lean` |  | new +468 | `tac_gas_step` and the tactics `gas_step`, `gas_pures`, `gas_fuel`, `gas_unit`: a step, the fuel of a step rule or the unit of a call is taken from the gas of the thread's bill. A bill that is an insertion or a union is paid by one gas for each part. |
| `Lantana/Budget/HeapLang.lean` |  | new +8 | Aggregator of the HeapLang part. |
| `Examples/ExtendedInt.lean` |  | new +45 | `lwp_lt` with a unit: `lt` has a depth and holds with funds of every layer. |
| `Examples/Flag.lean` |  | new +290 | `init`, `set` and `wait` each have a depth. `wait` holds with funds of the layers above the flag's obligation, and a new flag carries one unit of fuel at its layer. The first port; start here. |
| `Examples/FlagStable.lean` |  | new +307 | The stable flag with units. The code is `Flag`'s, so the depths are `Flag.Budgeted`'s. |
| `Examples/Handoff.lean` |  | new +376 | The handoff at a layer `ℓ`, for tasks of a depth `d`. A task asks a unit of the depth `d` at a layer below `ℓ`; inboxes and containers are obligations of the layer `ℓ` with one unit of fuel. The invariant is restated with this fuel. |
| `Examples/Nondet.lean` |  | new +272 | `nest x n` holds with funds at the layers from `2 n` up, and `nondet` at the layers from `ω` up. The obligation of a pass's flag pays the forked thread that sets it. |
| `Examples/TicketLock.lean` |  | new +1331 | The four specifications of the lock that can be deleted. The next owner's unlock obligation holds one unit, so the lock invariant and `isFairLock` are restated. The loop of `acquire` is a clock on the tickets ahead, with a wait for each holder. The largest port, 1,332 lines. |
| `Examples/TicketLock2.lean` |  | new +623 | The starvation-free lock. `acquire` has its funds at a layer at or above `ℓ + ω` for a lock of the level `ℓ`, and runs the spin as a call at the layer of its ticket. |
| `Examples/Queue.lean` |  | new +898 | The queue against `TicketLock.Budgeted`, with the lock at `lockLayer`. The invariant stores a paid cost of one step for each move of an element, and `dequeue` returns the new obligations with a seed and a cost that the caller chooses. |
| `Examples/TicketLockMono.lean` |  | new +1238 | The lock with a monotone `next`. The invariant holds the holder's part of `TicketLock.Budgeted`, so it and `isFairLock` are restated; `acquire` is that of `TicketLock.Budgeted` with the mono cell. |
| `Examples/TaskQueue.lean` |  | new +461 | The task queue against `Queue.Budgeted`, for tasks of a depth `d`, a parameter of the queue. `worker_spec` renews the worker's inbox on each pass. |
| `Examples/CertDischarge.lean` |  | new +269 | The main thread with a unit. Its two obligations are created with their seeds, so `mainRes` and `main_pre` name no measure. |
| `Examples/FlagClient.lean` |  | new +343 | The writer at the layer `0` and the reader at `1`. The obligations are created with `Budget.seed`, so `clientRes` and `pre` name no measure. The first end-to-end corollary with units. |
| `Examples/FlagFork.lean` |  | new +306 | The main thread's funds are at a layer above the flag's. While it carries the flag's obligation, that obligation has its own gas (`Budget.gas_part`), from which the fork takes the unit of the new thread (`Budget.unit_fork`). |
| `Examples/HandoffClient.lean` |  | new +399 | The handoff at a layer `ℓh`, the flag at a layer above it, and the thread's funds above the flag. The inbox and the container have their own gas while the thread carries them. |
| `Examples/TaskQueueClient.lean` |  | new +514 | The reentrant task with funds at `taskLayer`, between the queue's lock and the queue. The flag's obligation holds one paid move into the queue for each re-enqueue. |
| `Examples/TicketLock2Client.lean` |  | new +302 | The lock at the level `1`, and the main thread's funds at `1 + ω`. The unlock obligation has its own gas for the critical section. |
| `Examples/Coin.lean` |  | new +296 | `waitZero` and the writer with units. The wait for the coin is `Budget.gas_fair_ind`: each pass has the gas of the body. The only port that waits on a fairness witness. |
| `Examples/FlagStableClient.lean` |  | new +345 | `FlagClient.Budgeted` over the stable flag, with the same depths and layers. |
| `Examples/HandoffFlagStableClient.lean` |  | new +401 | `HandoffClient.Budgeted` over the stable flag; the proof of `main_spec` is its proof. |
| `Examples/TaskQueueFlagStableClient.lean` |  | new +503 | `TaskQueueClient.Budgeted` over the stable flag. The flag's obligation pays its moves into the queue with a paid cost of `n` steps. |
| `Examples.lean` |  | new +26 | Aggregator of the twenty ports. |

## 16. `Budget/ToyMach`

New on `agent/fuel-study`. Read `docs/budget.md`, §10; `docs/budget-machcsl.md` lists what each rule
would replace in MachCSL.

Each file restates the file of the same name in `Lantana/ToyMach` (section 13), in the namespace
`Budgeted`. A unit of a depth takes the place of the reserves, the packages and the large units.
`Liveness.lean` proves the theorem with the statements of the original. `docs/budget.md`, §10 says
which statements still name a measure.

Judgment: read `Rules.lean` in full, then compare `Harts.lean` and `Device.lean` with their
originals side by side.

Test: `LantanaTest/ToyMach/Budget.lean`.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Rules.lean` |  | new +189 | `instr` is the cost of one instruction, which a unit of any depth pays (`paid_instr`). `rank` ranks a label by its place in its block. A boundary takes one instruction from the gas of the block (`wpHartAt_jump_gas`, by the tactic `gas_jump`) or one that is paid (`wpHartAt_jump_paid`). The device's rules take a paid `.large`, and `bill_obl_new_paid` makes an obligation with a cost. |
| `EraRegistry.lean` |  | new +136 | `eraPromise γr g j k t d`: what a thread holds of its promise, with a unit of the depth `d` at the promise's layer in place of a reserve. `eraPromise_create`, `eraRegistry_start`, and the power-on `wpPower_on_era` with depths in place of measures. |
| `Wait.lean` |  | new +154 | The secondary's waits with `Budget.unit` in place of packages and large units. A unit pays the boundary in front of the first load and a wait on a fairness witness of `visible i 1`. |
| `Device.lean` |  | new +234 | The device with a unit in place of the reserve and the package. `dev_top_wit` is the wait at the loop head, paid by `.wait .large`. `dev_loop` pays each round from the promise's unit of the depth `deviceDepth`, and makes the next promise with a unit of its own. |
| `Harts.lean` |  | new +275 | The harts with a unit in each promise. The unit of the primary's promise is the gas of its three boundaries (`primary_spec`). The secondary waits on the primary's promise, then for the flag to become visible, and leaves its loop (`secondary_spec`). |
| `Programs.lean` |  | new +171 | `power_spec`: the power-on gives the harts and the device their promises with a unit of the depth of each (`primaryDepth`, `secondaryDepth`, `deviceDepth`). `toy_start` is the premise of `toy_adequacy`. |
| `Liveness.lean` |  | new +63 | `toy_theorem`, `toy_theorem_of_strongFair` and `toy_corollary`, from `toy_start` with units. Check: the three statements are those of `Lantana/ToyMach/Liveness.lean`. |
| `Lantana/Budget/ToyMach.lean` |  | new +13 | Aggregator of the ToyMach part. |

## 17. The root of the library

One file. It imports every layer above, so it closes the library part of the review.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Lantana.lean` | +3 −2 | +4 −0 | `agent/machine`: imports `Temporal`, `HeapLang.Examples` and `ToyMach`; `Examples` and `Std` are gone. `agent/fuel-study`: imports `Budget.Core`, `Budget.HeapLang`, `Budget.HeapLang.Examples` and `Budget.ToyMach`. |

## 18. Tests

`lake test` builds `LantanaTest`. A test file holds `example`s and `#guard_msgs` checks; the axiom
checks print the axioms that the main theorems depend on. The groups below follow the sections
above, so that each group can be reviewed with its layer. Most test files import the whole library.

Judgment: the tests worth reading as specifications are the end-to-end ones: `Events/`, `Crash/`,
`CrashGroup/`, `ToyMach/Liveness.lean` and `ToyMach/Budget.lean`.

### Base logic and the model

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Basic.lean` | +1 −10 |  | Smoke test. The test of the Rocq attribute is removed, with its declaration `testDecl`. |
| `Algebra.lean` | +8 −8 |  | Follows the renames of the cameras' lemmas. |
| `Credits.lean` | +8 −8 |  | The universe check for transfinite later credits. Follows renames. |
| `FUpd.lean` | +7 −7 |  | The closed world of the fancy update and the invariants. Follows renames. |
| `IrisIdioms.lean` | new +233 |  | Proofs written as against Iris-Lean, over Lantana's fancy update: the later credits `£ n`, invariants and cancelable invariants, with unqualified names. |
| `Model.lean` | +28 −26 |  | The pure model. Follows the renames of the round relations; `Par₀` becomes `par₀`. |
| `OSat.lean` | +7 −6 |  | The ghost state of obligations. Follows renames. |
| `OWit.lean` | +4 −4 |  | The ghost state of witnesses. Follows renames. |
| `OForest.lean` | +51 −41 |  | The closed world gains the bill map (slot 6); the tests follow the forest invariant with bills and crashed threads. |
| `OFair.lean` | new +245 |  | A closed world with the records and the counts of fairness witnesses, the allocation of `ofair` with the initial counts, and a round. |
| `OPreds.lean` | +107 −51 |  | A closed world with all the ghost state of the model; the tests follow the bill and the fairness witnesses. |

### The temporal layer

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Temporal.lean` | new +97 |  | The connectives and their notations at any type of configurations, the thread systems and their behaviors, and Lantana's language as an instance. |
| `LeadsTo.lean` | new +149 |  | The rules of leads-to on small properties, a run on which the form with an exception holds and the plain form fails, and axiom checks. |
| `Fairness.lean` | new +123 |  | Axiom checks of the fairness theory: the main theorems depend on the standard axioms only, and the convex case on `propext` alone. The recipes and fair scheduling as assumptions. |

### The program logic

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Notation.lean` | +2 −1 |  | The `lWP` notations with a dummy instance. One example is wrapped. |
| `OblForestRules.lean` | +91 −16 |  | The proof-mode instances of the model update and derived rules in use, extended for the new rules. |
| `FairRules.lean` | new +285 |  | The interface `Fair.*`: a count out of the initial counts and back, the allocation of a witness, the package of a witness, and steps run against the model. |
| `WeakestPre.lean` | +28 −21 |  | The proof-mode instances and the structural rules of `lWP` over an arbitrary language. Follows the new definition. |
| `Registry.lean` | +23 −19 |  | The temporal registry. Follows renames. |
| `OwnedActions.lean` | new +548 | +82 −2 | A language of its own with a picker and a tosser that own fairness assumptions. `agent/fuel-study` adds `lwp_skip_wit`: a witness allocated in front of the step that pays from it, by the lemma `_owned_mupd`. |
| `LiftingShapes.lean` | new +553 | +14 −0 | The lifting lemmas with the bill after the step and in the shape of Iris's `wp_lift_step`. `agent/fuel-study` adds the axiom checks of two `_mupd` forms. |
| `Custody.lean` | new +562 |  | The custody of the state interpretation: a ledger that holds the bill of every thread, with `lwp_stateInterp_mupd`, `lwp_stateInterp_mupd_gen` and `mupd_of_stateInterp`. |

### Trace, adequacy and the crash registry

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Trace.lean` | deleted −66 |  | `TrSpec.lean` continues it (41% of the lines are the same); the generic part is tested in `Temporal.lean`. |
| `TrSpec.lean` | new +71 |  | Instance resolution of `Complete`, `Instant`, `Ext` and `Mono`, existentials, and the fixpoint characterizations of always and until. |
| `TrSpecModel.lean` | +80 −56 |  | The closed world of the temporal layer of HeapLang, extended with the slots of the bill and of the fairness witnesses. |
| `Guarantee.lean` | +11 −9 |  | Follows the rename of `Guar` to `guar`. |
| `GuaranteeInfer.lean` | +7 −5 |  | Guarantee inference. Follows renames. |
| `TemporalFormula.lean` | +59 −8 |  | Extended: the opening of a set of untils, and axiom checks of the guarantees. |
| `Events/Lang.lean` | new +203 |  | A language whose steps emit events: one thread, the counter, over a state `n`. A step emits the event `n`, except every third step. No value, no crash, no declared assumption. |
| `Events/Run.lean` | new +103 |  | Runs of the counter in the thread system of runs: `run es₀` is a behavior and is fairly scheduled, and a run that records a wrong event is not a behavior. |
| `Events/Step.lean` | new +119 |  | `lwp_step`, the library's `lwp_lift_step_si` for this language, and `counter_spec`: the counter runs for ever, by Löb induction with the later credit of each step. |
| `Events/Adequacy.lean` | new +127 |  | `gEvents`: always, the events so far are those that the state determines. `adequacy` gives it on every fairly scheduled behavior of the counter. |
| `Events.lean` | new +14 |  | Aggregator of the test of events. |
| `StatementForms.lean` | new +334 |  | Three statement forms: an implication whose antecedent is a state atom, state facts under `◇`, and the temporal property with safety from one premise, on `FlagFork` and on the counter of `Events`. |
| `Crash/Lang.lean` | new +258 |  | A worker with `n` steps of work left, a killer and a reviver, over a boolean state that says the worker is alive. The worker is crashed while the state is `false`. |
| `Crash/Step.lean` | new +201 |  | `lwp_step`, the library's `lwp_lift_step_gen_si` for this language, and which threads a step crashes or recovers. |
| `Crash/Kill.lean` | new +403 |  | The shared invariant `crashInv` and `killer_spec`: the step that crashes the worker discharges its whole forest inside the physical round and hands the worker's node in. |
| `Crash/Reviver.lean` | new +117 |  | `reviver_spec`: reviving a crashed worker receives its node from the physical round and puts it back in the shared invariant. |
| `Crash/Worker.lean` | new +261 |  | `worker_spec`: the worker pays its bill while alive, discharges its obligations when it finishes, and steps for free while crashed. |
| `Crash/Adequacy.lean` | new +355 |  | `adequacy` and `revive_adequacy`: on every fairly scheduled behavior of the two closed systems, eventually the worker has finished or is crashed. |
| `Crash.lean` | new +16 |  | Aggregator of the crash test; see `docs/adequacy.md`, §6. |
| `CrashRegistry/Basic.lean` | new +206 |  | The registry's foundation: a small group allocated, registered, opened and closed; its guarantee; the layer lookup; lent children; an until taken apart into its share and its persistent part. |
| `CrashRegistry/Operations.lean` | new +315 |  | The members' operations: a promise made below a member thread with `Obl.new` between the two halves of its creation, a nested one, the discharges, the read, and a move. |
| `CrashRegistry/Crash.lean` | new +221 |  | A group crashed by `crash_acc`, `crash` and `crash_nodes` in order; `crash_open` composed with `crash_close` and with `crash_close_si`. |
| `CrashRegistry.lean` | new +16 |  | Aggregator of the tests of the crash registry. |
| `CrashGroup/Lang.lean` | new +349 |  | Workers and a killer over a boolean state that says the workers are alive. The tags of the group's promises, the closed world `GroupGF`, and the state interpretation. |
| `CrashGroup/Step.lean` | new +259 |  | `lwp_step`, the library's `lwp_lift_step_gen_si_late` for this language; which threads a step crashes; how the steps keep the state interpretation. |
| `CrashGroup/Group.lean` | new +275 |  | The group of the two workers as a crash registry `groupS`, on its readings, and the membership invariant `memInv`. |
| `CrashGroup/Killer.lean` | new +194 |  | `killer_spec`: the step that sets the state to `false` crashes the group, by `crash_open` before the later and `crash_close` after it. |
| `CrashGroup/Worker.lean` | new +396 |  | `worker_spec`: worker `i` holds the promise `done i`, which pays its steps, and makes a nested promise `mid i` whose left side is a resource of its own. |
| `CrashGroup/Adequacy.lean` | new +212 |  | `init`, the start of the group inside the premise of the adequacy theorem, and `adequacy`, the liveness of the closed system on every fair run. |
| `CrashGroup.lean` | new +17 |  | Aggregator of the end-to-end test of the crash registry. |

### HeapLang and its examples

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `ExamplesAdequacy.lean` | deleted −86 |  | Deleted here; it continues as `HeapLang/ExamplesAdequacy.lean` (45% of the lines are the same). |
| `HeapLang/Language.lean` | new +77 |  | The smoke tests that were in `LantanaTest/HeapLang.lean`: programs written with the notation elaborate, the language instance is found, and redexes are atomic. |
| `HeapLang/Laws.lean` | moved +54 −45 |  | Moved from `LantanaTest/HeapLangLaws.lean`. The step laws with the bookkeeping of the bill, laws in an evaluation context, and the step tactics. |
| `HeapLang/FairnessDecl.lean` | new +242 |  | A declaration with one fair choice: the steps that are never granted, the moves of a `chooseNat` step, the counters along a run, the rules for `chooseNat`, and axiom checks. |
| `HeapLang/Examples.lean` | moved +23 −47 |  | Moved from `LantanaTest/Examples.lean`. The trace-level facts of the flags, the programs of `nondet` and of the handoff, and the closed world. |
| `HeapLang/ExamplesAdequacy.lean` | new +83 |  | `CertDischarge`, `NonstrictMove` and `Paradox`: the programs, the runs, the two refutations and their axioms. |
| `HeapLang/ExamplesCoin.lean` | new +53 |  | The end-to-end statement of the coin, the world at the index type `Unit`, and axiom checks. |
| `HeapLang/ExamplesQueue.lean` | moved +27 −35 |  | Moved from `LantanaTest/ExamplesQueue.lean`. The queue, the task queue and its two clients: the end-to-end statements and axiom checks. |
| `HeapLang/ExamplesTicketLock.lean` | moved +19 −20 |  | Moved from `LantanaTest/ExamplesTicketLock.lean`. A world with the lock's cameras, the trace-level corollaries, and axiom checks. |
| `HeapLang/ExamplesTicketLock2.lean` | moved +13 −18 |  | Moved from `LantanaTest/ExamplesTicketLock2.lean`. The starvation-free lock and its client: the end-to-end corollaries and their axioms. |
| `HeapLang/ExamplesTicketLockMono.lean` | moved +21 −26 |  | Moved from `LantanaTest/ExamplesTicketLockMono.lean`. Starvation freedom with no hypothesis about `next`, and axiom checks. |
| `HeapLang.lean` | +15 −74 |  | Now the aggregator of `LantanaTest/HeapLang/`; its own tests moved to `HeapLang/Language.lean`. |

### The budget core and the ports of HeapLang

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `Budget.lean` |  | new +340 | What the gas tactics refuse, with the messages; the size of code with a function that is a variable; the comparisons of layers; the axioms of the core and of the ported end-to-end corollaries. |

### ToyMach

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `ToyMach/Runs.lean` | new +197 |  | The facts of the runs and item 5 on traces, along an assumed behaviour. |
| `ToyMach/World.lean` | new +134 |  | Concrete events parsed into eras, the instances of the world, `toy_adequacy` at the trivial specification, and axiom checks. |
| `ToyMach/Out.lean` | new +162 |  | The bytes an era has emitted as a monotone list: halves and quarters that agree, join and take an append together, and snapshots across pops. |
| `ToyMach/Bill.lean` | new +319 | +126 −62 | The bill and its fuel. `agent/fuel-study` rewrites much of it: three instructions paid by the ledger, the secondary's laps paid from the witness's package (`lapPackage_fair_fill`), and a store at a bill of one obligation that names no fuel. |
| `ToyMach/Era.lean` | new +274 |  | The crash registry of an era: the guarantees of the era's group, of its link and of its dead state, a secondary at `halt`, and the primary's half of the stores after its store. |
| `ToyMach/Fair.lean` | new +191 | +30 −36 | The rules at exact counts and the wait on a fairness witness. `agent/fuel-study`: the primary's store takes no witness (`wpHartAt_store_acc`). |
| `ToyMach/Halted.lean` | new +111 |  | The mirror of a halted hart: a hart that halts records it, and the power thread reads the record back against the state interpretation. |
| `ToyMach/Device.lean` | new +171 |  | The device's standing promise: the reading of the device's part of the link, snapshots after a pop, and the power-on on the registry. |
| `ToyMach/Harts.lean` | new +125 | +7 −0 | The two harts with their promises from the power-on. `agent/fuel-study` adds the axiom check of `wpHartAt_discharge`. |
| `ToyMach/Liveness.lean` | new +160 |  | Items 4 and 5 and the theorem, read item by item at positions; item 4 in the plain form where the power stays on; the corollary; axiom checks. |
| `ToyMach/Safety.lean` | new +61 |  | The safety items of the theorem read at a position, and the axioms of the power thread's program and of the start. |
| `ToyMach/Lang.lean` | new +254 | +41 −25 | Concrete steps of each kind of thread, the shape of the pool, and the crashed threads around a cut. `agent/fuel-study`: the code with one instruction at each label, and `DevProg.Below`. |
| `ToyMach/Rules.lean` | new +289 | +38 −3 | Each rule on a small program, the secondary's loop and the device's loop by Löb induction, and axiom checks. `agent/fuel-study` extends it for the boundaries. |
| `ToyMach/Budget.lean` |  | new +567 | ToyMach with units: a block of boundaries paid from the gas of a unit, the boundary that the gas refuses, an obligation made with a unit, the device and the harts from the power-on, the power thread's loop, and the axioms of every theorem of the port. |
| `ToyMach.lean` | new +35 | +1 −0 | Aggregator of the ToyMach tests; `agent/fuel-study` adds `Budget`. |

### The root of the tests

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `LantanaTest.lean` | +16 −8 | +1 −0 | `agent/machine` adds the new test modules and follows the moves; `agent/fuel-study` adds `Budget`. |

## 19. Scripts

`scripts/naming/` is the naming lint and the rename tools of `docs/naming.md`. `scripts/fuel-study/`
holds the experiments and the prototypes behind the two study notes. It is not part of the build,
and `Lantana/Budget` supersedes its prototypes.

Judgment: review `check-imports.sh` and `naming/lint.py`, which are checks of every change. The
prototypes need no review beyond their `README.md`.

### The checks and the tools

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `check-imports.sh` | +33 −12 | +15 −8 | `agent/machine`: the layer `Temporal`, and the two languages above the layers, neither importing the other. `agent/fuel-study`: the layer `Budget.Core`, which no language may enter; `Budget.HeapLang` and `Budget.ToyMach` belong to their language. |
| `profile.py` | +6 −6 |  | The layers of the profile follow the tree: `Temporal` and `ToyMach` added, `Std` and `Examples` removed. |
| `RocqTable.lean` | deleted −622 |  | It generated the table of `docs/rocq-correspondence.md` from the Rocq annotations. |
| `rocq-table.sh` | deleted −48 |  | The driver of `RocqTable.lean`. |
| `naming/Dump.lean` | new +99 |  | Prints one row for each declaration of the given modules: name, kind, module and flags. It is the input of the lint. |
| `naming/lint.py` | new +253 | +8 −3 | The lint of `docs/naming.md` over a dump. `agent/fuel-study`: a name in a namespace `Budgeted` is compared without that component, so that a port may restate the theorem of its original. |
| `naming/lint.sh` | new +19 |  | Dumps the declarations of `Lantana` and of every test module, then runs `lint.py`. It takes more than three minutes. |
| `naming/captures.py` | new +143 |  | Finds the usages that a rename would capture, from the `.ilean` data of the tree before the rename. |
| `naming/rename.py` | new +518 |  | Renames declarations across the library from a table of old and new names, driven by the `.ilean` reference data of the build. |

### The fuel study

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `fuel-study/README.md` |  | new +37 | What the files are and how to run them. Read this one. |
| `fuel-study/.gitignore` |  | new +1 | Ignores the directory's build output. |
| `fuel-study/env.sh` |  | new +10 | Points `lean` at the built library and at the two helper modules. |
| `fuel-study/Seal.lean` |  | new +41 | The command `seal_spec T as N`, which turns a spec `∃ μ, B μ` into an irreducible constant with its two lemmas. |
| `fuel-study/Sealed.lean` |  | new +53 | The sealed forms of the specs of the flag, the handoff and the stable flag, for the measurements. |
| `fuel-study/run.py` |  | new +27 | The least CPU time of `lean --profile` on a file over several runs. |
| `fuel-study/gen_client.py` |  | new +129 | Writes `HandoffClient.main_spec` with K more callee specs in its context, in a chosen form. |
| `fuel-study/gen_tactic.py` |  | new +83 | Writes N calls of one closing tactic under K callee specs in the context. |
| `fuel-study/all.sh` |  | new +41 | Runs every measurement and checks the first three prototypes; about ten minutes. |
| `fuel-study/summarize.py` |  | new +29 | Turns the output of `all.sh` into the two tables of `docs/fuel-modularity.md`. |
| `fuel-study/results-2026-12-03.txt` |  | new +114 | The recorded output of `all.sh`. |
| `fuel-study/proto.sh` |  | new +10 | Compiles the named prototypes in order. |
| `fuel-study/budget.sh` |  | new +12 | Compiles the `Budget` prototypes and prints the axioms they depend on. |
| `fuel-study/proto/Classes.lean` |  | new +126 | Scheme: a spec asks for a unit of a class, and the body's count stays inside the proof. |
| `fuel-study/proto/ClassClient.lean` |  | new +94 | The class scheme on the caller's side: `writer` calls `Flag.set` with no spec hypothesis and no measure of the callee. |
| `fuel-study/proto/ClassLock.lean` |  | new +38 | The class scheme for a function that waits: the ticket lock's `acquire`. |
| `fuel-study/proto/Inferred.lean` |  | new +71 | Scheme: the measure of a spec is found by unification. |
| `fuel-study/proto/Axioms.lean` |  | new +13 | The axioms that the theorems of the first prototypes depend on. |
| `fuel-study/proto/Budget.lean` |  | new +584 | The prototype of the unit: one unit pays code, calls, loops and waits. `Lantana/Budget/Core` supersedes it. |
| `fuel-study/proto/BudgetFlag.lean` |  | new +519 | The flag and its client against the prototype: no proof opens a callee's spec or counts steps. |
| `fuel-study/proto/BudgetLoop.lean` |  | new +76 | A loop against the prototype: each step down the variant pays one pass. |
| `fuel-study/proto/BudgetObl.lean` |  | new +106 | A function that gets a new obligation while it runs; the gas takes its unit in. |
| `fuel-study/proto/BudgetTree.lean` |  | new +112 | A branching recursion whose variant is in its depth; `grow` has a depth above `ℵ`. |
| `fuel-study/proto/BudgetApply.lean` |  | new +62 | A function that calls a function it is given, whose depth is a parameter of the spec. |
| `fuel-study/proto/BudgetMach.lean` |  | new +100 | The toy machine against the prototype: one rule pays every jump. `Lantana/Budget/ToyMach/Rules.lean` supersedes it. |
| `fuel-study/proto/GasFail.lean` |  | new +78 | What the gas refuses, with the message checked. |
| `fuel-study/proto/SizeBench.lean` |  | new +42 | What the size check costs, for functions of the examples and for synthetic bodies. |
| `fuel-study/proto/BudgetAxioms.lean` |  | new +48 | The axioms that the `Budget` prototypes depend on. |

## 20. Documents

Each section above names the document to read before its files. This table lists the documents in
that order, then the notes of the study, then `README.md`.

Three documents record the study and do not describe the library: `fuel-modularity.md`,
`fuel-clocks.md` and `budget-questions.md`. The last one holds the questions that are open with the
owner.

| File | `machine` | `fuel-study` | Remark |
|---|---|---|---|
| `temporal.md` | new +214 |  | The temporal layer: traces, trace properties, thread systems, and the attempt–grant theory of fairness. |
| `model.md` | new +221 |  | The obligation model behind the sealed interface: obligations, witnesses, the forest, the model update, and the interface (§7). |
| `activity.md` | new +78 |  | The overview of crashed threads and the thread node; it points into `model.md`, `program-logic.md` and `adequacy.md`. |
| `fairness.md` | new +392 |  | Declared fairness assumptions and fairness witnesses, with the coin as the worked example. |
| `program-logic.md` | new +421 | +12 −3 | Configurations and runs with events, one step of `lWP`, evaluation contexts, the lifting lemmas, and HeapLang's instance and tactics. `agent/fuel-study` adds the forms `_mupd`. |
| `adequacy.md` | new +550 |  | Temporal formulas, guarantees, the atoms of the state and the events, the adequacy proof, and the crash test (§6). |
| `crash-registry.md` | new +345 |  | The crash registry: groups, promises, the members' operations, the crash, and the readings on traces. |
| `toymach.md` | new +677 | +207 −78 | The toy machine, from its language to its theorem. `agent/fuel-study` rewrites the parts on how the machine pays (boundaries, the entries of the ledger, laps) and points to `budget.md`, §10. |
| `naming.md` | new +206 | +2 −1 | The naming conventions, Lantana's own choices, the accepted exceptions, the lint and the rename tools. `agent/fuel-study` adds the exception for `Budgeted`. |
| `rocq.md` | new +240 |  | The relation to the Rocq development, in prose: what is shared and what differs. It replaces the generated table. |
| `rocq-correspondence.md` | deleted −3701 |  | The generated table of Rocq names, 3,701 lines. |
| `paper-correspondence.md` | +52 −47 |  | The Lean name of each item of the paper, with the new names and paths. |
| `iris-lean-proposal.md` | +26 −11 |  | The names and paths follow the tree, and one item is new: §7, the composition instances of evaluation contexts. |
| `performance.md` | +9 −7 |  | The names of modules follow the tree. The measurements are those of 2026-10-16. |
| `fuel-modularity.md` |  | new +407 | Study note of 2026-12-03: what spec hypotheses cost in the context of a proof, and four ways to state the fuel of a spec. The measurements are in `scripts/fuel-study/`. |
| `fuel-clocks.md` |  | new +754 | Study note: one unit per call, with depths, gas and clocks, on the prototypes. `budget.md` describes what was built from it. |
| `budget.md` |  | new +741 | The reference of the budget framework and the porting guide: units, depths, costs, funds, gas, the HeapLang part, the twenty ports, and ToyMach (§10). |
| `budget-questions.md` |  | new +441 | The 27 questions on the framework, open with the owner unless marked answered, each with what the work does in the meantime. Read it after `budget.md`. |
| `budget-machcsl.md` |  | new +88 | Each budgeted rule of ToyMach with the declaration of MachCSL that would take the same form, and what the port shows for MachCSL. |
| `README.md` | +90 −90 | +10 −2 | `agent/machine`: the layers, the checks and the index of documents follow the tree. `agent/fuel-study`: the rows of `Lantana/Budget` and the budget documents. |
