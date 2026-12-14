# Findings of lane E2: the examples in `Formula/`, `Modules/`, `Library/` and `Compose/`

Scope: 46 files, 9,885 lines, under `/work/wt/lantana-no-step-index-theory/no-step-index/NoStepIndex/Examples/ProgramLogic/`. Paths are relative to `no-step-index/NoStepIndex/` unless they start with `docs/`, `README` or `scripts/`. Facts come from the code, `usage.tsv` and `git grep`; judgments are marked as verdicts. Certainty is high unless I mark it *(unsure)*.

I re-checked every claim of the form "only user" or "used by nothing" with `git grep`, because `usage.tsv` does not see anonymous `example` blocks. No example block exists in `Formula/` or `Modules/`, nor in the theory files `ProgramLogic/Formula/*`. Three example blocks in `ProgramLogic/Knowledge/Replacement.lean:325-347` restate `negative_intro`, `mixed_intro_plain` and `mixed_elim` as instances of `negative`, `deposit`, `positive` and `Moves.elim`.

**The design rounds, from `git log --follow`:**
- `Library/` and `Compose/`: written 2026-12-08..10, in the first prototype. There the queue is an interface, uses ranks only, and links by call specifications. They were ported 2026-12-11..12 (model / program-logic split, ghost state over any `GF`, "§6.4 at any base").
- `Modules/`: written 2026-12-14 01:45, just before the formula language.
- `Formula/World`, `Cells`, `Nested`: 01:50, closed formula language.
- `Positions`, `Slot`, `Modules/Queue*`: 02:04.
- `Decorator` (on the old `Formula/Variance`) and the limit files: 02:07..02:09.
- Everything in `Formula/` and `Modules/Queue*` was ported to the open language 03:47..04:15. `Client`, `Link` and `NoRewriteUnderHandle` were written then.
- `TaskQueueKnown`: 2026-12-14 01:48.

## Summary

- **`Formula/` (all CURRENT).**
  - 13 of the 15 files are ESSENTIAL. Each is the only test of a statement of the layer or a stated limit.
  - Drop or merge `Nested` and `Slot` (277 lines). Both are CURRENT BUT PERIPHERAL.
  - Trim `Cells` (about 50 lines of one-line wrappers of `Client`), `NoRewriteUnderHandle` (about 20 lines) and `Link` (an unused import of `Cells`).
- **`World.pt`/`makeCell` against `FormulaClient.pt`/`taskCell`: yes, the same definitions twice.** `Cells.lean:84-86` relies on `makeCell l Unit unitCall` being definitionally `FormulaClient.taskCell level full l`. `CellList.cell` is a third cell, and the theory's `Encoded.cell` (`ProgramLogic/Formula/Logic.lean:245`, used by nothing) is a fourth.
- **`Modules/` (all CURRENT).**
  - The smallest version that still shows a client and a callback author who see no knowledge and no rank, plus both backends, has 12 files and about 1,480 lines.
  - It merges the three `*Body` files into `Providers` and drops Batch and Relay (4 files, 348 lines, CURRENT BUT PERIPHERAL).
  - The 12 common modules of rule R6 use neither foundation. Confirmed with `graph.json`: they reach 18-23 modules, and neither `Knowledge` nor `Rank`.
- **`Library/`.**
  - `Modules/Queue` needs `TaskQueueKnown`, `TaskQueueCode`, the accessor part of `Lock` and the operations of `LockedQueue`: about 1,100 of 3,195 lines.
  - The rest tests the interface and linking layer of `ProgramLogic/Judgment/` and the first prototype's "queue as an interface".
  - `TaskQueue` (900 lines) and `TaskQueueClient` (499) are LEGACY. `TaskQueueKnown` imports `TaskQueueClient` only for three one-line programs.
- **`Compose/`**: all four files are LEGACY and needed by nothing in my scope. `MixedFixpoint` describes itself as "a note: no file of the library imports it".
- **Gaps in the tests.** No example uses `Encoded.moves_inv`, although §5 states it and `scripts/Axioms.lean:73` lists it. No example uses `Level.negative`, `Claims.Global.negative`, `moves_bigSep` or `Encoded.cell`. No example puts a handle into a contract at the world of the examples.

## Part A. `Formula/` (15 files, 2,816 lines)

### Map: which example is the only test of which statement

| Theory statement | Only exercised by |
|---|---|
| `Level.Above.import_plain`, `.run`, `.subWorld`, `Level.above`, `above_above`, `above_mask_eq`, `Level.promote` (all of `ProgramLogic/Formula/Import.lean` that anything uses) | `ImportReader` |
| `Level.withdraw`, `Level.deposit`, `Encoded.plainWp_claim`, `moves_stated`, `moves_wand`, `moves_forallData` | `Decorator` |
| `Moves.elim` | `Decorator`, plus the theory's anonymous example at `Knowledge/Replacement.lean:342-347` |
| `Level.positive`, `Claims.Global.positive`, `moves_native`, `moves_sep`, `moves_existsData` | `CellList` |
| `Claims.negative_intro`, `Claims.mixed_intro` (the declarations; the theory only restates them in examples) | `Positions` |
| `Claims.mixed_elim` | `Positions`, `Slot` |
| `Claims.known_of_plain` | `PlainNotKnown`, `PlainNotKnownCall`, `ImportReader` |
| `Encoded.inv_alloc_self` | `Cells` (the factorial) |
| `Encoded.eval_inv`, `Form.native_ne_put` | `NoRewriteUnderHandle` |
| `Level.ground`, `MaskAt.full` | `World`, `Link` |
| `TyOps.none` | `World`, `ImportReader` |
| `Encoded.fact_pred` | `Cells`, `Decorator` |
| `Encoded.forall`/`exists` over non-data codes, a non-empty `TyOps` | `Link` |
| `Claims.known_coind` (the program-level coinduction of what is known) | `Modules/QueueRegistration` |
| `Encoded.bigSep_pred` | `Modules/Queue` |

**Used by nothing anywhere** (checked with `git grep`):
- `moves_inv`, `moves_fact`, `moves_disj`, `moves_bigSep`, `moves_lateChoice`, `moves_cell`;
- `Claims.Global.negative`, `Claims.known_consequence` (only mentioned in a docstring of `Nested`), `Claims.fixed_call`, `negative_elim_subWorld`;
- `Level.Above.import_known`, `Above.negative_elim`, `Above.import_wp`;
- `Encoded.nested`, `Encoded.lateChoice` and `Encoded.cell` (each used only by its own `moves_` lemma, or not at all).

My earlier list wrongly included `Level.plain_eq_wp`; the theory uses it in `Formula.lean`, `Import.lean` and `Replacement.lean`.

The handles fragment is installed at the world (`World.lean:119`, `instHandlesLevel`), but no code at that world holds a handle. `Encoded.inv` appears only in `Link.read_handleAndClaim`, which is a reading, and in `NoRewriteUnderHandle`, at an abstract level.

### `World.lean` (158 lines): the HeapLang world of the formula examples

1. **What it shows.** A world as a choice of fragments:
   - `parts` (:76), `sig` (:81), `algebras` (:111), `level := Level.ground algebras` (:116);
   - the installation instances (:105-123);
   - short names `C`, `Know`, `known`, `wp`, `domain`, `sub`;
   - the codes `pt` (:145) and `makeCell` (:150).
2. **Alone keeps alive**: `Level.ground` and `MaskAt.full` (with `Link`).
3. **Overlap**: `Link.lean:155-218` repeats the assembly; `ImportReader.lean:86-100` repeats it at rank 1.
4. **Depends on**: theory only.
5. **ESSENTIAL — CURRENT.**
6. **Fixes.**
   - The docstring at :37-41 says `pt` and `makeCell` "are the only codes that mention HeapLang". That is false: `Client.lean:86` and `ImportReader.lean:132-136` build points-to leaves by hand.
   - `instHandlesLevel` is unused at this world.

### `Client.lean` (230 lines): the callback proved once at an abstract signature

1. **What it shows.** At every level of rank 0, over any signature with `Connectives L (Ty.El (T := T))` and any base with a heap:
   - `exchange_known` (:113, coinduction for one claim);
   - `exchange_run`, `skip_known` (:146), `run_cell`, `demo_closed`;
   - `exchange_safe : Safe` (:216).

   `Safe` (:70) mentions no syntax, knowledge or world. §5 "What a user gets" and `docs/consistent-knowledge.md:463` cite the file.
2. **Alone keeps alive**: nothing alone.
3. **Overlap**: `Cells` re-exports every theorem of this file at the world, one line each.
4. **Depends on**: `Foundations/Callback`.
5. **ESSENTIAL — CURRENT.**
6. **Fixes.**
   - The docstring at :28-33 says "The proofs are those of `…/Cells.lean` at a level of which nothing is known…". This history is inverted: `Cells` now delegates to `Client`.
   - `skip_known` (:150-155) reads a postcondition by hand (see "Worth keeping", item 5).
   - The local notation `Cl` with `set_option hygiene false` (:81-83) clashes with the `C` abbreviation of `World`.

### `Link.lean` (262 lines): the same client linked at a second assembly

1. **What it shows.**
   - A third party's fragment `conjunction`: `conjunctionAlgebra` (:91), class `Conjunction` (:97), and `Encoded.and` and `read_and` put into the theory namespace `Formula.Encoded` (:109-138).
   - The type constructor `optionOps` and `option` (:146-152).
   - A three-slot assembly (:155-218).
   - `safety : FormulaClient.Safe` (:224, cited in §5).
   - Quantifiers over `List (Option Raw)`, `Option (Raw → Raw)` and `Type` proved by `rfl` (:229-246).
   - `read_handleAndClaim` (:254).
2. **Alone keeps alive**: the only use of a custom `TyOps`, and of `forall`/`exists` over non-data codes.
3. **Overlap**: `Cells.exchange_safe` is the same client linked at the world.
4. **Depends on**: `Client`. It also imports `Cells` (:2) and uses nothing from it; it only cites `FormulaWorld.Cells.exchange_safe` in prose (:41-44) and in a table row (:59).
5. **ESSENTIAL — CURRENT.**
6. **Trims.**
   - Drop the import of `Cells`, or keep the citation without the import.
   - `read_and` is used by nothing.
   - State in the docstring that putting `Encoded.and` into `Formula.Encoded` is the intended pattern for a third-party fragment.

### `Cells.lean` (235 lines): the callback and the factorial through cells, at the world

1. **What it shows.**
   - (a) The `Client` callback at the world, one line per theorem: `exchange_known` (:84), `exchange_run` (:136), `skip_known` (:211), `run_cell` (:215), `demo_closed` (:221), `exchange_safe` (:226).
   - (b) Landin's knot computing the factorial on codes: `factorial_known` (:90), `factorial_run` (:141), `install_fact` by `Encoded.inv_alloc_self` (:147), `call_fact`, `factorial_main` (:184), `factorial_result` (:204).
2. **Alone keeps alive**: `Encoded.inv_alloc_self`.
3. **Overlap.**
   - Part (a) duplicates `Link.safety` at a different world.
   - Part (b) is `Knowledge/KnotFactorial` redone on codes.
   - Naming lint: `exchange_safe` has the statement of `Foundations.CallbackFlat.demo_safe`, and `factorial_result` that of `KnotFactorial.main_result`.
4. **Depends on**: `World`, `Client`, `Foundations/Callback`, and `Knowledge/KnotFactorial` (for `factV`, `factorial` and `main`). `Modules/QueueLink` uses `taskCell`, `unitCall` and `exchange_known`.
5. **Verdict.** ESSENTIAL for (b) and for `exchange_known`, which the stated limit `scheduleExchange` needs. The other wrappers of (a) are at most USEFUL. Class: **CURRENT**.
6. **Trims.**
   - Drop `exchange_run`, `skip_known`, `run_cell` and `demo_closed`: none is used or cited.
   - Keep `exchange_safe`, which `README.md:379`, `:1817` and `:2236` cite.
   - The import `HeapLang.Adequacy` (:5) is redundant.
   - Retitle the file after the factorial.

### `Nested.lean` (122 lines): a claim in the postcondition of a claim

1. **What it shows**: `inner_known` (:70), `outer_known` (:80, by `Claims.Global.le`), `outer_run`, `twice_wp`, `twice_result` (closed).
2. **Alone keeps alive**: nothing.
3. **Overlap**: `Decorator` covers it. Its `decorated` returns a call leaf, `returned_known` and `decorated_known` are `inner_known` and `outer_known`, and `withdraw_run` goes further.
4. **Depends on**: `World`.
5. **USEFUL, a drop candidate — CURRENT BUT PERIPHERAL.** A reviewer would lose only the shortest closed instance of "a claim returns a claim".
6. **Notes.**
   - The docstring at :26-31 explains `Claims.known_consequence`, which nothing uses.
   - `ProgramLogic/Knowledge/Positions.lean:34` cites this file; the README cites it 4 times and the review guide twice (`twice_result`, `outer_run`). Redirect those citations to `Decorator` if the file goes.
   - The imports `HeapLang.HeapLang` and `HeapLang.Adequacy` are redundant.

### `Positions.lean` (153 lines): a callback wrapper with claims in every position

1. **What it shows.**
   - `wrapper_known` (`mixed_intro`), `wrapper_wp`;
   - `wrapper_run_plain` (`negative_intro`) and `wrapper_run_known` (`mixed_elim`);
   - `deposit` (`inv_alloc`) and `withdraw_native`.
2. **Alone keeps alive**: `Claims.negative_intro` and `Claims.mixed_intro`.
3. **Overlap**: `Slot`.
4. **Depends on**: `World`, `Knowledge/Positions`.
5. **ESSENTIAL — CURRENT.**
6. **Trims.**
   - `wrapper_run_plain` and `wrapper_run_known` have the same statement (naming lint), proved two ways. The README cites both, so keep both and say why in their docstrings.
   - `deposit` and `withdraw_native` are neither used nor cited.

### `Slot.lean` (155 lines): a resource deposited into an invariant and withdrawn once

1. **What it shows.**
   - `store`, `take`;
   - `known_of_isolated` (`Claims.known_of_subWorld` at the empty world);
   - `store_wand`, `take_wand` (`mixed_elim`), `store_cell`, `take_cell`.
2. **Alone keeps alive**: nothing. The theory's `Import.lean` uses `known_of_subWorld`, so `ImportReader` tests it.
3. **Overlap**: `Positions`, `ImportReader`.
4. **Depends on**: `Positions`.
5. **USEFUL: drop it, or merge `known_of_isolated` and `take_wand` into `Positions` — CURRENT BUT PERIPHERAL.**
6. Docs cite `take_wand` (review guide, README, `docs/syntax/lantana-two-foundations-proposal.md`) and `take_cell` (review guide). Those citations need edits if the file goes.

### `Decorator.lean` (285 lines): a contract with a negative input and a returned call

1. **What it shows.**
   - `polarity`, `moves_contract` (:109, one line of constructor lemmas), `input_ne_decorated`;
   - `plainWp_input`, `plainWp_decorated`, `contract_plainWp`;
   - `withdraw_wp` (`Level.withdraw`), `deposit_wp` (`Level.deposit`);
   - `withdraw_known_input` (`Moves.elim`), `withdraw_run` (cited in §5);
   - `returned_known` (:227), `decorated_known`, `contract_decorate`, `client`.
2. **Alone keeps alive**: see the map.
3. **Overlap**: `Nested`.
4. **Depends on**: `World`, `Formula/Replacement`.
5. **ESSENTIAL — CURRENT.** It was first written on the old `Variance` and rewritten on replacement; `docs/consistent-knowledge.md:462` cites it.
6. **Trims.**
   - :242 reads a postcondition by hand.
   - The import `HeapLang.HeapLang` is redundant.

### `CellList.lean` (102 lines): a list of cells, a recursive code

1. **What it shows.**
   - `cell` (:49), `cells` (:54) defined by recursion;
   - `cells_nil` and `cells_cons` by `rfl`, `cells_read`;
   - `moves_cells` by induction (:78);
   - `withdraw_cells` (`Level.positive`, :88) and `cells_global` (`Claims.Global.positive`, :94).
2. **Alone keeps alive**: see the map.
3. **Overlap.** `cells c` is the theory's `Encoded.bigSep (cell c)` (`Logic.lean:205`). `moves_cells` is `Encoded.moves_bigSep` (`Replacement.lean:182`, used by nothing) proved by hand.
4. **Depends on**: `World`, `Formula/Replacement`.
5. **ESSENTIAL — CURRENT.** Optionally merge it into `Decorator`.
6. **Trim**: define `cells` through `bigSep` and prove its move by `moves_bigSep`. The file then also tests those two declarations. The review guide and README cite `withdraw_cells`, `cells_read` and `cells_global`.

### `PlainNotKnown.lean` (258 lines): the plain weakest precondition at what is known is not a known claim

1. **What it shows.**
   - `global_top`, `cellClaim_known`, `cellInv_alloc(_top)`, `plain_of_cellInv`, `load_stuck`, `not_known_of_cellInv`;
   - **`not_known_of_plain`**, `known_of_cell`, `known_inhabited`;
   - `not_negative_elim_plain`, `not_mixed_intro_plain` (:246).
2. **Alone keeps alive**: shares `Claims.known_of_plain` with two other files.
3. **Overlap**: `PlainNotKnownCall`.
4. **Depends on**: `World`, `Knowledge/Positions`, `HeapLang/Exec`.
5. **ESSENTIAL — CURRENT.** It states a limit, and four of its theorems are in `scripts/Axioms.lean:80-82`.
6. `known_inhabited` is used by nothing; it is a sanity check of about 10 lines.

### `PlainNotKnownCall.lean` (215 lines): the same limit for an application of a value

1. **What it shows**: `callClaim_known`, `ticket`, `voucher`, `voucher_cash`, `plain_of_voucher`, `ticket_alloc_top`, `known_pays_top`, `not_known_of_voucher`, **`not_known_of_plain_call`**, `known_call_inhabited` (unused).
2. **Alone keeps alive**: nothing alone.
3. **Overlap**: `PlainNotKnown`. This file rules out the escape "the first step of the call cannot be refused".
4. **Depends on**: `PlainNotKnown`.
5. **ESSENTIAL if the refinement stated in §5 stays stated, otherwise USEFUL — CURRENT.** Owner question 2. `two-foundations.md`, `consistent-knowledge.md`, the review guide and the README cite it.

### `NoSameRankImport.lean` (127 lines): no import at the same rank

1. **What it shows**: `falseClaim`, `boxCode`, `not_pwp_false`, `dec_boxCode`, `not_decAgree_top`, **`not_subWorld_top`** (in §5 and in the Axioms list).
2. **Alone keeps alive**: nothing alone.
3. **Overlap**: none. `ImportReader` is its positive counterpart.
4. **Depends on**: `PlainNotKnown`, for `top` and `global_top`.
5. **ESSENTIAL — CURRENT.** The import `HeapLang.Adequacy` is redundant.

### `NoRewriteUnderHandle.lean` (173 lines): no rewriting under a handle

1. **What it shows.**
   - **`equal_reading_distinct_tags`** (:84) at every level with the connectives (in §5 and in the Axioms list);
   - `wandCode` (:109), `eval_wandCode`, `eval_wandCode_ne`, `wandCode_inv_alloc` (:144), `eval_inv_wandCode` (:154, cited in `consistent-knowledge.md:464`);
   - `level_equal_reading_distinct_tags` (:164, its instance at the world).
2. **Alone keeps alive**: `Encoded.eval_inv`, `Form.native_ne_put`.
3. **Overlap**: none.
4. **Depends on**: `World`, only for :164-167.
5. **ESSENTIAL — CURRENT.**
6. **Fixes.**
   - The docstring at :9-10 ("after the experiment of `docs/syntax/lantana-cris-syntax.md` (§4)") is history.
   - The namespace `FormulaWorld.NoRewriteUnderHandle` does not fit a file that works in a `section AnyLevel`.
   - Three local notations at :66-76 use `hygiene false`.
   - `wandCode_pred` and `level_equal_reading_distinct_tags` are used by nothing. `wandCode_inv_alloc` is unused but cited in the review guide and the README.

### `PrivateReader.lean` (113 lines): a library with a private invariant, ranks only

1. **What it shows**: `read` and `cellInv_alloc`, at any ranks, signature and decoder. The file imports no formula file, and that independence is its point.
2. **Alone keeps alive**: nothing of the theory; `ImportReader` imports it.
3. **Overlap**: none.
4. **Depends on**: `HeapLang`, `Model/Heap/HeapTower`, `Model/InvTower/Invariants`.
5. **ESSENTIAL as part of `ImportReader` — CURRENT.**
6. **Notes**: top-level namespace `PrivateReader` (:39). `answer` is a `Prop` named in lowerCamelCase (naming lint). Keep the file separate from `ImportReader`.

### `ImportReader.lean` (228 lines): importing that library into the level above

1. **What it shows.**
   - `known_of_cellInv` (:80, `known_of_plain`);
   - `level1 := level.above …` (:92), `above` (:103), `full_above`;
   - `save` (:144, `Above.import_plain`), `call_saved` (:160, `Above.run`), `cellInv_alloc_above` (:179, `Above.subWorld`);
   - `main_wp`, `main_result` (:218, cited at `README.md:1775`).
2. **Alone keeps alive**: see the map.
3. **Overlap**: `Knowledge/TwoLevels`, compared at :36-43.
4. **Depends on**: `World`, `PrivateReader`, `Formula/Import`.
5. **ESSENTIAL — CURRENT.**
6. **Trims.**
   - `instHandlesLevel1` (:96) is unused.
   - `savedCode` (:132) builds a points-to leaf by hand because `World.pt` is fixed to `level`.
   - If `TwoLevels` goes, the comparison at :36-43 must go too.

### Answers for `Formula/`

- **Essential.** `World`, `Client`, `Link`, `Cells` (factorial and `exchange_known`), `Positions`, `Decorator`, `CellList`, `PlainNotKnown`, `NoSameRankImport`, `NoRewriteUnderHandle`, `PrivateReader` with `ImportReader`, and `PlainNotKnownCall` (subject to question 2).
- **Overlap, Cells/Client/Link.** `Client` is the proof; `Link` and `Cells` are two instantiations of it. The `Cells` instantiation is redundant except `exchange_known` and the cited `exchange_safe`.
- **Overlap, Positions/Slot/Decorator.** `Positions` tests the positions table and `Decorator` tests replacement, so they are distinct. `Slot` only reuses `Positions`.
- **Nested** is contained in `Decorator`.
- **Merge and drop.** Drop `Nested` and `Slot`, optionally moving two `Slot` theorems into `Positions`. Trim `Cells`, `NoRewriteUnderHandle` and `Link`. Optionally merge `CellList` into `Decorator`.

## Part B. `Modules/` (19 files, 1,910 lines)

Rule R6 (`scripts/check-layers.py:157-188`, confirmed with `graph.json`):

| Foundation | Modules | Lines |
|---|---|---|
| common (neither) | `Contracts`, `Registration`, `Facade`, `Application`, `PumpBody`, `CounterBody`, `AdapterBody`, `Providers`, `BatchBody`, `BatchProvider`, `Relay`, `RelayPair` | 1,010 |
| ranks | `Mailbox`, `MailboxRun`, `MailboxLink`, `MailboxLimit` | 506 |
| combined | `Queue`, `QueueRegistration`, `QueueLink` | 394 |

| File | Lines | Final results | Verdict | Class |
|---|---|---|---|---|
| `Contracts` | 159 | the `Prop` structures `Start`, `Send`, `Poll`, `Call`, `Pump`, `Counter`, `Adapter`, `Jobs`; `plainWp`; the programs | ESSENTIAL | CURRENT |
| `Registration` | 108 | `Registration` (:70), `GroupRegistration` (:84), `.registration` (:99) | ESSENTIAL; `GroupRegistration` only matters if Relay stays | CURRENT |
| `Application` | 86 | `application_wp` (§5) | ESSENTIAL | CURRENT |
| `Facade` | 65 | `packageJobs` | ESSENTIAL | CURRENT |
| `PumpBody`, `CounterBody`, `AdapterBody` | 56 + 77 + 53 | the `*Body_wp` theorems, one per hypothesis of the rule (`Poll`; `Send` with self-admission; `Call`) | ESSENTIAL content; merge with `Providers` | CURRENT |
| `Providers` | 58 | `registerPump`, `registerCounter`, `registerAdapter` | ESSENTIAL | CURRENT |
| `BatchBody`, `BatchProvider` | 76 + 53 | a registered client of the jobs; `importSend` | DROP | CURRENT BUT PERIPHERAL |
| `Relay`, `RelayPair` | 134 + 85 | two callbacks that need each other; `GroupRegistration` | DROP | CURRENT BUT PERIPHERAL |
| `Queue` | 207 | `layout` (:110), `isQueue`, `sendAt`, `pollAt`, `callAt`, `start`, `call`, `send`, `poll`, `main_safe` (:198) | ESSENTIAL (only user of `bigSep_pred`) | CURRENT |
| `QueueRegistration` | 75 | `groupRegistration` (by `Claims.known_coind`), `registration` | ESSENTIAL (only use of `known_coind`) | CURRENT |
| `QueueLink` | 112 | `jobs` (:65), `application_safe` (:71), `scheduleBatch` (:80), `relay` (:97), `scheduleExchange` (:103, the §5 limit) | ESSENTIAL; trim `scheduleBatch` and `relay` | CURRENT |
| `Mailbox` | 248 | `access`, `allocate`, `pump`, `counter`, `adapter`, `start`, `send` | ESSENTIAL | CURRENT |
| `MailboxRun` | 131 | `invoke`, `poll` (`gwp_cofix_indexed`), `call` (:124, unused) | ESSENTIAL | CURRENT |
| `MailboxLink` | 40 | `application_safe` (`README:275`) | ESSENTIAL | CURRENT |
| `MailboxLimit` | 87 | `skip_unprovable`, `no_conversion`, `no_registration` (§5) | ESSENTIAL | CURRENT |

**Findings in `Modules/`:**
- **`Mailbox.lean:139-162`.** `fits_isQueue`, `fits_cap`, `fits_isTask` and the instance `stratified` are used by no proof. `dec` (`Model/Ghost/Labels.lean:58`), `invU_acc`, `invU_alloc` and `pwp_adequacy_heap` require no `Stratified`, and `Modules/` has no `example` block. The docstring at :27-28 says "so the decoder is stratified", which is true, but nothing depends on it. Keep it as the statement that the world is legitimate, or drop it.
- **`Queue.main_safe` (:198)** is used by nothing. It is the only reason `Modules/` needs `TaskQueueKnown`'s example tasks and, through them, `TaskQueueClient`.
- **`Contracts.lean:10-12`** says "a module … that reaches no other module of the package". Every one of them imports `Contracts`, so this should read "no other module than the contracts".
- **`Queue.task f a`** is `Cells.unitCall f ()` by definition, and `QueueLink.scheduleExchange` relies on that.
- **Namespaces**: `Modules`, `Modules.Relay`, `Modules.Queue` and `Modules.Mailbox` are consistent.
- **The smallest version** has 12 files and about 1,480 lines: `Contracts`, `Registration` (single rule), `Application`, `Facade`, one module of the three bodies plus `Providers`, `Queue` without `main_safe`, `QueueRegistration`, `QueueLink` (`jobs`, `application_safe`, `scheduleExchange`), and the four mailbox files.
  - The R6 `FOUNDATIONS` table and the review guide must change with it; the guide cites Batch and Relay once each.
  - Going down to a single job would leave `Poll`, `Call` and the embedding hypothesis of the rule unused. I do not recommend it.

## Part C. `Library/` (8 files, 4,005 lines)

**What the knowledge backend needs** (`TaskQueueKnown`, used by `Modules/Queue`):

| From | Used | Lines needed |
|---|---|---|
| `TaskQueueCode` (166) | programs, `listVal`, `QProp`, `Cfg`, `QIface` | about 130; not the section `Task` (:132-161) |
| `Lock` (793) | `lockBody` (:252), `Access` (:283), `Access.callable` (:394), `Access.of_invU` (:530), `lockInvU_alloc` (:540), plus the call specification and client rules | about :104-400 and :512-553; not `Impl` (:402-510) or the tests (:555-788, 234 lines) |
| `LockedQueue` (377) | `content`, `takePost`, `gwp_put` (:103), `gwp_take` (:141) | :73-200; not the handle, init or boundary (:202-372) |
| `TaskQueueClient` (499) | only `foreverV`, `helperV`, `helper2V` (one-liners) | 8 |
| `TaskQueue` (900) | nothing | 0 |

- **The `TaskQueueClient` import is incidental.** Moving the three programs, or dropping `TaskQueueKnown`'s example tasks, removes 1,399 lines of dependency.
- **`Formula/` needs nothing from `Library/`.**
- **The dependence on `CallSpec.Callable` is incidental.** `gwp_put` takes a callable lock *(unsure what direct proofs from the accessor would cost)*.
- **Theory kept alive only by `Library/` and `Compose/`** (`git grep`):
  - `CallSpec.Callable` and `Callable.of_sub`, `of_closed`, `mono`;
  - `Implements.pure_handle`, `exists_handle`, `congr_client`;
  - `pwp_link_implements_same_world`, `pwp_link_residual`, `CallSpec.sub_iface_union`;
  - `linked_intro_ctx`, `pwp_weaken_cut_dec`, `pwpAt_adequacy_heap`;
  - `invP_holds_cell`, `invP_nspace`, `not_fits_of_entails_exists_tag`.

Out-of-scope importers that must go first, or be kept:
- `Lock` is imported by `Scoped/LockScoped` and `Static/LockStatic`.
- `LockedQueue` by `Tokens/OneShot` and `Tokens/TokenQueue`.
- `TaskQueue` by `Static/TaskQueueStatic`.
- `TaskQueueClient` by `Static/TaskQueueCompose`, `Static/TaskQueueStaticClient`, `Stored/TaskQueueFloor` and three files in `Tokens/`.
- `TaskQueueCode` by `Stored/StoredCodeFloor`.
- `Compose/TaskQueueLock` by `Static/TaskQueueLockStatic`.

| File | Lines | Verdict | Class |
|---|---|---|---|
| `TaskQueueCode` | 166 | KEEP AND TRIM (the section `Task`) | programs CURRENT; `taskWp` LEGACY (the first prototype's stored task as a judgment against an interface) |
| `Lock` | 793 | KEEP AND TRIM: the accessor part; the tests go unless the linking layer stays | accessor CURRENT; tests CURRENT BUT PERIPHERAL (they test `Judgment/` linking, per their docstring at :6-11) |
| `LockedQueue` | 377 | KEEP AND TRIM: keep the operations; drop :202-372 when `Tokens/` goes | operations CURRENT; handle and boundary LEGACY, with the interface queue |
| `TaskQueue` | 900 | DROP | LEGACY: the first prototype's queue as an interface, ranks only, 2026-12-08..10. Superseded by `TaskQueueKnown` with `Modules/Queue`, where a task owns its queue's handle; `TaskQueue` cannot do that (`not_fits_isQueue`). README cites it 7 times. |
| `TaskQueueClient` | 499 | DROP, after moving the 3 programs | LEGACY (same design). Its `decr_spec` and `decr_spec_coind` have the same statement. |
| `TaskQueueKnown` | 460 | KEEP AND TRIM: drop the example tasks `counterV` (:162-168), `forever`, `helper`, `helper2`, `counter` (:257-340) and `mainE`, `main_spec`, `main_safe` (:402-456), about 130 lines, which `Modules/` supersedes; then drop the import of `TaskQueueClient` | CURRENT. `README:248`, `:1603` and the review guide cite `main_safe` and `Layout.forever`. |
| `WithLock` | 477 | the owner decides with question 1; if linking stays, this is its best single test | CURRENT BUT PERIPHERAL |
| `ModifyOnWithLock` | 333 | DROP unless `linked_intro_ctx` should stay tested | CURRENT BUT PERIPHERAL |

Text: `TaskQueueKnown.lean:11` ("the first task queue of the prototype whose tasks are known claims") is history. Its comparisons at :28-40 with `TaskQueue`, `TaskQueueFloor` and `TokenQueue` go with those files.

## Part D. `Compose/` (4 files, 1,154 lines)

| File | Lines | Verdict | Class |
|---|---|---|---|
| `MixedFixpoint` | 51 | DROP; `fits_mixedFix_wpPre` is unused but cited by the review guide (twice), the README and two older redesign documents | LEGACY (2026-12-09 note: "no file of the library imports it") |
| `TaskQueueLock` | 455 | DROP with `TaskQueue`. Lint: `main3_spec`/`main3_spec_seq` and `main3_safe`/`main3_safe_labels` have the same statements. It reaches knowledge only through `Model/Labels/LabelSum`. | LEGACY |
| `TaskQueueWithLock` | 303 | DROP with `TaskQueue` | LEGACY |
| `TaskQueueWorlds` | 345 | DROP with `TaskQueue`. It and `TaskQueueLock` are the only users of `pwp_weaken_cut_dec`, which would then need another test or go *(unsure; another lane decides)* | LEGACY |

All four test `Judgment/` and `Level/Compose.lean` (link orders, unions of interfaces, weakening of worlds). They do not test the foundations. The modularity that the current design describes (§5, `Modules/`: a contract is a hypothesis, a link is an application) is a different mechanism.

## Worth keeping beyond the bare theory

1. **Codes paying off. Verdict: KEEP these three as the demonstrations.**
   - *Shortest file*: `Formula/CellList.lean` (102 lines). It has a code built from constructors, its meanings by `rfl` (:59-65), its reading as a projection (:69), its move by constructor lemmas, and `Level.positive` applied with the side condition `fun _ h => h` (:90). It pays off fully once it uses `bigSep`/`moves_bigSep`.
   - *Clearest single moment*: `Modules/Queue.lean:110-114`. The library's `Layout` asks that the name reads as the queue's body at every global knowledge. With codes that is one line, `read G hG := (level.interp_self G _).trans ((bodyCode l c).read G hG)`. Without codes a development writes its own decoder and proves the equation by hand.
   - *Fullest user view*: `Formula/Client.lean`. The contract `taskCell` (:96) is written with constructors, opened by `inv_acc` and taken apart as its meaning (`⟨⟨%v, Hl, #Hv⟩, Hclose⟩`, :120-121), and run by `Encoded.execute` (:141) at an abstract signature.
2. **The assembly of a world** (`World.lean:63-142`). It is the recipe every example follows, and `Link` repeats it with its own fragment. 13 examples use it. **KEEP AS THE MODEL OF USE.** Fix the false docstring and the unused handles instance.
3. **Four constructors for one cell of claims**: `World.makeCell` (:150), `FormulaClient.taskCell` (:96), `CellList.cell` (:49), and the theory's `Encoded.cell` (`Logic.lean:245`, unused; its meaning shows `ULift`).
   - Before: every example writes `(Encoded.existsData fun f => (pt l f).sep (Encoded.forallData fun a => Encoded.call (c f a)).box).stated fun G => iprop(∃ f, l ↦ f ∗ □ ∀ a, G (c f a))`.
   - After: one generic data cell whose meaning holds by `rfl`.
   - **KEEP ONE.** Either the theory restates `Encoded.cell` on data, or `World.lean` gets one generic `makeCell`/`pt` over any level with a heap and connectives (question 5). `ProgramLogic/Formula/` may not be allowed to import the heap model.
4. **The task claim "call `f a` at the full mask, postcondition `True`" is defined six times**: `FormulaClient.unitCall` (:91), `Cells.unitCall` (:68), `Queue.task` (:71), `Decorator.input` (:76), `Positions.task`, `PlainNotKnown.skipClaim`. **KEEP ONE** in `World`, plus the generic one in `Client`.
5. **Reading the postcondition of a claim of codes at a global knowledge is done by hand four times**: `Client.lean:150-155`, `Cells.lean:126-127`, `Nested.lean:75`, `Decorator.lean:242`. The theory has the version at what is known only (`execute`, `plainWp_claim`).
   - A one-line restatement of `Encoded.read`, `L.claims.post G (claim E e p) = fun v => (p v).pred G` for a global `G`, would replace 3-5 lines in each place.
   - This is a usability gap, not new theory. Owner question 5.
6. **Native leaves take an explicit `Fits` proof** (`World:146`, `Client:87`, `CellList:55`, `ImportReader:134`). Tidy only if the theory lane takes it up.
7. **Compositional replacement in use**: `Decorator.moves_contract` (:109) does it in one line. **KEEP.** Note that `moves_inv` has no example.
8. **A third party's fragment and type constructor** (`Link.lean:82-152`). It is the only model of extending the open language. **KEEP AS IT IS** and document the `Formula.Encoded` namespace pattern.
9. **Interfaces that hide a foundation** (`Modules/Contracts`, `Modules/Registration.lean:70-105`). A client and a callback author prove against hypotheses, and a link is the application of a theorem (`QueueLink:65-76`, `MailboxLink:32`). R6 checks this. **KEEP AS THE MODEL OF USE**; keep `GroupRegistration` only with the relay.
10. **A proof-carrying layout and an accessor**: `TaskQueueKnown.Layout` (:149) and `Lock.Access` (:283), with the instances `of_invP` (:431) and `of_invU` (:530). The lock and the queue are not proved again for the knowledge backend. **KEEP AND TIDY.**
11. **Closed adequacy statements**: `FormulaClient.Safe`/`exchange_safe`, `FormulaLink.safety`, `Modules.Queue.application_safe`, `Modules.Mailbox.application_safe`, `ImportReader.main_result`, `Cells.factorial_result`. **KEEP.**
12. **Devices of the interface design**: `QueueKit` (`TaskQueue.lean:818`), `queueCallsOf`, `lockCalls`/`withLockCalls`, `taskWp`, `TaskQueueWorlds.truncDec`. **NOT WORTH KEEPING** if the interface queue goes. If linking stays, keep `WithLock` alone.
13. **Local notations with `hygiene false`** (`Client:81-83`, `Link:118-120`, `NoRewriteUnderHandle:66-76`) against the abbreviations in `World`. Tidy to one convention.

## Cross-cutting findings

- **Two generations of task queues.** The old one is `TaskQueue`, `TaskQueueClient` and `Compose/`; the current one is `TaskQueueKnown` with `Modules/Queue`. `Modules/` reaches the old generation only through `TaskQueueKnown`'s import (three programs) and `Queue.main_safe`.
- **Repeated definitions across examples**: `pt` and the cell, the task claim, the world assembly, and the postcondition reading.
- **Docstrings that are wrong or historical**:
  - `Client:28-33` (inverted history);
  - `Link:41-44, 59` (cites a file it imports for nothing);
  - `World:37-41` (false claim);
  - `Nested:26-31` (a rule nothing uses);
  - `NoRewriteUnderHandle:9-10` and `TaskQueueKnown:11` (history);
  - `Contracts:10-12` (imprecise).
- **Namespaces in `Formula/`**: `FormulaWorld.X`, but also `FormulaClient`, `FormulaLink` (plus declarations put into `Formula.Encoded`), a top-level `PrivateReader`, and `FormulaWorld.NoRewriteUnderHandle` for a file that is mostly generic.
- **Redundant imports**: `Cells:5`, `Nested:2-3`, `Decorator:3`, `NoSameRankImport`, and `Link:2` (unused).
- **The gate.** Every drop touches:
  - R6 `FOUNDATIONS` (`check-layers.py:157-188`);
  - the review guide and the README, which cite most drop candidates, and the citation check that enforces them;
  - `ProgramLogic/Knowledge/Positions.lean:34`, which cites `Nested`;
  - "the 97 closed theorems" in `docs/two-foundations.md:507`.

## Smallest set of examples (29 files, about 5,000 lines, from 46 files and 9,885 lines)

| Group | Files |
|---|---|
| The world | `Formula/World` |
| A library at an abstract signature, linked twice | `Client`, `Link`, `Cells` (trimmed) |
| Positions and replacement | `Positions`, `Decorator`, `CellList` |
| The level above | `PrivateReader`, `ImportReader` |
| The limits | `PlainNotKnown`, `PlainNotKnownCall` (question 2), `NoSameRankImport`, `NoRewriteUnderHandle` |
| Modules verified separately | the 12 `Modules/` files above |
| The library under the knowledge backend | `TaskQueueCode`, `Lock` (accessor), `LockedQueue` (operations), `TaskQueueKnown` (without example tasks) |

| | Keep | Keep and trim | Merge | Drop | Owner decides |
|---|---|---|---|---|---|
| `Formula/` (15) | 10 | 3 | (`CellList` optional) | 2 (277 lines) | `PlainNotKnownCall` |
| `Modules/` (19) | 9 | 3 | 4 into 1 | 4 (348 lines) | Batch, Relay |
| `Library/` (8) | 0 | 4 | 0 | 3 (1,732 lines) | `WithLock` (477), the `Lock` tests |
| `Compose/` (4) | 0 | 0 | 0 | 4 (1,154 lines) | — |

## Questions for the owner

1. Is the interface and linking layer of `ProgramLogic/Judgment/` (`Implements`, `pwp_link`, `Level/Compose`) part of "the theory"? It decides the fate of `Lock`'s tests, `WithLock`, `ModifyOnWithLock` and `Compose/`. The current account of modularity does not use it.
2. Keep both witnesses of "the plain weakest precondition is not a known claim", or only `PlainNotKnown`?
3. Keep Batch and Relay (with `GroupRegistration`)? §5 does not state them.
4. Merge the three callback bodies with `Providers`?
5. Should the data cell and the global postcondition reading go into `ProgramLogic/Formula/`, replacing the unused `Encoded.cell`, or stay as single definitions in `World.lean`?
6. Is the spin-lock library of about 1,000 lines under `Modules/Queue` acceptable for review, when the mailbox shows a one-cell backend?
7. Should `Formula/` have one namespace scheme?
8. Keep the factorial in `Cells`, which depends on `Knowledge/KnotFactorial` (another lane) and is the only test of `Encoded.inv_alloc_self`?
