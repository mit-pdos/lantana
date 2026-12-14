# Findings of lane E4: the examples in `Examples/ProgramLogic/Tokens/`, `Stored/`, `Labels/`, `Contracts/`

Paths are under `no-step-index/NoStepIndex/` unless they start with `docs/` or `no-step-index/`.

## A. What changed after checking with `git grep`

I grepped every claim of "used only by my scope" and "used by nothing" across `no-step-index/NoStepIndex/`. Nine corrections:

1. **Saved predicates have other users.** `savedPred_alloc` and `savedPred_agree` are also used in `Examples/Model/Ghost/Saved.lean:106,113`, `Examples/Model/Ghost/Worlds.lean:129,144` and `Examples/Model/Labels/LabelSum.lean:359`. So Tokens/ is not what keeps them alive. The two instances `savedPred_persistent` and `HasRank.savedPred` should be judged with them.
2. **`not_fits_savedProp` is used**, in `Examples/Model/Ghost/Saved.lean:201,214`. It is not unused.
3. **`CallSpec.FitsAt.family_of_hasRank`** (`ProgramLogic/Level/Licence.lean:42`) is also used by `Static/TaskQueueStatic` through instance search (its docstring at :29 and :226 says so). ClosuresSpec is not its only user.
4. **`nspace_subset_univ`** (`Model/InvTower/Invariants.lean:69`) is also used by `Examples/ProgramLogic/Basics/Nested.lean` (6 hits).
5. **The floor's proof mode has its own tests**, in `Model/Tower/Floor.lean:378-487` (`namespace FloorTest`, eight `example`s). They cover:
   - `imodintro` with lower-rank hypotheses;
   - `fail_if_success imodintro` when a hypothesis's rank is too high;
   - an intuitionistic hypothesis kept across the introduction;
   - `RankLe` at an abstract rank;
   - `imod` and `icases` on a floor;
   - `iexact` into a floor;
   - `iexists`, `isplitl`, `iright` and `itrivial` under a floor.

   So `modalityFloor` and its instances are not used only by Stored/ and Tokens/, and most of the six instances I had called unused are exercised there. Instances cannot be confirmed by name, so I judge them as a family.

   No other example introduces a floor with `imodintro`. I checked the `imodintro` sites in CallbackTower, KnotFactorial, StoredTask, StoredTaskTotal, TwoLevels, MeasuredUpdate and LockedQueue: they introduce `|==>` or `fupd`.
6. **`pwp_invariance`** is also used by ContinuationInvariant. All its users are in my scope, so nothing changes.
7. **`floor_invP` and `not_fits_invP`** are named in the docstring of `ProgramLogic/Combined/Stored.lean:38-39`. StoredCodeFloor is still their only code user.
8. **The `invFam_*_level` variants**, precisely:
   - `invFam_alloc_level` is used by Closures and Static/.
   - `invFam_register_level`, `invFam_register_fresh_level` and `invFam_acc_level` have no use beyond their definitions.
   - `invFam_lookup_level` is used inside its own module (`InvFam.lean:337`).
9. **`queueCallsOf.pwp_runTask` and `queueCallsOf.pwp_worker` cannot be checked by grep.** `Library/TaskQueue.lean` has two theorems with each short name (:360 and :419; :375 and :427), so the claim that TaskQueueFloor is their only outside user rests on `usage.tsv` (medium confidence). `runTask_linked`, `foreverHyp`, `decr_pwp` and `LockedQueue.floor_isQueue` are confirmed by grep.

**Confirmed by grep:**
- the HeapLang lemmas (`erasedSteps_of_baseStep`, `not_notStuck_app_lit`, `erasedSteps_tail_baseStep_reshape`, `twp_faa`);
- `Anchored.eq_of_le_of_le_apply`;
- the anchored knowledge link is unused outside `Model/Contracts/Antitone.lean` (`Anchored.eq_knownAt`, `knownAt_eq`, `knownAt_tests`, `consistent`, `known_le`, `anchored_iff_knownAt`);
- the already-unused token lemmas;
- `hl_pures_to_closure`, which only Tokens/ uses;
- the module-level facts: `ProgramLogic/Combined/Stored` and `Model/Combined/Descent` are imported only by the root file, and `ProgramLogic/Stored/Judgment` only by the root file and `Combined/Stored`;
- the 16 files contain no knowledge or formula vocabulary in code.

**Effect on the conclusions:**
- Dropping Tokens/ leaves `Model/Saved/` and `ProgramLogic/Level/Licence` with users.
- The shortest demonstration of the floor's proof mode is `FloorTest`, inside the theory file. StoredCodeFloor part A is where it pays off on programs.
- StoredCodeFloor is still USEFUL, keep and trim, but it is now borderline ESSENTIAL only as the one code user of the stated limit `not_fits_invP`. It is no longer the only demonstration of the proof mode.

## B. Summary

The scope is 16 files and 8,327 lines: Tokens/ 10 files (4,061), Stored/ 2 (1,696), Labels/ 2 (1,011), Contracts/ 2 (1,559).

| File | Lines | Entered / last change | Class | Verdict |
|---|---|---|---|---|
| Stored/StoredCodeFloor | 1020 | 12-10 / 12-12 | CURRENT BUT PERIPHERAL | USEFUL, borderline ESSENTIAL (only code use of `not_fits_invP`). Keep and trim to part A and the boundary (about 780 lines); rename the directory. |
| Stored/TaskQueueFloor | 676 | 12-10 / 12-12 | LEGACY | DROP |
| Labels/NodeInvariants | 587 | 12-08 / 12-12 | CURRENT BUT PERIPHERAL | USEFUL; keeping it is optional |
| Labels/SameInvariantWP | 424 | 12-08 / 12-12 | LEGACY | DROP |
| Contracts/SlotContract | 861 | 12-08 / 12-12 | LEGACY as written; a library test | DROP, unless `Model/Contracts/` is kept and a program-level example of it is wanted |
| Contracts/ContinuationInvariant | 698 | 12-08 / 12-12 | LEGACY | DROP |
| Tokens/ClosuresSpec, Closures, ClosuresClient | 1909 | 12-10 or 12-11 / 12-12 | CURRENT BUT PERIPHERAL (the token library) | DROP, unless tokens stay a reviewed library |
| Tokens/OneShot, SavedFn, TokenQueue, TokenQueueClient, TokenQueueSaved, TokenQueueTwo, Submit | 2152 | 12-10 / 12-12 | LEGACY | DROP |

**Counts:**
- keep and trim: 1 file (1,020 lines, about 780 after trimming);
- optional keep: 1 file (587);
- merge: none;
- drop: 14 files (6,720 lines). This includes SlotContract (861) and the closures trio (1,909), which depend on the owner's answers.

**Facts behind the classes** (high confidence):
- No file imports or uses knowledge, the regimes, `Combined/`, the formula layer or replacement.
- They use:
  - the shared base;
  - the ranks foundation: `Fits`, `HasRank`, the floor, `RankLe`, `Ghost/Labels`, invariants;
  - HeapLang;
  - three libraries: Tokens, Saved and `Contracts/Antitone`.
- Labels/ and Contracts/ entered on 12-08: the first prototype's note-2 and note-3 experiments.
- Stored/ and Tokens/ entered on 12-10/11: the round "how a resource refers to code" (`no-step-index/README.md:1444-1513`).
- The 12-12 changes only carried them through the redesigns. Nothing changed in the formula rounds.

## C. Answers to the brief's questions

### Tokens/

**What the files test:**
- `Model/Tokens/{Tokens,TokensTower,InvFam}`.
- `HeapLang/TokensAdequacy`: `pwpAt_adequacy_tokAuth` :61, used only by `Closures.fn_adequacy`.
- `Model/Saved/Saved`, through ClosuresSpec and SavedFn. It has other users (correction 1).
- `ProgramLogic/Level/Licence`, for one instance.
- **Not** `ProgramLogic/Tokens/Table` (`CallSpec.Implements.invFam`). Its only user is `Static/TaskQueueStatic`.

**Declarations kept alive only by Tokens/** (grep-checked):
- `InvFam`: `invFam_alloc_of_level` :214, `invFam_acc` :166, `invFam_register_fresh` :131, and the instance `HasRank.invFam` :85.
- `Tokens`: `TokenG.tokAuth_alloc_list` :80, `TicketG.tokAuth_alloc_tkt_list` :120.
- `TokensTower`: `fits_tkt` :123, and the instances `HasRank.tkt` :142 and `instTicketG` :81.
- `HeapLang/TokensAdequacy`: `pwpAt_adequacy_tokAuth` :61.
- `HeapLang/Tactics.lean:191`: `hl_pures_to_closure`.

**Already unused:**
- `TokensTower`: `tokAuth_eq`, `tok_eq`, `tkt_eq`, `tokFree_eq`, `HasRank.tokFree`, `exists_heap_init_tokFree` (the last is used only inside its module);
- `TokenG.tokAuth_tok_false`;
- `invFam_register_level`, `invFam_register_fresh_level`, `invFam_acc_level`.

**Module level:**
- No theory module is used only by Tokens/; each token module also has a user in Static/.
- If Static/ (another lane) is dropped too, about 915 theory lines lose every program-level user: `Model/Tokens/{Tokens,TokensTower,InvFam}`, `HeapLang/TokensAdequacy`, `ProgramLogic/Tokens/Table`, `ProgramLogic/Level/Licence`. `Examples/Model/Tokens/NoUniversalTable` still imports `TokensTower`.
- `RegCam` stays: Mailbox, TaskQueueCode and StoredUpdate use it.

**Are tokens part of the theory?** No.
- §1-§5 of `docs/two-foundations.md` mention a token only once (line 92).
- §6 lists the token directories under the ranks foundation (line 524) and as derived libraries (lines 561-562).
- §6 lines 594-595: tokens are "separate libraries", not defined through knowledge.
- Text that contradicts this:
  - `NoStepIndex.lean:69`: "ghost names for the instances of a knowledge…";
  - `NoStepIndex.lean:120`: "a table of tokens is a consistent knowledge";
  - the title of `ProgramLogic/Tokens/Table.lean`;
  - `docs/consistent-knowledge.md:371,448`.

### Stored/

**What it tests:** the floor in the program logic of ranks alone.
- Both files import only a library (`TaskQueueCode` or `TaskQueueClient`) and `Level/Level`.
- **Neither tests `ProgramLogic/Stored/` or `ProgramLogic/Combined/Stored`.** Those two have no example user.
- StoredCodeFloor is the only code user of:
  - `not_fits_invP` (`Invariants.lean:391`), a limit stated at `docs/two-foundations.md:133`;
  - `floor_invP` (:386).
- With TaskQueueFloor, these are the only program uses of the proof-mode floor (`FloorTest` covers it in the theory file).

**Superseded?**
- TaskQueueFloor: yes, by `Library/TaskQueueKnown`, whose docstring (:33-36) itself places it among the earlier queues, and by `Modules/Queue`.
- StoredCodeFloor part A: no. The floor is current (§2; §5 reads call leaves "through a floor").
- StoredCodeFloor part B: superseded in purpose by `Knowledge/StoredTask` and `Formula/Slot`.

### Labels/ and Contracts/

**What they use:**
- **Labels/** uses names from `Ghost/Labels` and `invU`. It uses nothing from `Model/Labels/` or `Combined/Block`.
- **SlotContract** uses `Model/Contracts/Antitone`. It is the only user of `Anchored.eq_of_le_of_le_apply` :86, and does not use the knowledge link of anchored fixed points, which nothing uses.
- **ContinuationInvariant** uses `Examples/Model/Contracts/Continuation`.
- Neither uses `Combined/Descent`, which has no user.

**Are those libraries part of the theory?**
- `Model/Labels/` with `Block` and `Model/Contracts/` are "derived, to read on demand" (§6, lines 558-560).
- `Ghost/Labels` is part of the theory (§2).

### Document citations

- **`docs/two-foundations.md` and `docs/consistent-knowledge.md`** cite none of the 16 files.
- **`no-step-index/README.md`** cites them throughout:
  - :245 (`knot_safe`, `mainO_safe`);
  - :290-292 (reading items 6 and 7);
  - :354-355, :361-362 (the mechanism table);
  - :1444-1513 (how a resource refers to code);
  - :1856-1875 (functions with their own specification);
  - :1997-2014 (the note-2 and note-3 tables);
  - :2031-2038;
  - :2136-2148 (R6);
  - :2340-2350 (the Lantana correspondence).
- **Other documents:**
  - `docs/simplifying-the-port.md` (44, 98, 400, 410, 588, 747-754, 973, 981, 1140, 1255, 1350-1351): proposal 1 rests on Stored/;
  - `docs/self-referential-contracts-without-step-indexing.md:113,123,231-232`;
  - `docs/stratified-model-and-anchored-fixed-points-digest.md:184,395`;
  - `docs/task-queue-without-step-indexing.md:604,719-720`;
  - `docs/studying-the-prototype.md:294-303,346`;
  - `docs/no-step-index-review-guide.md:568-613`.
- **One citation is wrong.** `docs/no-step-index-review-guide.md:579` and `no-step-index/README.md:361` call SameInvariantWP "the solution of a block". It uses no block and no knowledge: it fixes `cellDec Even` (:126) and solves by hand (`cellF_fixed_iff` :277).

### If all four directories were dropped

**Theory declarations with no code user left** (grep-checked; instances judged as families):
- the Tokens/ list above;
- `Floor.lean`: `floor_le` :119, `floor_mono` :114 (it has internal users only), and the proof-mode instances. These keep only `FloorTest`;
- `RankLe` and `HasRank` instances (`FitsBelow.of_hasRank`, `RankLe.refl/succ_succ/nat_succ`, `RankEq.max_*`, `HasRank.lift`). By name they cannot be confirmed, and `FloorTest` uses `RankLe`;
- `Invariants.lean`: `floor_invP` :386, `not_fits_invP` :391 (a stated limit; the theorem stays);
- `HeapLang/Exec.lean`: `erasedSteps_of_baseStep` :35, `not_notStuck_app_lit` :42, `erasedSteps_tail_baseStep_reshape` :65;
- `HeapLang/Total.lean`: `twp_faa` :59;
- `HeapLang/Reshape.lean`: `pwp_rec_reshape_coind` :288;
- `ProgramLogic/Level/Adequacy.lean`: `pwp_invariance` :90, `pwp_progress` :118;
- `ProgramLogic/Judgment/Judgment.lean`: `pwp_pure_step` :630, `pwp_pure_step_coind` :636, the instance `elimModal_bupd_gwp` :386;
- `Model/Contracts/Antitone.lean`: `Anchored.eq_of_le_of_le_apply` :86.

**Examples in other lanes that lose their only importer:**
- `Examples/Model/Labels/Calculations.lean` (331), imported only by SameInvariantWP;
- `Examples/Model/Contracts/Continuation.lean` (535), imported only by ContinuationInvariant.

**`Library/` declarations that lose their outside users:**
- confirmed by grep: `runTask_linked`, `foreverHyp`, `decr_pwp`, `LockedQueue.floor_isQueue`;
- `queueCallsOf.pwp_runTask` and `pwp_worker`: medium confidence (correction 9);
- used only by TaskQueueFloor and the Tokens/ queue files: `TaskQueue.flagInv` and `wait_spec`.

**Main statements:** none loses its only test.
- storage, names and the laws of the floor: `Foundations/Storage`, Mailbox, CallbackTower, `Model/Labels/Lookup`, the Formula examples, `FloorTest`;
- the knot: `Foundations/Callback`, `StoredTask.knot_isTask`, KnotFactorial;
- mixed variance: `WorldUpdate`;
- anchored fixed points: `Examples/Model/Contracts/*`.

## D. Per-file reports

**Stored/StoredCodeFloor (1020).** CURRENT BUT PERIPHERAL. USEFUL, borderline ESSENTIAL.
- **Part A:**
  - `isFun` :153, persistent and ranked by instance search (:161, :164);
  - rules: `isFun_le` :167, `isFun_call` :171, `isFun_call_post` :182, `isFun_weaken` :195, `isFun_weaken_floor` :212, `isFun_intro` :231, `isFun_intro_coind` :252;
  - programs: `twice_spec` :288, `repeat_spec` :374, `sumTo_spec` :422, `mkCounter_spec` :471, `mkCounterInv_spec` :499, the cell :557-587, `mainA_safe` :691.
- **Boundary:** `floor_isCell` :712, `not_fits_isCell` :717, the `fail_if_success` instance check :721, `mkCaller_spec` :731, `storeCaller_spec` :751.
- **Part B:** `isTask` :799, `recv_spec` :890, `mainB_safe` :1010.
- **Alone:** the code use of `not_fits_invP` and `floor_invP`; `floor_le`.
- **Overlap:** `FloorTest` (proof mode); StoredTask and Slot (part B); ClosuresClient (counters).
- **Dependency:** `Library/TaskQueueCode`, for `QBase` and `QIface` only. This is incidental.
- **If kept:**
  - Keep part A and the boundary.
  - Rename the directory (for instance `Floor/` or `Ranks/`).
  - Fix the boundary docstring (:79-82). It points at drop candidates; point it at `StoredTask.knot_isTask` and `Foundations/Callback` instead.
  - Update README :290 and :2340ff if part B goes.

**Stored/TaskQueueFloor (676).** LEGACY; DROP.
- What it shows: `queueCallsF` :102, `isQueueF` :185, `queue_linkF` :287, `oneShot_spec` :501, `main_safeF` :638.
- `not_fits_isQueueF` :656 repeats `LockedQueue.not_fits_isQueue`.
- Superseded by `TaskQueueKnown` and `Modules/Queue`.
- Depends on `Library/TaskQueueClient`.

**Labels/NodeInvariants (587).** CURRENT BUT PERIPHERAL; USEFUL, keeping it is optional.
- What it shows:
  - names `NodeLabel.node` :73, `NodeLabel.stratified_interp` :94;
  - `isNode` :107, `isNode_acc` :152;
  - `traverse_spec` :337, `knot_spec` :398, `knotPar_spec` :451;
  - why native invariants cannot tie a cycle: `not_forall_succ_rank_le` :522, `not_succ_le_and_succ_le` :532;
  - `knot_safe` :549, `knotPar_safe` :564.
- Overlap: Mailbox (names of rank 0 whose bodies own rank-0 handles), `Model/Labels/Lookup`, CallbackTower.
- No dependency on other examples.
- If kept: move it out of `Labels/`, check the `set_option linter.heapLang.freeVars false` at :174, and fix README :361.

**Labels/SameInvariantWP (424).** LEGACY (12-08, note 2); DROP.
- What it shows: `wspec_iff` :237, `cellF_fixed_iff` :277, `not_monotone_vspec` :413, `not_antitone_vspec` :419.
- "What was awkward" section and "(added)" notes at :61-80.
- Alone: `erasedSteps_of_baseStep`, `twp_faa`, and the import of `Calculations`.
- Superseded by claims (StoredTask, `Formula/Cells`) and by `WorldUpdate`, which `docs/consistent-knowledge.md:234,411` cites.

**Contracts/SlotContract (861).** LEGACY as written, CURRENT BUT PERIPHERAL as a library test. DROP, depending on question 2.
- What it shows: `anchored_good` :426, `rel_good_eq_good` :562, `not_monotone_rel` :697, `not_antitone_rel` :705, `pwp_switch` :714, `client_safe` :788, the non-tail limits :804-847.
- "What was awkward" section at :122-145.
- Alone: `Anchored.eq_of_le_of_le_apply`, `not_notStuck_app_lit`, `erasedSteps_tail_baseStep_reshape`, `pwp_progress`, `pwp_pure_step`.
- It is the only program-level example of anchored fixed points, and it does not use their knowledge reading.

**Contracts/ContinuationInvariant (698).** LEGACY; DROP.
- What it shows: `SlotModel` :149, `slotBody_iff_cwp` :202, `relayPar_safe` :491, `toy_relayPar_safe` :675.
- Depends on `Examples/Model/Contracts/Continuation`.
- "What was awkward" at :99-120; the note "added to `Model/Heap/Heap.lean`" at :77.
- Overlap: `Modules/Relay` and `RelayPair`.

**Tokens/ import chain:**
- ClosuresSpec ← Closures ← {ClosuresClient, OneShot, SavedFn, TokenQueue};
- TokenQueue ← {TokenQueueClient, TokenQueueTwo};
- {SavedFn, TokenQueueClient} ← TokenQueueSaved ← Submit.

OneShot and the queue files also import `Library/LockedQueue` and `Library/TaskQueueClient`.

**The closures library: CURRENT BUT PERIPHERAL, DROP unless tokens are kept.**
- ClosuresSpec (784):
  - `fnCreate` :179, `fnCall` :209, `fnCalls` :301, `fnIface` :306;
  - `TableFits` :375, `fnCalls_fitsAt` :451;
  - client rules :473-585; the saved table :659-732.
- Closures (710):
  - `fnFam` :255, `fn_implements` :498, `fn_link` :521, `fn_adequacy` :694;
  - its docstring cites `Kernel/Store.lean` (:59).
- ClosuresClient (415): `spin_spec` :62, `knot_spec` :166, `counters_spec` :316, the `*_safe` theorems :377-402.

**The queue and saved-function variants: LEGACY, DROP.** They belong to the 12-10 round and are superseded by claims, TaskQueueKnown and `Modules/`.
- OneShot (447): `submit_spec` :292, `mainO_safe` :438. It cites `Kernel/Store` (:18).
- SavedFn (254): `isFn` :77, `hasRank_isFn` :104, `isFn_call` :154, the floor example :205, `fn_adequacy_saved` :242. Superseded by call leaves and `Modules/Contracts` `Call`.
- TokenQueue (288): `isTQ` :102, `put_spec` :137, `take_spec` :163. It is README reading item 7.
- TokenQueueClient (359): `mainT_safe` :350.
- TokenQueueSaved (335): `mainS_safe` :325.
- TokenQueueTwo (221): `mainTwo_safe` :212. Overlap: `Static/TaskQueueCompose`, `Modules/RelayPair`.
- Submit (248): `mainSub_safe` :238. Superseded by `Modules/Facade` and `Application`.

## E. Cross-cutting findings

1. The scope exercises only the ranks foundation and libraries.
2. What survives on the current design: the floor as storage with ranks alone (StoredCodeFloor part A); names at one rank (NodeInvariants); optionally, the token library.
3. The directory names `Stored/`, `Labels/` and `Contracts/` collide with theory directories that these examples do not test.
4. SameInvariantWP and NodeInvariants are misdescribed as blocks (review guide :579, README :361).
5. The token vocabulary conflicts with §6 lines 594-595 (`NoStepIndex.lean:69,120`, `Table.lean`).
6. Docstrings carry history:
   - "What was awkward" sections and "(added)" notes;
   - citations of `Kernel/Store`;
   - TokenQueueTwo's citation of `Static/`;
   - the boundary docstring of the kept file citing drop candidates.
7. `Library/` declarations lose their users if TaskQueueFloor and the Tokens/ queues go (§C).
8. The port lane's documents rest on Stored/. Confirm with that lane before dropping TaskQueueFloor.

## F. Smallest set and grouping

- **Minimal:** StoredCodeFloor part A and the boundary, renamed. It is the one code use of the stated limit `not_fits_invP`, and the program-level use of the floor's proof mode, which `FloorTest` tests in the theory file.
- **Optional:**
  - NodeInvariants;
  - SlotContract, if `Model/Contracts/` is kept;
  - the closures trio, if tokens are kept.
- **Grouping:** one ranks-only directory (for instance `Examples/ProgramLogic/Ranks/` or `Basics/`). SlotContract would go beside the model-level contract examples; the closures trio would stay in `Tokens/`.

## G. Worth keeping beyond the bare theory

1. **The floor as a proof-mode modality.**
   - What: `modalityFloor` (`Floor.lean:286`), its instances :297-370, `FitsBelow` and the `RankLe` instances (`RankLe.lean:43-97`), `HasRank.floor` :78, `floor_persistent` :122.
   - Before: `floor_intro` with the `Fits` of every hypothesis proved by hand. After: `imodintro`, with ranks checked by instance search, and the proof mode working through floors.
   - Used by: `FloorTest` (`Floor.lean:378-487`, 105 lines, the shortest demo), StoredCodeFloor, TaskQueueFloor, TokenQueueSaved, Submit.
   - State: clean. **KEEP AS IT IS** (the Model lane decides).
   - StoredCodeFloor part A is where it pays off on programs (`isFun_intro` :231, `twice_spec` :288, `mkCounterInv_spec` :499, boundary :712-727).
   - Not superseded: formula codes carry their fitting, so the current examples never introduce a floor by hand.
2. **`isFun`, the nested triple as a floor** (`StoredCodeFloor.lean:153-270`, about 120 lines).
   - Gain: a function specification at any Pre/Post that can be stored in an invariant.
   - **KEEP AND TIDY**, inside the example. Its knowledge-based counterpart is a claim about a call.
3. **Closed adequacy.**
   - **KEEP ONE:** `mainA_safe` (`StoredCodeFloor.lean:691`, five lines).
   - Not worth keeping: `fn_adequacy` (`Closures.lean:694`) and `fn_adequacy_saved` (`SavedFn.lean:242`).
   - The current demos are `Modules/QueueLink.application_safe` :71 and `Formula/Link.safety` :224.
4. **`TableFits` and `fnCalls_fitsAt`** (`ClosuresSpec.lean:375,451`) and **`hasRank_isFn`** (`SavedFn.lean:104`). **NOT WORTH KEEPING**: `Formula.Encoded`, `FragmentIn` and `AlgebraIn` do the same job better.
5. **The closures interface** (`ClosuresSpec.lean:306-585`, `fn_link` at `Closures.lean:521`, 1,494 lines). **NOT WORTH KEEPING**: `Modules/Contracts` with `Registration` do the same better. If tokens are kept, it is the one to keep, with `ClosuresClient.knot_spec` :166 as its demo.
6. **`SlotModel`** (`ContinuationInvariant.lean:149`). NOT WORTH KEEPING: used once.
7. **`hl_pures_to_closure`** (`HeapLang/Tactics.lean:191`). No user after the drop; the HeapLang lane decides.
8. **`isNode` and `isNode_acc`** (`NodeInvariants.lean:107,152`). KEEP if NodeInvariants is kept; Mailbox shows the same pattern.

`Formula/` and `Modules/` show items 3, 4 and 5 better. For items 1 and 2, `FloorTest` and StoredCodeFloor remain the demonstrations.

## H. Questions for the owner

1. Is the token library a reviewed library? About 915 theory lines lose all program-level users if both Tokens/ and Static/ go. If it is kept, keep only the closures trio and its knot.
2. Is `Model/Contracts/` kept, and if so, is SlotContract its program-level example? Note that the knowledge link `Anchored.eq_knownAt`, which `docs/consistent-knowledge.md:402` cites, has no user.
3. Is the floor's proof mode part of the user interface? If so:
   - Is `FloorTest` enough, or is StoredCodeFloor part A also wanted?
   - May its directory be renamed?
   - Is part B wanted?
4. May TaskQueueFloor go? `docs/simplifying-the-port.md` and README R6 use it as evidence.
5. Is NodeInvariants wanted, or does Mailbox suffice?
6. For the theory lanes: `ProgramLogic/Stored/` and `Combined/Stored` have no example user.
