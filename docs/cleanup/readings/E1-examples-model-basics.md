# Findings of lane E1: the examples in `Examples/Model/` and in `Examples/ProgramLogic/Basics/`, `Foundations/`, `Knowledge/`

I re-checked every "only this example uses it" claim with `git grep` over `no-step-index/NoStepIndex/`. Several claims were wrong, and the findings below are corrected.

# What the re-check changed

1. **`savedProp_agree` is not tested only by `Ghost/Saved`.** `Ghost/Worlds` uses it in `example`s (:65, :94, :140), and so does `Labels/LabelSum:215`. So `Ghost/Saved` is not needed for that main theorem. It is the only user of `not_fits_savedProp` (`Saved.lean`), which is a theory statement, in its nesting section.
2. **Many "kept alive only by example X" claims were wrong.** The usage data's theory column leaves out uses inside the declaring module itself, and those uses are often by other theory lemmas. Corrected:
   - `saved_alloc_dep` is used by `saved_alloc` (`Saved.lean:85`); SavedSelf keeps nothing alone.
   - `saved_alloc` is used by `savedProp_alloc` (:123), `savedFam` by the saved predicates (:191), `storable_name` by `storable_iff` (`Ghost/Labels.lean:100`). LabelSum keeps no declaration alone.
   - Of the 15 I listed for Lookup, 9 are used by the theory: `dec_invP_label`, `invU_alloc_dep`, `inv_acc_raw`, `fits_tag`, `RegF.single_valid_iff`, `blockGfp_coind`, `blockLfp_ind`, `decAt` (also LabelSum), and `isFixedPoint_blockLfp`, an instance. Lookup alone keeps 6.
   - Others used inside their own module:
     - `knownAt_elim`, and `RCell.pending/shot/empty`: so StoredUpdate alone keeps `known_elim_true` and the `RCell.shot_coreId` instance.
     - `Pred.true_holds`, and `Pred.emp_entails_iff` (also Ghost/Saved): so WorldUpdate keeps nothing alone.
     - `erasedStep_of_baseStep_reshape`, `Claims.AtLevel.fits_tglobal`, `Claims.known_gwp_weaken_post`, `Anchored.le_of_le_apply`, `eq_cross_preimage`.
   - `fits_savedProp` is also used by Worlds and by `Saved.lean`; Storage alone keeps only `native_exact`.
   - `fits_known` (`Support.lean:66`) is used in its own module by `fits_knownAt` (:97) and `two_routes` (:157). StoredUpdate and MeasuredUpdate are only the direct example users.
3. **Corrected count.** Counting own-module uses, 63 theory declarations have exactly one user and it is in my scope; `git grep` confirms 57. The rest are generic or ambiguous names (`Runs.single`, `Runs.trans`, `HasRank.mono`, BIFix `lfp_mono`/`gfp_mono`, `TGlobal.tknown_twp`) or instances found by instance search. Instances (`HasRank.savedProp`, `HasRank.ownBaseIn`, `HasRank.ownBaseNamed`, `fromAssumption_fupd`, `RCell.shot_coreId`) should be judged as an interface, not per name. My earlier "about 120" was wrong.
4. **Module-level claims are confirmed by the imports.** Each of these has only the listed importers besides the root `NoStepIndex.lean`:
   - `Model/Inv/Flat`: CallbackFlat.
   - `Model/Combined/Block`: Lookup.
   - `Model/Regimes/BIMeasure`: MeasuredUpdate.
   - `Model/Regimes/Strata`: TwoLevels.
   - `Model/Contracts/Reflection`: RelationalTests and Switch.
   - `Model/Combined/Descent`: nothing.
   - `Model/Saved/Saved`: examples only, no theory module.
5. **Main theorems confirmed as tested only in my scope:**
   - `ownBaseNamed_alloc` (BaseNames).
   - `two_routes` (CallbackTower).
   - `same_on_support` (CallbackDecoder).
   - `Flat.instRegistry` (CallbackFlat).
   - `fits_fupd` (StoredUpdate, MeasuredUpdate).
   - `fits_known` directly (StoredUpdate, MeasuredUpdate).
   - `Claims.AtLevel.fits_known`: only CallbackDecoder, CallbackTower, StoredTask, KnotFactorial and TwoLevels use it. The formula layer uses `AtLevel.fits_global`, from which it is derived.

# Summary

- **Scope:** 35 files, 11,153 lines (Model 23, ProgramLogic 12). No `sorry`, `axiom` or `set_option`.
- **By verdict:**
  - **ESSENTIAL:** 12 files, 2,654 lines.
  - **USEFUL:** 11 files, 3,248 lines.
  - **DROP:** 12 files, 5,251 lines. 1,728 of those lines (Lookup, LabelSum, Continuation, RelationalTests, PositiveCone) depend on your decision about two libraries.
- **By class:** CURRENT 18, CURRENT BUT PERIPHERAL 8, LEGACY 9.
- **Plan:** keep as is 9, keep and trim 9, move or merge 4, drop 12 (plus StoredTaskTotal optionally). That keeps about 5,500 lines, about 4,500 after trims. The smallest complete set is 14 files, about 3,350 lines.

**Main findings**
1. **The six Foundations files are minimal; five of them are the only test of something:**
   - Storage: `native_exact`.
   - TwoClaims: `known_mem`, `set_le_iff`, `prop_sInf_iff`, and the doc's two-claims example.
   - CallbackFlat: the only importer of `Inv/Flat` (`Flat.instRegistry`, a main theorem).
   - CallbackTower: `two_routes`.
   - CallbackDecoder: `same_on_support`.
   - Callback is the shared proof.
2. **They are not complete.** The model directory has each foundation alone but nothing for the two together. `fits_known` and `fits_fupd`, the headline combination statements, are applied directly only by `Model/Knowledge/StoredUpdate` and MeasuredUpdate. Moving StoredUpdate (trimmed) into `Examples/Model/Foundations/` would match `two-foundations.md:551`.
3. **BaseNames** alone tests `ownBaseNamed_alloc` and the named part of `Ghost/Base`. **TwoLevels** alone tests "levels are strata" (`Regimes/Strata`, `known_le_known`). **KnotFactorial** is the only example of claims with a result and of total claims in a combined example.
4. **Contracts (3,435 lines) looks LEGACY.** `anchored_iff_knownAt` (`Model/Contracts/Antitone.lean:280`) shows anchored fixed points are a case of knowledge at a cut. Switch/* is a port of a Rocq proof of concept and the logic now does the context switch in `Examples/ProgramLogic/Kernel/`. The docs still list the library, so this is your call.
5. **Clearly LEGACY:** ProofMode, Calculations (`SameInvariantWP` imports it), MixedFixpoint (together with `PL/Compose/MixedFixpoint`).
6. **Lint pairs with `PL/Formula/Cells.lean`:** `CallbackFlat.demo_safe`↔`Cells.exchange_safe` and `KnotFactorial.main_result`↔`Cells.factorial_result` are the same closed statements reached by different routes. Keep both sides.
7. **Cross-cutting issues:**
   - The one-shot algebra exists three times (`WorldUpdate.Token`, `MeasuredUpdate.Token`, `RCell`).
   - Ten "What was awkward" sections, about 220 lines.
   - Four namespace conventions; example declarations sit in the theory namespace `Lattice`.
   - The NegativeFixpoint docstring describes the first prototype's ways around the limit.

**Worth keeping beyond the bare theory**
- **Foundation hidden behind an interface:** `Callback.lean` (`Layout`, `Realizes`). One proof, realized on the flat world by `rfl` and on the tower in 3 lines. KEEP AS IT IS.
- **Closed adequacy in a few lines:** CallbackFlat, CallbackTower, OrdinalHeap (at ω+1), KnotFactorial. KEEP.
- **Instance search, one world as a product of components:** `Ghost/Worlds` (also exercises `savedProp_agree`, `savedProp_alloc`, `dec_native`, `fupd_soundness`), plus the `HasRank` examples of Nested. KEEP AND TIDY.
- **Rank instances supplied by a user:** BaseNames, and OrdinalHeap for a limit rank. KEEP ONE OF SEVERAL.
- **Mutable higher-order ghost variable without a later:** `Ghost/Saved` (`AuthPtr`). Optional.
- **HeapLang tour:** HeapLangBasic. KEEP if the instance should be quick to review.
- **Duplicate token algebras:** NOT WORTH KEEPING; use `RCell`.

**Questions for you**
1. Is `Model/Contracts/` (anchored fixed points) part of the theory?
2. Is the block library (`Model/Labels`, `Combined/Block`) part of it? Are LabelSum's sums of signatures superseded by fragments?
3. Are the regimes `Measure`/`BIMeasure` and `Strata` theory or library?
4. Keep the limits of invariants and tables (InvNotCovariant, NoUniversalTable)?
5. For the same-statement pairs, rename them or add a lint exception?
6. Should `Model/Foundations/` gain StoredUpdate, and should the cited limits move next to TwoClaims?
7. Is KnotFactorial's total half enough, so that StoredTaskTotal can go?

# Full findings

Paths are relative to `no-step-index/NoStepIndex/` unless they start with `docs/` or `scripts/`. "Alone keeps alive" means: no use in any other file (theory or example) and no use inside its own module, confirmed by `git grep`. (F) marks a fact and (J) a judgment, with confidence.

## 0. Table

| File | Lines | Verdict | Class | Action |
|---|---|---|---|---|
| Model/Basics/NegativeFixpoint | 61 | ESSENTIAL | CURRENT | Rewrite docstring :23–34; add namespace. |
| Model/Basics/ProofMode | 90 | DROP | LEGACY | Drop. |
| Model/Foundations/Storage | 54 | ESSENTIAL | CURRENT | Keep. |
| Model/Foundations/TwoClaims | 49 | ESSENTIAL | CURRENT | Rename `valid` (lint). |
| Model/Ghost/BaseNames | 120 | ESSENTIAL | CURRENT | Keep. |
| Model/Ghost/Saved | 475 | USEFUL | CURRENT; the mutable part is PERIPHERAL | Trim to about 150: nesting plus one pointer variant. |
| Model/Ghost/SavedSelf | 58 | USEFUL | CURRENT | Keep, or merge into Storage. |
| Model/Ghost/Worlds | 161 | USEFUL | CURRENT | Keep. |
| Model/Knowledge/StoredUpdate | 420 | ESSENTIAL | CURRENT | Trim; move to Model/Foundations. |
| Model/Knowledge/MeasuredUpdate | 581 | USEFUL | PERIPHERAL | Keep only with the measured regime; `RCell` for `Token`. |
| Model/Labels/WorldUpdate | 230 | ESSENTIAL | CURRENT | Move out of Labels; `RCell` for `Token`. |
| Model/Labels/Calculations | 331 | DROP | LEGACY | Inline about 30 lines into SameInvariantWP, or drop both. |
| Model/Labels/Lookup | 805 | DROP (your call) | PERIPHERAL | Goes with the block library. |
| Model/Labels/LabelSum | 388 | DROP (your call) | PERIPHERAL, perhaps LEGACY | Goes with the block library. |
| Model/Order/MixedFixpoint | 202 | DROP | LEGACY | Drop with PL/Compose/MixedFixpoint (51). |
| Model/Tokens/NoUniversalTable | 98 | USEFUL | PERIPHERAL | Goes with the Tokens library; add namespace. |
| Model/Contracts/RelationalTests | 910 | DROP | LEGACY (your call) | Drop with the library. |
| Model/Contracts/PositiveCone | 372 | DROP | LEGACY (your call) | Drop with the library. |
| Model/Contracts/Continuation | 535 | DROP (your call) | PERIPHERAL | PL/Contracts/ContinuationInvariant imports it. |
| Model/Contracts/Switch/* (4) | 1,618 | DROP | LEGACY | Drop. |
| PL/Basics/HeapLangBasic | 210 | USEFUL | PERIPHERAL | Keep or drop. |
| PL/Basics/InvNotCovariant | 285 | USEFUL | PERIPHERAL | Keep if limits of invariants are wanted. |
| PL/Basics/Nested | 351 | USEFUL | CURRENT | Remove the duplicated examples. |
| PL/Basics/OrdinalHeap | 159 | USEFUL | CURRENT | Keep. |
| PL/Foundations/Callback | 222 | ESSENTIAL | CURRENT | Keep. |
| PL/Foundations/CallbackFlat | 100 | ESSENTIAL | CURRENT | Keep. |
| PL/Foundations/CallbackTower | 219 | ESSENTIAL | CURRENT | Keep. |
| PL/Foundations/CallbackDecoder | 89 | ESSENTIAL | CURRENT | Keep, or merge into CallbackTower. |
| PL/Knowledge/StoredTask | 501 | USEFUL | CURRENT | Shared setting; trim notes. |
| PL/Knowledge/KnotFactorial | 551 | ESSENTIAL | CURRENT | Trim notes. |
| PL/Knowledge/StoredTaskTotal | 369 | USEFUL | PERIPHERAL | Drop candidate. |
| PL/Knowledge/TwoLevels | 539 | ESSENTIAL | CURRENT | Trim notes. |

Effects outside my scope:
- Calculations: `PL/Labels/SameInvariantWP` (424 lines) imports it.
- Continuation: `PL/Contracts/ContinuationInvariant` (698) imports it.
- LabelSum and Lookup: `PL/Compose/TaskQueueLock` and what imports it.
- Callback and KnotFactorial must stay, because `PL/Formula/Cells` and `Client` import them.

## 1. Per file

### Model/Basics

**NegativeFixpoint** (61 lines; 2026-12-10; declared in the root namespace, :36)
- **Shows (F):** `curry` :44 and `no_negative_fixpoint` :56. Pure BI.
- **Keeps alive alone:** nothing.
- **Cited:** `consistent-knowledge.md:412` (§2.1 "no solution"); README:1118, 1460.
- **Overlap:** `TwoClaims.no_solution` is the same limit on a lattice.
- **Verdict:** ESSENTIAL, CURRENT (J high).
- **Fixes:**
  - The docstring :23–34 lists the first-prototype ways around the limit (Iface, token tables, floor) and does not name consistent knowledge.
  - It cites `Iface` in `Judgment/WeakestPre.lean`; the declaration is at `Judgment/Iface.lean:35`.
  - Add a namespace and move the file next to TwoClaims.

**ProofMode** (90 lines)
- **Shows (F):** `example`s of the proof mode on `Pred M`. Its docstring says "Nothing here is used elsewhere". Only the review guide :404 cites it.
- **Verdict:** DROP, LEGACY. A smoke test whose question is settled.

### Model/Foundations

**Storage** (54 lines)
- **Shows (F):** `receipt_rank` :33, `save_twice` :42.
- **Keeps alive alone:** `native_exact`. It shares `savedProp_alloc` and `fits_savedProp` with Worlds and others.
- **Cited:** `two-foundations.md:123`.
- **Verdict:** ESSENTIAL, CURRENT.

**TwoClaims** (49 lines)
- **Shows (F):** `first_known` :32, `second_not_known` :38, `no_solution` :43.
- **Keeps alive alone:** `Lattice.prop_sInf_iff`, `set_le_iff`, `known_mem`.
- **Doc check:** the text at `two-foundations.md:177–181` is correct, since `Generated` contains ⊤.
- **Verdict:** ESSENTIAL, CURRENT.
- **Fix:** `valid` :26 is a lint finding (lint5:6). It is the validity of the theory, so it may need an exception.

### Model/Ghost

**BaseNames** (120 lines)
- **Shows (F):** `tok_alloc` :47, `tok_exclusive` :51, `tok_update` :57, `fits_tok` :61, `hasRank_tok` :65, and two components found by `BaseIn` :79–82.
- **Keeps alive alone (F):** `ownBaseNamed_alloc` (a main theorem), `ownBaseNamed_op`, `_valid`, `_update`, `fits_ownBaseNamed`. `BNamed`, `ownBaseNamed` and the `HasRank.ownBaseNamed` instance are used only by this named part (`Ghost/Base.lean:171–216`).
- **Verdict:** ESSENTIAL, CURRENT.

**Ghost/Saved** (475 lines; namespace `SavedExamples`)
- **Shows (F):**
  - Alloc/agree :68–118. Worlds and LabelSum also use `savedProp_agree`.
  - Non-vacuity :120–155.
  - Rank nesting :156–220: the only use of `not_fits_savedProp`.
  - The mutable ghost variable twice: ExclPtr :241–290 and AuthPtr :292–475.
- **Keeps alive alone:** `HeapCam.lookup_of_valid_auth_op_frag`.
- **Verdict:** USEFUL. The nesting part is CURRENT; the mutable part is PERIPHERAL.
- **Trim (J med):**
  - Drop the alloc/agree section (Worlds and Storage cover it).
  - Keep the nesting section and AuthPtr, about 150 lines in total.
  - Drop the notes :36–52 and rename the namespace.

**SavedSelf** (58 lines)
- **Shows (F):** `exists_savedProp_self` :45, `not_fits_selfD` :52. This is storage by the meanings of names, the second route of `storable_iff`.
- **Keeps alive alone:** nothing; `saved_alloc_dep` is used by `saved_alloc`.
- **Verdict:** USEFUL, CURRENT. Merging it with Storage (about 110 lines) would put both routes in one file.

**Worlds** (161 lines)
- **Shows (F):**
  - `InvIn`, `GhostIn` and `UCMRA` of TwoGF/ThreeGF found by instance search (:35–55, :109–119).
  - Saved propositions allocated and agreeing, kept in an invariant one rank up (:59–80).
  - Adequacy by rank (:83–124).
  - In `example`s it uses `savedProp_alloc`, `savedProp_agree`, `dec_native`, `fits_savedProp` and `fupd_soundness`.
- **Keeps alive alone:** nothing.
- **Verdict:** USEFUL, CURRENT. It is the shortest display of the one-world-GF user interface.

### Model/Knowledge

**StoredUpdate** (420 lines)
- **Shows (F):** a masked update over `cut (succ r)` stored at rank `r`.
  - `fits_update` :209 (via `fits_known`), `dec_slot_update` :222, `slot_run` :299.
  - `finish_update` :335, `copy_update` :357.
  - `main` :366, `main_adequate` :386.
  - `update_valid_true` :394: without the guard every claim is valid.
  - At a cut: `fits_updateAt` :407, `slot_runAt` :412.
- **Keeps alive alone:** `known_elim_true` and the `RCell.shot_coreId` instance.
- **Only direct example users, with MeasuredUpdate:** `fits_known`, `fits_fupd`. It is also the only example user of `fits_knownAt`, which `Combined/Block` uses as well.
- **Cited:** `consistent-knowledge.md:246, 252, 421`.
- **Verdict:** ESSENTIAL, CURRENT.
- **Changes:** move it to Model/Foundations; drop the notes :91–102.

**MeasuredUpdate** (581 lines)
- **Shows (F):** `pre_stored`, `stored_run`, `run_slot`, `client`, `client_nat`.
- **Keeps alive alone:** `fits_measured`, `known_measured_le`, `measured_intro`, the instance `fromAssumption_fupd`, and the module `Regimes/BIMeasure`.
- **Duplication:** `Token` :119–190 is `WorldUpdate.Token` again, and both are `RCell`.
- **Verdict:** USEFUL, PERIPHERAL.
- **Fixes:** `slotNames` is a lint finding; drop the notes :97–111.

### Model/Labels

**WorldUpdate** (230 lines)
- **Shows (F):** `worldUpd` :136, `not_monotone_worldUpd` :215, `not_antitone_worldUpd` :222.
- **Keeps alive alone:** nothing.
- **Cited:** `consistent-knowledge.md:234, 411`.
- **Verdict:** ESSENTIAL, CURRENT.
- **Changes:** move it out of Labels. Replace its token code :29–130 with `RCell` (med: check that the three rows still hold).

**Calculations** (331 lines)
- **Shows (F):** note-2 set calculations.
- **Keeps alive alone:** `Lattice.env_prop_iff`.
- **Imported by:** SameInvariantWP (:5, :100, :266–287).
- **Verdict:** DROP, LEGACY.

**Lookup** (805 lines)
- **Shows (F):** a lookup block whose least and greatest solutions differ (`lookupGfp_not_entails_lookupLfp`, `lookup_strict_gain`).
- **Keeps alive alone:** `tag_agree_mk`, `tag_rank`, `decAt_mono`, `dec_eq_decAt`, `fits_decAt`, `not_fits_of_entails_tag`. It is the only importer of `Combined/Block`.
- **Verdict:** PERIPHERAL. Drop with the block library; if kept, trim (notes :76–113).

**LabelSum** (388 lines)
- **Shows (F):** a sum of signatures and blocks.
- **Keeps alive alone:** no declaration.
- **Imported by:** TaskQueueLock :375.
- **J (low–med):** it does the same job as the formula language's fragments.
- **Verdict:** drop with the block library.

### Model/Order

**MixedFixpoint** (202 lines)
- **Shows (F):** `mixedFix` :38, `fits_mixedFix_of` :188. Self-described as "no library imports it".
- **Keeps alive alone:** `gfp_fold`, `gfp_unfold_1`; probably BIFix `lfp_mono` and `gfp_mono` (the names are ambiguous with their `Lattice` versions).
- **Verdict:** DROP, LEGACY. Its purpose is covered by `Regimes/Monotone`.

### Model/Tokens

**NoUniversalTable** (98 lines)
- **Shows (F):** `exists_not_entry` :94.
- **Cited:** README only.
- **Verdict:** USEFUL, PERIPHERAL. Add a namespace.

### Model/Contracts (3,435 lines)

Facts that apply to the whole directory:
- `two-foundations.md:525, 560` lists it as a library.
- `anchored_iff_knownAt` (`Antitone.lean:280`) bridges it to knowledge at a cut.
- `Combined/Descent` has no users.

Per file:
- **RelationalTests** (910 lines; namespace `Lattice`):
  - Keeps alive alone: `IsClosureOperator.lfp_eq_apply_bot`, `gfp_eq_top`, `set_bot_iff`, `set_iInf_iff`, `set_iSup_iff`, `set_inf_iff`, `set_sup_iff`, `MapsSSupToSInf`, `anchored_self`, `GaloisAnti.eq_left_right_iff`, `le_pgfp_iff`.
  - About a dozen more `Order/Lattice` declarations are used only by these or by Reflection and Descent.
  - Eight lint findings.
  - DROP, LEGACY.
- **PositiveCone** (372 lines): DROP, LEGACY.
- **Continuation** (535 lines):
  - `valid_eq_cwp` :306.
  - `Runs.single` and `Runs.trans` are not verifiable by grep (generic names).
  - PERIPHERAL.
- **Switch/*** (1,618 lines):
  - Keeps alive alone: `Anchored.of_descent`, `gfpPair_preimage`, `Anchored.pair_eq`, `allTests_anti` (all in Instance).
  - Declares in the namespaces `Lattice.CertRegistry` and `Lattice.Shell`; 27 lint findings.
  - DROP, LEGACY.

### PL/Basics

**HeapLangBasic** (210 lines)
- **Shows (F):** the `seq`, `loop`, `countdown` and `par` rules at any PROP.
- **Keeps alive alone:** nothing.
- **Verdict:** USEFUL, PERIPHERAL.

**InvNotCovariant** (285 lines)
- **Shows (F):** `not_invCovariant` :250, `invP_acc_of_restore` :271.
- **Keeps alive alone:** `not_pointsTo_entails`, `not_invP_entails`, `invP_agree_single`.
- **Verdict:** USEFUL, PERIPHERAL.

**Nested** (351 lines)
- **Shows (F):** nested invariants at Nat and at ordinals, a wp inside an invariant, and the predicativity boundary :285–305.
- **Keeps alive alone:** nothing.
- **Verdict:** USEFUL, CURRENT.
- **Trim:** each example is written twice (:79–130, :241–283), about −60 lines; drop the notes :27–54.

**OrdinalHeap** (159 lines)
- **Shows (F):** a body of limit rank ω (:74) and `counterProg_safe` :149.
- **Keeps alive alone:** `HasRank.mono` (med).
- **Verdict:** USEFUL, CURRENT.

### PL/Foundations

- **Callback** (222 lines): `Layout` :59, `Realizes` :110, `exchange_task` :161, `demo_closed` :193. Generic over any PROP. ESSENTIAL.
- **CallbackFlat** (100 lines):
  - `flatHeap` :44, `flat_safety` :62, `realizes` by `rfl` :83, `demo_safe` :92.
  - Keeps alive alone: `Flat.ownB_op`, `ownB_update`, `ownB_valid`, `Flat.fupd_soundness_mask`, and all of `Inv/Flat` as its only importer.
  - ESSENTIAL.
- **CallbackTower** (219 lines):
  - `realizes` :118, `demo_safe` :127, `both_routes` :142, `outer_run` :195.
  - Keeps alive alone: `two_routes`.
  - ESSENTIAL.
- **CallbackDecoder** (89 lines):
  - `same_tasks` :71.
  - Keeps alive alone: `same_on_support`.
  - ESSENTIAL; it could merge into CallbackTower.

### PL/Knowledge

**StoredTask** (501 lines)
- **Shows (F):** `knot_isTask` :332, `main_safe` :404, `mainPar_safe` :491.
- **Overlap:** CallbackTower has the same mechanism.
- **Role:** the setting of the other three files.
- **Verdict:** USEFUL, CURRENT. Drop the notes :89–111.

**KnotFactorial** (551 lines)
- **Shows (F):** `knot_isFact` :298, `main_result` :380, `main_total` :544.
- **Imported by:** Formula/Cells.
- **Verdict:** ESSENTIAL. Drop the notes :89–114.

**StoredTaskTotal** (369 lines)
- **Shows (F):** `mainT_total` :362.
- **Keeps alive alone:** `twp_seq`, `Claims.tknown_fix`; probably `TGlobal.tknown_twp`.
- **Verdict:** USEFUL, PERIPHERAL; a drop candidate.

**TwoLevels** (539 lines)
- **Shows (F):** `isTask_tri_consistent` :186, `isTask2_of_isTask` :258, `main2_safe` :529.
- **Keeps alive alone:** `Claims.known_le_known`, `Rank.lt_succ_succ`, `Lattice.tri_generated_consistent`, and the module `Regimes/Strata`.
- **Cited:** `consistent-knowledge.md:302, 437`.
- **Verdict:** ESSENTIAL. Drop the notes :96–106.

## 2. The specific questions

**(a) Foundations.** See main findings 1 and 2.

**(b) Contracts.** See main finding 4. Dropping it orphans Reflection, Descent, `Combined/Descent`, the Galois and closure part of `Order/Lattice`, and `PL/Contracts/*` (1,559 lines).

**(c) What each Labels/Ghost/Tokens/Order/Basics file is:**
- **Cited limits:** NegativeFixpoint, WorldUpdate.
- **Theory statements:** BaseNames, Ghost/Saved nesting, SavedSelf.
- **Library tests:** Lookup, LabelSum, MeasuredUpdate.
- **Notes:** Calculations, MixedFixpoint.
- **Smoke test:** ProofMode.
- **Usability:** Worlds.
- **Limit motivating a library:** NoUniversalTable.

**(d) Overlap with Cells.** Cells imports Callback and KnotFactorial (`Cells.lean:3–4, 64–65`). The lint pairs are different routes to the same statement, and the review guide (:655–657) and README:379 say they are kept on purpose.

**(e) Possible size reductions:**

| File | Now | Could be |
|---|---|---|
| Ghost/Saved | 475 | about 150 |
| Nested | 351 | about 250 |
| WorldUpdate | 230 | about 140 |
| MeasuredUpdate | 581 | about 480 |
| Four PL/Knowledge files | 1,960 | about −79 lines of notes |

## 3. Cross-cutting

1. **Three one-shot algebras.** Keep `RCell`.
2. **About 220 lines of "What was awkward" notes.**
3. **Four namespace conventions; examples in the theory namespace `Lattice`.** Use one convention.
4. **Cited limits are scattered.** WorldUpdate sits in `Labels/`; the limits belong together.
5. **57 grep-confirmed theory declarations depend on one example in my scope:**
   - RelationalTests 11.
   - Lookup 6 (plus all of `Combined/Block` at module level).
   - BaseNames 5 plus an instance.
   - CallbackFlat 4 (plus all of `Inv/Flat`).
   - MeasuredUpdate 4.
   - Switch 4.
   - MixedFixpoint 2–4.
   - TwoClaims 3, TwoLevels 3, InvNotCovariant 3.
   - StoredTaskTotal 2–3.
   - StoredUpdate 1 plus an instance.
   - CallbackTower, CallbackDecoder, Calculations, Storage, Ghost/Saved and OrdinalHeap 1 each.

   The theory lanes should see this list before anything is dropped.
6. **Lint:** 33 of the 83 findings are in my scope, 27 of them in Contracts.
7. **Citations:** all cited paths resolve. One citation points to the wrong file (NegativeFixpoint's `Iface`).

## 4. Smallest set: 14 files, about 3,350 lines after trims

| Group | Files |
|---|---|
| Limits | NegativeFixpoint, WorldUpdate, TwoClaims |
| Ranks alone | Storage (with SavedSelf merged in), BaseNames, Ghost/Saved nesting (for `not_fits_savedProp`) |
| Knowledge alone | TwoClaims; CallbackFlat with Callback |
| Together, model | StoredUpdate |
| Together, program logic | Callback, CallbackTower (with CallbackDecoder) |
| Claims | StoredTask, KnotFactorial, TwoLevels |

For a reviewer, also keep Worlds (which also exercises `savedProp_agree`), OrdinalHeap, Nested (trimmed) and HeapLangBasic, about 800 more lines.

## 5. Worth keeping beyond the bare theory

1. **Callback `Layout`/`Realizes`: KEEP AS IT IS.** One proof that names no rank, realized on the flat world by `rfl` (:83) and on the tower in 3 lines (:118–122).
2. **Closed adequacy as a short corollary: KEEP.** CallbackFlat `flat_safety` :62 and `demo_safe` :92, CallbackTower :127, OrdinalHeap :149, KnotFactorial :380.
3. **Instance search: KEEP AND TIDY.** Worlds (:35–124) and the `HasRank` examples of Nested (:73, :134, :234, :289). The user writes nested invariants and gets the rank; without it they would state `Fits` by hand.
4. **Rank instances supplied by a user: KEEP ONE OF SEVERAL.** BaseNames `hasRank_tok` :65 and OrdinalHeap :74.
5. **Mutable ghost variable without a later:** `Ghost/Saved` AuthPtr. Keep if wanted.
6. **Duplicate tokens:** NOT WORTH KEEPING; use `RCell`.
7. **HeapLangBasic:** KEEP AS IT IS if the instance should be quick to review.
8. **Nothing in my scope needs to move into the theory.** `flatHeap` (`CallbackFlat.lean:44`) is optional to move (J low).

## 6. Questions for you

These are the seven questions in the summary above.
