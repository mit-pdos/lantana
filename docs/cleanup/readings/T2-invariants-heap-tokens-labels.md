# Findings of lane T2: `Model/Inv`, `Model/InvTower`, `Model/Heap`, `Model/Saved`, `Model/Tokens`, `Model/Scoped`, `Model/Labels`

Paths are relative to `no-step-index/NoStepIndex/` unless they start with `docs/`; numbers after a file are line numbers.

Every verdict carries one of the brief's classes. "CURRENT, tidy" means unused code of a current file with no earlier design behind it. LEGACY is used only where the earlier round, or what replaced it, can be named.

## 0. The usage data misses uses inside `example` blocks (affects every lane)

`usage.tsv` cannot see `example` blocks, because they are anonymous. The package has 198 of them, some inside theory files. In my scope these declarations are reported as used by nothing but are used in `example` blocks:

- `nspace_subset_cut_diff` (InvTower/Invariants:104): Examples/ProgramLogic/Basics/Nested.lean:95.
- `nspace_subset_diff_cut` (InvTower/Invariants:93): Nested:198, 201.
- `nspace_not_subset_cut` (InvTower/Invariants:99): Nested:298, 305.
- `fupd_cut_mono` (InvTower/Cut:58): Nested:338.
- `not_fits_savedProp` (Saved:143): Examples/Model/Ghost/Saved.lean:201, 214.
- `MaskBelow.cut`, `.empty`, `.diff` and `HasRank.fupd` (Cut:191-222), through `inferInstance`: Nested:235, 290, 321-323 and ProgramLogic/Level/Compose.lean:107-111. Outside my scope, `HasRank.pwp_iface` (Level/WeakestPre:279) is in the same position.
- `HasRank.heapInterp` (HeapTower:131): HeapTower:148 and InvFam:298.
- `HasRank.tokFree` (TokensTower:147): TokensTower:154-161 and InvFam:278.
- `invFam_lookup_level` (InvFam:243): its own test at 331.

There is a second blind spot: `rfl` lemmas that `simp` uses leave no trace in the proof term. This concerns the eight private `HCell.op_*` equations in HeapCam:99-131.

So before anything is dropped, someone should search the `example` blocks or build without it. Confidence in each row above is high; I read every one.

Corrected counts:
- **Model/Inv:** 40 unused, and none of them is used in an `example`.
- **Model/Heap:** the data says 22. One of them (`HasRank.heapInterp`) is used in an `example`, 2 are splitters Lean generates, and 8 are the `rfl` equations above.

## 1. Verdicts

| Class | Files | Lines |
|---|---|---|
| CURRENT | 17 (2 KEEP, 15 KEEP AND TRIM) | 4,294 |
| CURRENT BUT PERIPHERAL | 8: Tokens ×4 (1,007), Scoped ×1 (178), Labels ×3 (395) | 1,580 |
| LEGACY | no whole file; parts only | about 170 |

- **CURRENT, KEEP:** Inv/Registry (89), InvTower/WorldOrder (97), Saved/Saved (230, ★). Saved needs nothing dropped, so it counts as KEEP. I count 2 KEEP and 15 TRIM by putting InvTower/WorldOrder with the TRIM files, since one lemma could move.
- **CURRENT, KEEP AND TRIM:** Inv/NSet, WSat, FUpd, Invariants, Plain (rename it), Cell, WorldOrder, Flat (deduplicate); InvTower/Registry, Cut, Invariants (★); Heap/Heap, HeapCam, HeapTower.
- **CURRENT BUT PERIPHERAL (the owner decides):** Tokens/*, Scoped/Instance, Labels/*.
- **LEGACY parts:**
  - The join of worlds, Inv/WorldOrder:98-157 (about 60 lines).
  - The "allocate open" chain (about 110 lines): `ownI_alloc_open` (WSat:188), `inv_alloc_open` (Inv/Invariants:119), `invP_alloc_open` (InvTower/Invariants:168), `invU_alloc_open` (:280).

Removable without the owner: about 75 unused declarations, about 450 lines. That is roughly 230 in Inv, 30 in InvTower and 110 in Heap, plus about 200 more in Labels and Tokens if they are kept. On top of that, about 120 lines from deduplicating Flat against the tower registry, and the 170 LEGACY lines.

## 2. The four questions

**(a) Theory or library beside it?**

- **Saved/Saved.lean: CURRENT, part of the theory.**
  - The frame marks it ★ (docs/two-foundations.md:542), and §2 cites `savedProp_agree` at :118.
  - No theory module imports it. Its users are examples, two of them ★: Foundations/Storage and CallbackTower. The others are Ghost/Saved, SavedSelf, Worlds, Labels/LabelSum, Tokens/ClosuresSpec and SavedFn.
  - It came from the ghost-state round (e8bfc526) and replaced `Model/Labels/Saved.lean`.
  - It alone keeps `Model/Ghost/Named` imported.
  - Keep. Confidence high.
- **Inv/Flat.lean: CURRENT.**
  - The frame cites it in §3 (docs/two-foundations.md:217-219, `CallbackFlat.demo_safe`). §6 (:532-534) says the abstract registry "has two models, the tower and the flat world".
  - Its only user is CallbackFlat, which is ★. No kept-theory module needs it.
  - Dropping it would lose the evidence that knowledge needs no rank and make §6 false.
  - Keep, but deduplicate it (§4.2). Confidence high.
- **Tokens/ (1,007 lines): PERIPHERAL.**
  - The frame lists it as derived (:561) and as "separate libraries, for instances that are created while it runs" (:594-596). It dates from the first prototype (a41ea27a).
  - Nothing in the kernel needs it. Its theory users are HeapLang/TokensAdequacy (through TokensTower) and ProgramLogic/Tokens/Table (through InvFam). Its examples are Static/*, Tokens/* and Model/Tokens/NoUniversalTable.
  - `RegCam` is also needed outside tokens: `Library/TaskQueueCode.lean:107` builds `QBase := HeapCam … × RegCam Val`, and `Knowledge/StoredUpdate.lean:129` uses `RCell`. `Modules/Mailbox.lean:3` imports RegCam but uses nothing from it, a leftover import.
  - Dropping it means dropping TokensAdequacy, Tokens/Table and those examples, and moving `RegCam`/`RCell` (or changing `QBase`).
  - Judgment: keep it, trimmed. It answers the obvious objection that what is known is fixed before the program runs. Confidence medium.
- **Scoped/Instance.lean: PERIPHERAL.**
  - It does the same job as tokens through monotone predicates. It dates from the first prototype (f27bbfba).
  - The stack is Scoped/Instance → ProgramLogic/Scoped/Instance (249) → HeapLang/Scoped (28), about 455 lines, serving one example (LockScoped). 9 of its declarations are unused.
  - Judgment: drop it and keep tokens. Confidence medium.
- **Labels/ (395) with Combined/Block.lean (243): PERIPHERAL, not LEGACY.**
  - The frame lists it as derived (:558). Its only theory user is Combined/Block, and only examples import that: Lookup, LabelSum, Compose.
  - It is not a layer for declaring ghost state; that is done by `GF`, `GhostIn` and `InvIn`, and saved propositions left labels in the ghost-state round. It declares the names of invariants of several libraries at one decoder.
  - The à-la-carte part (Signature, the sums in OpenBlock) overlaps the newer `FragmentIn`/`AlgebraIn` of the formula language (Formula.lean:147, 241).
  - The block part is not superseded: it gives exact solutions `blockLfp`/`blockGfp`, which the formula language does not.
  - The owner decides. Confidence medium.

**(b) Inv/ against InvTower/.**
- The split is the abstract registry against its tower model. Each tower rule is a one-line instance of the abstract one: `inv_alloc` → `invP_alloc` (160) and `invU_alloc` (273); `inv_alloc_dep` → `invU_alloc_dep`; `inv_acc` → `invP_acc` (178) and `invU_acc` (288); `inv_alloc_open` → `invP_alloc_open` and `invU_alloc_open`. The `_open` forms are LEGACY (§3, Inv/Invariants).
- The names make the relation clear enough. Flat, the second model, sits in the abstract directory; `Model/InvFlat/` would mirror `InvTower/` (the owner's choice).
- Both `WorldOrder.lean` files hold what their names say: Inv's is `SubWorld`, InvTower's is the worlds at cuts. `union_cut_nspace_subset_cut` (InvTower/WorldOrder:38) could move next to `nspace_subset_cut`.
- **Plain.lean is misnamed.** It holds pure facts under updates and the model half of adequacy (`fupd_soundness_of_holds`, 102), and "Plain" suggests Iris's unrelated `Plain`. Suggested: `Soundness.lean` or `PureUpdate.lean`.
- **Wrong citation:** InvTower/Cut:6-7 says `cut` is in Model/Tower/IProp.lean; it is defined at InvTower/Registry:102.

**(c) The minimum of Heap/.**
- HeapLang needs:
  - from Heap.lean: `Heap`, `set`, `set_self`, `HeapG`, `pointsTo`, `pointsTo_lookup`;
  - from HeapCam: `auth` and `auth_valid`;
  - from HeapTower: `HeapIn` (`refl`/`left`), `instHeapG`, `fits_heapInterp`, which in turn need the `frag`/`fragFrac`/`frags` algebra and the update lemmas of HeapCam.
- The formula examples add `fits_pointsTo`, `HasRank.pointsTo`, `HeapG.pointsTo_ne` and `exists_heap_init_one`. The last needs `heapInit`, `heapInit_valid`, `ownBase_heapInit`, `ownBaseIn_heapInit` and `ownBaseIn_frags`.
- So all three files stay, minus their unused declarations. The split (algebra, interface, model) is sound. Confidence high.

**(d) The 40 and 22 unused declarations: interface or leftovers?**
- **Inv, interface to keep:** the proof-mode instances `addModal_fupd`, `fromOr_fupd` and `fromExists_fupd` (FUpd:283, 303, 308). They complete the set.
- **Inv, LEGACY:** `SubWorld.exists_join` and the helpers only it uses.
- **Inv, the other 37 are leftovers (CURRENT, tidy):**
  - NSet: `union_assoc` 24, `union_diff_cancel_right` 40, `Disjoint.union_right` 56, `mono_left` 60, `mono_right` 64, `diff_diff` 95, `empty_union` 106, `disjoint_empty_left` 118, `Infinite.union_left`/`right` ~131/135. Dropping these leaves `Disjoint.union_left` and `Infinite.mono` unused too.
  - Cell: `not_tag_inc_unit` 81, `not_valid_fresh_op_dis` 95, `fresh_valid` 105, `dis_valid` 109, `tag_op_dis_valid` 113, `not_en_ord_unit` 117.
  - FUpd: `fupd_wand_left` 105, `fupd_idem` 113, `fupd_mask_frame_right` 158 (its proof copies `fupd_lift`), `fupd_lift_eq` 226, `fupd_mask_intro` 324.
  - WSat: `pend_tag_keep` 71, `ownI_alloc` 176, `DecAgree.refl`/`trans`/`mono` 240/248/252, `wsat_mono` 277, `wsat_congr` 281, `bigSepL_or_intro_right` 300.
  - Single ones: `inv_mono` (Inv/Invariants:80), `fupd_pure_forall_keep` (Plain:88), `SubWorld.union_left`/`right` (WorldOrder:76, 80), `Flat.ownB_unit` 80, `ownB_persistent` 83, `initW_holds_wsat` 320.
- **Heap, interface to keep:** `HeapIn.right` (HeapTower:57) and `HasRank.heapInterp`.
- **Heap, uncertain:** the 8 `rfl` equations; try removing them under a build. Confidence low.
- **Heap, leftovers:** `heapInterp_eq`, `pointsToFrac_eq`, `pointsTo_eq` (HeapTower:95-103); HeapCam `unit_eq` 200, `unit_apply` 282, `valid_iff` ~285, `validN_iff` ~288, `frag_valid` 320, `not_valid_frag_op_frag` 355; `asFractional_pointsToFrac` (Heap:150) together with `fractional_pointsToFrac`.

## 3. Per file: what else to change

- **Inv/Registry:** all declarations are used. The `NSet` operations are defined here (26-45) while their lemmas are in NSet.lean; both could live in one file.
- **Inv/WSat:**
  - LEGACY: `ownI_alloc_open` (188), whose proof copies `ownI_alloc_dep` (151-170).
  - `wsat` (35) restates its entry instead of using `wsatEntry` (30), and `wsat_eq` (41) is the `rfl` for that.
  - Generic lemmas of the logic belong in Model/Logic/: `bigSepL_filter_split` 288, `bigSepL_and_elim_right` 304, `sep_bigSepL_of_persistent` 316 (moved here on purpose in 02bff931), and `bigSepL_mem_acc₂` 398 (used only by the Kernel/Store example).
  - "note 1" (14, 324) is a shorthand defined only in no-step-index/README.md:5; cite the document by path.
- **Inv/FUpd:** "note 1, §4" at 14 and 188.
- **Inv/Invariants:**
  - LEGACY: `inv_alloc_open` (119-166), with the rest of its chain. It was added in dbdd778c (2026-12-11) for KnotFactorial, which now uses `invU_alloc_self` (InvTower/Invariants:352), and so does the formula language. Superseded. Confidence medium; the owner may keep the abstract rule because Iris has it.
  - Keep the two proof-mode demonstrations at 185-222.
- **Inv/Cell:** it should receive `private Cell.fresh_op_en_valid` (InvTower/Registry:417), which Flat:307 also proves inline. The `example`s at 43-44 can go.
- **Inv/WorldOrder:** LEGACY join section 98-157 (`DecCompat`, `decJoin`, `join_left`/`right`, `exists_join`) and its docstring at 21-24. It came with the first prototype's composition layer (3bdde18a, README 27b9b689: "compatible worlds have a join"). Composition is now done at one world, through `subWorld_cut` and `pwp_link`. Confidence medium-high.
- **Inv/Flat:** duplicates the slot algebra of InvTower/Registry:
  - `Slots` = `RegF`, and `single…single_coreId` appear twice (113-160 against 45-93);
  - the `enF`/`pendF` families and their lemmas (167-250 against 111-214);
  - `initW`, `initW_valid`, `initW_holds`, `fupd_soundness_mask`.
  - A generic `Model/Inv/Slots.lean` would save about 120 lines.
- **InvTower/Registry:** the lint's finding on `Name` (35) is a false positive, since it is a type.
- **InvTower/Cut:** drop `fupd_cut_univ` (62); its docstring is at 26. `MaskBelow.union` has no use found even in examples; keep it to complete the set. Fix the citation at 6-7.
- **InvTower/Invariants:** the kernel needs only `invU*`, `nspace`, `nspace_union` and `nspace_subset_cut`. `invP*` are used in the theory only by InvFam, but they are the ★ statements of §2, so keep them. The docstring at 13 and 28 mentions the LEGACY `_open` forms.
- **Heap:** keep `pointsTo_split`/`combine`/`exclusive`/`ne` (only examples use them; they are the user's rules).
- **HeapCam:** the docstring at 33 cites `not_valid_frag_op_frag`.
- **Tokens, if kept:**
  - Tokens: drop `tokAuth_tok_false` (76; docstring at 24).
  - RegCam: drop `instDiscreteRCell` 62, `valid_op_of_valid_pending_op` 105, `unit_apply` 151, `valid_iff` 154, `validN_iff` ~157, `auth_valid` 167, `tok_valid` 171, `tkt_valid` 175, `tok_op_tok` 188 (docstring at 38).
  - TokensTower: drop `tokAuth_eq`/`tok_eq`/`tkt_eq`/`tokFree_eq` (94-103) and `exists_heap_init_tokFree` (190).
  - InvFam: move the `InvFamTest` section (250-339) to an example. It is the only reason InvFam imports TokensTower, and that import causes the `TokenG.tokAuth` name-clash comment at 60-62. Drop the unused level forms at 222, 227 and 236.
- **Scoped, if kept:** drop `*_monPred` (57-112) and `wsat_liftDec`/`inv_liftDec` (145, 151; docstring at 20-21).
- **Labels, if kept:**
  - Block: drop `IsFixedPoint.dec_unfold` (86; docstring at 31). Its docstring at 5-19 leans on "note 2, §3, item 1 / item 2 / last paragraph"; state the conditions and cite the document once. (`Mono` at 70 does exist, Order/BIFix:26.)
  - OpenBlock: drop 10 unused declarations (71, 76, 116, 137, 142, 147, 165, 171, 178, 185). The `example` at 188 is a test.

## 4. Cross-cutting

1. The usage data's blind spots (§0).
2. Flat and the tower registry duplicate about 120 lines (§3, Inv/Flat).
3. Unused unfolding lemmas `x_eq`: in HeapTower (3), TokensTower (4) and the 7 `*_monPred` atoms in Scoped. They should go.
4. Module docstrings list declarations that are to be dropped, so each drop needs a wording fix:
   - in Inv/InvTower/Heap: WSat:12, 15; FUpd:12; Plain:10; Cell:23-25; Cut:26; InvTower/Invariants:13, 28; HeapCam:33;
   - in the peripheral libraries: Tokens:24; RegCam:38; Scoped:20-21; Block:31;
   - Combined/Block:199 cites `wsat_mono`.
5. The shorthands "note 1" and "note 2" are defined only in README.md:5 and :8.
6. Tests inside theory files: InvFam:250-339 (move it), OpenBlock:188, Cell:43-44. Demonstrations worth keeping in place: Inv/Invariants:185-222, HeapTower:148, TokensTower:154-161.

## 5. Worth keeping beyond the bare theory

1. **The invariant rules as a user applies them: KEEP AND TIDY.**
   - What: `inv`, `inv_alloc`, `inv_alloc_dep` and `inv_acc` (Inv/Invariants:71-183); `invP_alloc`/`invP_acc` (160/178), `invU_alloc`/`invU_acc`/`invU_alloc_self` (273/288/352), the `_level` forms (412/419), and the mask lemmas `nspace_*`.
   - Gain: you write `imod invP_acc (nspace_subset_cut (by decide)) … $$ Hinv with ⟨HP, Hclose⟩` (Nested:330) instead of unfolding `wsat`/`ownI`. The `_level` forms reduce the side conditions to `r < b`.
   - Uses: the formula language, InvFam, and 16 or more examples. About 650 lines.
   - State: clean apart from the LEGACY `_open` variants and `inv_mono`.
2. **Proof-mode instances for `fupd` (FUpd:266-312, about 50 lines): KEEP AS IT IS, all nine.** `imod`, `isplit`, `iexists` and `ileft` work on update goals as they do in Iris.
3. **Rank side conditions found by instance search: KEEP AS IT IS.**
   - What: `HasRank.invP`/`invU`/`savedProp`/`savedPred`/`pointsTo`/`heapInterp`/`tokAuth`/`tok`/`tokFree`/`invFam`, and `MaskBelow` with `HasRank.fupd` (Cut:184-222), which feeds `HasRank.pwp_iface`.
   - Gain: `HasRank (fupd (cut 3) … (NSet.diff (cut 3) (nspace 1 N)) R) 3 := inferInstance` (Nested:321-323).
   - The `MaskBelow` layer only looks unused because its uses are in `example` blocks.
4. **Component classes `InvIn`/`HeapIn`/`TokenIn` (refl/left/right): KEEP AS IT IS.** A library is stated once for any world that contains its component.
5. **Adequacy closed at an instance: KEEP AND TIDY (deduplicate Flat).** `fupd_soundness_of_holds`, `fupd_soundness[_mask]`, `Flat.fupd_soundness_mask`, `initW*` and `exists_heap_init[_one]` let a closed example end in a plain `Prop`.
6. **Saved propositions: KEEP AS IT IS** (★; exact agreement with no later).
7. **The flat world: KEEP AND TIDY** (★ CallbackFlat; the second model of the registry).
8. **Tokens and `invFam` for run-time instances: KEEP ONE OF SEVERAL, keep tokens.** It has about 15 examples and links to the licences of knowledge (`CallSpec.Implements.invFam`).
9. **Scoped names: NOT WORTH KEEPING.** Tokens do the same job, and Scoped serves one example.
10. **Label signatures and blocks: KEEP ONE OF SEVERAL.** For composing libraries à la carte, show the formula language's `FragmentIn`/`AlgebraIn`. Keep Labels only if the owner wants the exact block solutions in the review.
11. **Freshness facts `NSet.Infinite` with `infinite_univ`/`even`/`odd` and `nspace_fresh`: KEEP AS IT IS.** `infinite_univ` alone is used by 58 examples.

## 6. Questions for the owner

1. Keep Tokens (with Table and TokensAdequacy)? If not, where should `RegCam`/`RCell` go, given that TaskQueueCode's `QBase` and StoredUpdate use it?
2. Drop Scoped (3 files, about 455 lines, one example)?
3. Keep Labels with Combined/Block?
4. Drop the "allocate open" chain, or keep the abstract `inv_alloc_open` because Iris has it?
5. Drop the join of worlds (Inv/WorldOrder:98-157)?
6. Keep the unused instances that complete a set (`addModal`/`fromOr`/`fromExists_fupd`, the `.right` instances, `MaskBelow.union`)? I propose yes, except the fractional pair.
7. Rename `Plain.lean`, move Flat to `Model/InvFlat/`, and share one slot algebra between Flat and the tower?
