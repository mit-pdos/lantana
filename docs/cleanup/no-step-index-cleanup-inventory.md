# Cleaning the prototype for review: the inventory

This is the reference for [`no-step-index-cleanup-plan.md`](no-step-index-cleanup-plan.md): every
file with its verdict, and the declarations to drop or to move. It follows the plan's
recommendations; where a decision of the plan's §9 changes an entry, the entry names the decision.

Paths are relative to `no-step-index/NoStepIndex/` unless they start with `docs/`, `scripts/` or
`no-step-index/`. A number after a name is its line at `8a4f3bca`. "Unused" means: no other
declaration uses it, and its name occurs nowhere else in the sources. Every removal is confirmed
by the build (the plan's §10).

Classes: **C** current, **L** legacy (with its round), **P** current but peripheral.

## 1. Theory files that go

| File | Lines | Class | Before it can go |
|---|---|---|---|
| `ProgramLogic/Judgment/Link.lean` | 453 | L (R0) | `Knowledge/Claims.lean` uses `linked`, `wpPre_linked` in `Consistent.impl` only; `Level/Level.lean` and the legacy examples go first |
| `ProgramLogic/Judgment/Implements.lean` | 411 | L (R0) | `Knowledge/Claims.lean` imports it for `CallSpec.Impl` in `Consistent.impl` |
| `ProgramLogic/Judgment/Licence.lean` | 469 | L (R0), except 152-173 | `CallSpec.family`, `family_spec`, `family_intro` move to `CallSpec.lean` |
| `ProgramLogic/Judgment/Compose.lean` | 150 | L (R0) | declares nothing; only `Level/Compose.lean` imports it |
| `ProgramLogic/Judgment/WeakestPre.lean` | 170 | hub | declares nothing and imports nine files. Its importers (`Judgment/Adequacy`, `Level/WeakestPre`, `HeapLang/HeapLang`, `Scoped/Instance`) import `Judgment.lean`, `World.lean` and `CallSpec.lean`. Its overview (sections at 25, 46, 67, 83, 144) moves into the module docstring of `Judgment.lean`; its section on linking (107-143) goes |
| `ProgramLogic/Level/Level.lean` | 245 | L (R0) | `Combined/Stored.lean` (dropped) and `HeapLang/Adequacy.lean` (two wrappers) use `pwpAt` |
| `ProgramLogic/Level/Compose.lean` | 146 | L (R0), except 127-131 | `pwp_weaken_cut` moves to `Ranks/WeakestPre.lean`; `Library/Lock.lean` imports it |
| `ProgramLogic/Level/Licence.lean` | 62 | L (R0) | — |
| `ProgramLogic/Tokens/Table.lean` | 63 | L (R0) | — |
| `ProgramLogic/Scoped/Instance.lean` | 249 | L (R0) | — |
| `ProgramLogic/Stored/Judgment.lean` | 108 | L (R0/R1) | — |
| `ProgramLogic/Combined/Stored.lean` | 99 | L (R0/R1) | only the root file imports it |
| `HeapLang/TokensAdequacy.lean` | 105 | L (R0) | — |
| `HeapLang/Scoped.lean` | 28 | L (R0) | — |
| `Model/Scoped/Instance.lean` | 178 | L (R0) | — |
| `Model/Tokens/Tokens.lean`, `TokensTower.lean`, `InvFam.lean` | 685 | L (R0) | — |
| `Model/Tokens/RegCam.lean` | 322 | L (R0), except `RCell` | `RCell` (the one-shot cell) moves to `Examples/Model/Ghost/OneShot.lean` for `StoredUpdate` and `WorldUpdate`; `Library/TaskQueueCode.lean:107` (`QBase`) drops its registry component; `Modules/Mailbox.lean:3` imports it for nothing |
| `Model/Labels/Signature.lean`, `Block.lean`, `OpenBlock.lean` | 395 | P | decision 4 |
| `Model/Contracts/Antitone.lean`, `Descent.lean`, `Reflection.lean` | 995 | L (R0) | decision 4 |
| `Model/Combined/Block.lean` | 243 | P | decision 4; only `Examples/Model/Labels/Lookup.lean` imports it |
| `Model/Combined/Descent.lean` | 257 | L (R0) | no importer but the root file |
| `Model/Regimes/Strata.lean` | 229 | L (R1) | only `Knowledge/TwoLevels.lean` uses it; `Combined/Claims.lean:16-18` cites it |
| `Model/Regimes/Antitone.lean` | 77 | L (R1) | only the bridge in `Contracts/Antitone.lean` uses it |
| `Model/Regimes/BIMonotone.lean` | 51 | P | only `Combined/Block.lean` and `Stored/Judgment.lean` use it |
| `Model/Regimes/BIMeasure.lean` | 45 | P | only `Examples/Model/Knowledge/MeasuredUpdate.lean` uses it |

Total: 31 files, 6,235 lines. `Model/Regimes/Monotone.lean` (146) and `Measure.lean` (56) move to
`Model/Knowledge/` (§2.6).

## 2. Theory files that stay

### 2.1 `Model/Order`, `Model/Logic`

**`Order/Lattice.lean`** (774; C; trim to about 400).
- Drop, unused: `sup_le_iff` 123, `sup_comm` 141, `prop_le_iff` 184, `prop_sSup_iff` 188,
  `pi_le_iff` 204, `lfp_const` 315, `GaloisAnti.isClosureOperator_right` 485, `pi_bot_apply` 744.
- Drop, legacy (note 2): `Monotone.iInf_eq_apply_bot` 530, `Monotone.iSup_eq_apply_top` 534,
  `forall_bientails_apply_false` 544, `exists_bientails_apply_true` 550, `gfp_env_eq` 595,
  `gfp_env_le` 599, `le_env_iff` 604; `IsInteriorOperator` 439.
- Drop with the libraries and examples that are their only users (decision 4): `iInf`, `iSup` and
  four lemmas (151-165); `GaloisAnti` with nine lemmas, `IsClosureOperator` with two lemmas,
  `MapsSSupToSInf` (427-519); the `set_*` lemmas at 671-708; `env_prop_iff` 574; `Runs` (710-733);
  the products (224-252) with `instLEProd` and `instIsPartialOrderProd`; `lfp_le_of_eq` 285,
  `le_gfp_of_eq` 288; the map form of Knaster–Tarski.
- Keep, though only an example or a document uses them: `prop_sInf_iff` 186, `set_le_iff` 207
  (`TwoClaims`), `le_pgfp_iff` 659, `env_not`, `gfp_env_not`, `exists_gfp_env_ne` (608-621).
- Receives `inf_eq_left'`, `inf_eq_right'` from `Knowledge/Cut.lean`.
- Text: the module docstring and the headings at 254, 521, 558, 625 cite note 2; 561.

**`Order/BIFix.lean`** (130; C). Drop `lfp_unfold_1` 78, `lfp_le_gfp` 124, `gfp_unfold_1` 106.
Text: note 2 at 9. Optional: define `Mono`, `lfp`, `gfp` (26-34) as the `Lattice` ones.

**`Logic/Pred.lean`** (252; C). Keep.

**`Logic/Instance.lean`** (164; C; becomes `BI.lean`). Drop `instBILoeb` 136 (legacy: there is no
later). Docstring line 7.

**`Logic/Own.lean`** (123; C). Drop `ownM_mono` 47, `ownM_unit` 54,
`intuitionistically_ownM_core` 63, `bupd_ownM_updateP` 86 (the discrete route). Receives `UpdV`
and `UpdV.of_update`; `bupd_ownM_updateP_of_valid` 76 is stated with `UpdV` as `bupd_ownM_updV`.
Receives three `bigSepL` lemmas from `Inv/WSat.lean`. Docstring 10-15.

### 2.2 `Model/Tower`

**`Rank.lean`** (204; C). Drop, unused: `lt_asymm` 45, `le_antisymm` 66, `le_total` 79,
`not_le` 83, `max_lt_iff` 135, `max_le_iff` 139, `lt_max_iff` 143, `max_succ_succ` 162.

**`World.lean`** (571; C; about 140 lines go).
- Drop, legacy (indexed variants): `World.validN_iff` 216, `Hlt.validN_iff` 255, `proj_validN` 293,
  `proj_mono_ordN` 305, `glue_validN_iff` 344, `glue_validN` 357, `validN_of_glue_validN` 363,
  `glue_mono_ordN` 378, `sect_validN_iff` 415, `sect_validN` 420, `sect_mono_ordN` 429,
  `point_validN_iff` 493, `base_validN_iff` 538.
- Drop, legacy (discreteness): `instOFEDiscreteFun` 45, `instORADiscreteFun` 50, the examples at
  187-190, the sentence at 21.
- Drop, unused: the `Hlt` lemmas at 235-262 except `Hlt.core_eq` 244; `toPred_injective` 97,
  `ofPred_injective` 100, `glue_glue` 169, `World.op_fst` 196, `World.unit_fst` 200,
  `World.valid_iff` 214, `proj_pcore` 290, `proj_mono` 299, `sect_op` 401, `sect_mono` 423,
  `point_fst` 452, `point_mono` 500, `point_inc_iff` 506, `base_mono` 541, `base_inc_iff` 546,
  `proj_base` 552, `sect_base` 554, `base_op_ghost` 562.
- Receives `sect_proj_ord`, `ord_sect_proj_of_ord_sect` from `Floor.lean` (80, 86).
- `proj_fst` 127 and `glue_fst` 132 are `simp` lemmas by `rfl`: the build decides.

**`IProp.lean`** (34; C). Keep.

**`Fits.lean`** (410; C). Drop `not_fits_emp_wand_ownM_point` 396 (legacy, note 2),
`exists_lift_eq_lift` 115 with `lift_repr_lift` 110, `livesBelow_unit` 343, `livesBelow_op` 347,
`LivesBelow.mono` 353, `fits_pure_imp` 319. Receives `Fits.intuitionisticallyIf` from
`Floor.lean:281`. Text: note 1 at 7, 14, 67.

**`HasRank.lean`** (415; C). The tests (207-411) move to
`Examples/Model/Ranks/RankInference.lean`. Drop `ownM_of_livesBelow` 202. Every instance stays.
Receives the class `RankLe` and its instances from `RankLe.lean`. Docstring 26-40.

**`RankLe.lean`** (170; C; merged away). The class and the generic instances (36-67) and the
`Nat` instances (71-83) go to `HasRank.lean`; `FitsBelow` 93 and `FitsBelow.of_hasRank` 98 to
`Floor.lean`; the tests (104-166) to the example. Drop `of_lt` 65.

**`Floor.lean`** (491; C; decision 8).
- Keep 57-120 (the floor and its rules), the proof mode (278-374) and the laws it uses.
- Drop: `isInteriorOperator_floor` 139 (and the import of `Lattice`); unused laws `floor_emp` 144,
  `floor_pure` 147, `floor_true` 151, `floor_forall`, `floor_affinely`,
  `floor_intuitionistically`, `floor_wand`, `floor_imp`.
- `floor_iff_exists` 237 and `floor_wand_converse_fails` 254 stay if `docs/two-foundations.md`
  §2 states them.
- The tests (376-487) move to `Examples/Model/Ranks/FloorProofMode.lean`, which also receives a
  short test of `floor_invP` and `not_fits_invP`.
- `set_option synthInstance.checkSynthOrder false in` at 307 stays, with a comment. Docstring 5-44.

**`FitsFix.lean`** (108; C). Keep `fits_sInf_apply` 48, `fits_gfp_of` 78, `fits_lfp_of` 87,
`fits_gfp` 95, `fits_lfp` 100. Drop the lattice forms `fits_sInf` 37, `fits_sSup` 42,
`fits_lattice_gfp` 62, `fits_lattice_lfp` 68 with the descent library (decision 4).

### 2.3 `Model/Ghost`, `Model/Saved`

**`Own.lean`** (228; C). Drop `ownGhost` 141 and `fits_ownGhost` 215 (and the mention at
`In.lean:13`), `UpdV.weaken` 44, `UpdV.of_updateP` 41, `World.base_updateP` 114,
`World.base_ord_mono` 118, `World.point_update` 94, `ownAt_update` 186. `UpdV` 34 moves to
`Logic/Own.lean`. The same four-line proof is at `ownBase_updV` 154, `ownAt_updV` 179,
`In.ownIn_updV` 160, `Base.ownBaseIn_updV` 107. `open ORA (core pcore unit)` is redundant here
(23-24) and in four more files.

**`In.lean`** (241; C). Keep. Its instances (51-83) copy `Base.lean:52-84`; share them.

**`Base.lean`** (225; C). Drop `ownBaseIn_updateP` 124. The `BNamed` section (169-221) moves to
`Named.lean`.

**`Names.lean`** (101), **`Named.lean`** (75) (C). Merge into `Named.lean`.

**`Labels.lean`** (187; C). `decAt` and its lemmas (110-144) go with
`Examples/Model/Labels/Lookup.lean`. `Storable.fits` 106 is unused. `NoLabels` 156 and
`noLabelDec` 160 become `NoNames` and `noNamesDec`. `LabelGS` 175 goes (decision 2).

**`Saved/Saved.lean`** (230; C). Keep; becomes `Ghost/Saved.lean`.

### 2.4 `Model/Inv`, `Model/InvTower`

**`Inv/Registry.lean`** (89; C). Keep.

**`Inv/NSet.lean`** (C). Drop, unused: `union_assoc` 24, `union_diff_cancel_right` 40,
`Disjoint.union_right` 56, `mono_left` 60, `mono_right` 64, `diff_diff` 95, `empty_union` 106,
`disjoint_empty_left` 118, `Infinite.union_left`, `Infinite.union_right` (about 131, 135); then
`Disjoint.union_left` and `Infinite.mono` have no user.

**`Inv/Cell.lean`** (C). Drop `not_tag_inc_unit` 81, `not_valid_fresh_op_dis` 95,
`fresh_valid` 105, `dis_valid` 109, `tag_op_dis_valid` 113, `not_en_ord_unit` 117; the
`example`s at 43-44. Receives `Cell.fresh_op_en_valid` (private at `InvTower/Registry.lean:417`,
proved again inline at `Flat.lean:307`).

**`Inv/WSat.lean`** (C). Drop `pend_tag_keep` 71, `ownI_alloc` 176, `ownI_alloc_open` 188
(legacy), `DecAgree.refl` 240, `trans` 248, `mono` 252, `wsat_mono` 277, `wsat_congr` 281,
`bigSepL_or_intro_right` 300, `bigSepL_mem_acc₂` 398. Move `bigSepL_filter_split` 288,
`bigSepL_and_elim_right` 304, `sep_bigSepL_of_persistent` 316 to `Model/Logic/`. `wsat` 35
restates `wsatEntry` 30. Text: "note 1" at 14, 324.

**`Inv/FUpd.lean`** (C). Drop `fupd_wand_left` 105, `fupd_idem` 113, `fupd_mask_frame_right` 158,
`fupd_lift_eq` 226, `fupd_mask_intro` 324. The nine proof-mode instances (266-312) stay.
Text: "note 1, §4" at 14, 188.

**`Inv/Invariants.lean`** (C). Drop `inv_alloc_open` (119-166; legacy), `inv_mono` 80. The two
demonstrations at 185-222 stay.

**`Inv/Plain.lean`** (C; becomes `Soundness.lean`). Drop `fupd_pure_forall_keep` 88.

**`Inv/WorldOrder.lean`** (C). Drop the join of worlds (98-157: `DecCompat`, `decJoin`,
`join_left`, `join_right`, `exists_join`; docstring 21-24; legacy) and `SubWorld.union_left` 76,
`union_right` 80.

**`Inv/Flat.lean`** (336; C). Drop `ownB_unit` 80, `ownB_persistent` 83, `initW_holds_wsat` 320.
Its slot algebra (113-160, 167-250) and `InvTower/Registry.lean:45-93, 111-214` become one
`Inv/Slots.lean`.

**`InvTower/Registry.lean`** (C). Keep.

**`InvTower/Cut.lean`** (C; becomes `Below.lean`). Drop `fupd_cut_univ` 62. The citation at 6-7
is wrong (`cut` is defined at `Registry.lean:102`). `MaskBelow` and `HasRank.fupd` (184-222) stay.

**`InvTower/WorldOrder.lean`** (97; C). Keep.

**`InvTower/Invariants.lean`** (C). Drop `invP_alloc_open` 168, `invU_alloc_open` 280 (legacy).
`invP_alloc_level` 412 and `invP_acc_level` 419 take a stratified decoder in place of
`LabelGS.interp`. `floor_invP` 386 and `not_fits_invP` 391 stay (a stated limit). Docstring 13,
28, 40-45.

### 2.5 `Model/Heap`

**`Heap.lean`** (C). Drop `asFractional_pointsToFrac` 150 with `fractional_pointsToFrac`. The
rules `pointsTo_split`, `combine`, `exclusive`, `ne` stay as the user's rules.

**`HeapCam.lean`** (C). Drop `unit_eq` 200, `unit_apply` 282, `valid_iff` (about 285),
`validN_iff` (about 288), `frag_valid` 320, `not_valid_frag_op_frag` 355 (docstring 33). The eight
private `HCell.op_*` equations (99-131) are tried under a build.

**`HeapTower.lean`** (C). Drop `heapInterp_eq`, `pointsToFrac_eq`, `pointsTo_eq` (95-103).

### 2.6 `Model/Knowledge`, `Model/Regimes`, `Model/Combined`

**`Knowledge/Knowledge.lean`** (178; C). Drop `known_eq_apply` 118 unless the note keeps its
Proposition 5(1). `guard`, `guard_le`, `le_guard` (168-172) move to `Measure.lean`. Keep
`exists_consistent_no_upper_bound` 153 (the limit of §3) and `known_mem` 112 (`TwoClaims`).

**`Knowledge/Cut.lean`** (83; C). Keep. `inf_eq_left'` 29, `inf_eq_right'` 32 move to
`Order/Lattice.lean`.

**`Knowledge/Robust.lean`** (196; the characterization P, the rest L (R1); decision 10). Keep
`knownAmong_le_known` 180, `knownAmong_generated` 185 and what their proofs need. Drop
`Robust.sSup` 74, `sup` 78, `bot` 82, `knownAmong_eq_sSup` 110, `knownAmong_coind` 131,
`knownAmong_eq_sInf` 136, `knownAmong_mem` 156, `knownAmong_mono` 161, `knownAmong_eq_apply` 167,
`Generated.global` 190; and, once the regimes are gone, `robust_true` 66, `Robust.consistent` 71,
`robust_le_apply` 52, `le_robust` 54 if no kept proof needs them.

**`Knowledge/BIKnowledge.lean`** (189; C). Drop `le_known` 141 (the bridge to the robust
definition; with it the import of `Robust.lean`). The rules `known_iff` 130, `known_exact` 135,
`knownAt_coind` 170, `knownAt_self` 177 stay as the rule set. One namespace in place of two
(55-146, 148-189). `Lattice.Generated.le` 69 and `known_elim` 73 leave the `Lattice` namespace.

**`Regimes/Monotone.lean`** (146; becomes `Knowledge/Monotone.lean`, about 45). Keep
`known_generated_eq_gfp` 34, `le_knownAt_of_monotone` 108, `knownAt_eq_apply_of_monotone` 117,
`knownAt_lfp` 132, `lfp_le_knownAt` 136. Drop, legacy (the robust definition):
`robust_iff_consistent` 39, `knownAmong_eq_gfp` 44, `knownAmong_const` 48,
`gfp_le_knownAmong_of_mixed` 54, `exists_gfp_ne_knownAmong_of_mixed` 78. Drop, unused:
`knownAt_mono_cut` 113, `le_knownAt_of_eq_apply` 123, `knownAt_top_of_monotone` 128,
`lfp_eq_sInf_knownAt` 140.

**`Regimes/Measure.lean`** (56; P; becomes `Knowledge/Measure.lean`; decision 6). Keep; receives
`guard` and its two lemmas.

**`Combined/Support.lean`** (162; C). Drop `fits_measured` 115 with `MeasuredUpdate.lean`. One
namespace in place of four (39-77, 79-99, 103-122, 126-162). `same_on_support` 141 and
`two_routes` 150 stay.

### 2.7 `ProgramLogic/Coinduction`, `ProgramLogic/Judgment`

**`Coinduction/GPaco.lean`** (242; C). Drop, legacy generality: `rclo_mono` 41,
`gpaco_mono_clo` 82, `gpaco_rclo` 89, `gpaco_clo` 91, `gpaco_gen_guard` 94, `gpaco_uclo` 168,
`gpaco_weaken` 174, `gpaco_bot_unfold` 215, `wcompatible_sup` 233.

**`Coinduction/Simulation.lean`** (171; C). Drop `gfp_sim` 48, `gfp_sim_param` 57.
`gfp_le_gfp_of_apply_le` 164 goes with its row in `docs/consistent-knowledge.md:410`, or both
stay. The heading "## Closing" at 141 is renamed.

**`Coinduction/Closing.lean`** (47; C). Keep.

**`Judgment/Core.lean`** (419; C). Keep. The docstring (11-12) cites notes 1 and 2.

**`Judgment/Iface.lean`** (316; C). Drop: `instCoeFun` 46, `empty_apply` 65, `le_def` 79,
`Iface.const` 60, `union_apply` 70, `union_mono` 163; `PersFrame` 83 with `persFrame_empty` 95,
`persFrame_union` 99; `Iface.Sub` 167 with `Sub.refl`, `left`, `right`, `union`, `ofEmpty`
(178-194) and the `example` at 200. The lattice, `MaskMono`, `NotValue`, `Composable` and their
instances stay.

**`Judgment/CallSpec.lean`** (291; C). Drop the algebra: `instEmptyCollection` 147,
`instUnion` 155, `empty_spec` 170, `union_spec` 174, `iface_empty`, `iface_union`,
`iface_empty_le`, `iface_union_le`, `union_iface_le`, `iface_le_union_left` 201,
`iface_le_union_right` 206, `iface_le_of_spec` 211, `sub_iface_union`, `iface_union_sub` 223;
`FirstOrder` 229 with `firstOrder_empty` 235, `firstOrder_union` 239; `PersFrame` 243 with
`persFrame_empty` 253, `persFrame_union` 257, `persFrame_of_firstOrder` 262,
`persFrame_iface` 268; the `example` at 280. Receives `CallSpec.family`, `family_spec`,
`family_intro`.

**`Judgment/Call.lean`** (186; C). Keep the rule of a call (37-67). Drop `gwp_iface_empty` 82,
`gwp_iface_union` 89, `pwp_call_sub` 96, the `example` at 105, `Callable` 141 with `of_le`,
`of_sub`, `of_closed`, `mono`, `union` (151-178). If the lock's rules are not restated on the
accessor, `Callable` and `Callable.of_closed` stay.

**`Judgment/Closure.lean`** (430; C). Keep.

**`Judgment/Judgment.lean`** (813; C). Drop `gwp_coind` 438, `gwp_eq_gpaco` 78,
`pwp_coind_bot_strong` 534, `pwp_idem` 567; the lone unused rules `gwp_bind_strong` 207,
`gwp_frame_left` 263, `gwp_frame_right` 274, `gwp_lift_atomic_step` 295, `gwp_pure_exec` 351,
`pwp_bind` 642. `twp_gwp` (582-588) moves to the total side. The rules of `pwp` in the user's
form (595-680) and the proof-mode instances stay. Receives the overview of the hub.

**`Judgment/World.lean`** (382; C). Drop, unused: `pwp_lift_domain` 165, `gwp_iff_pwp_const` 299,
`pwp_sub` 350, `pwp_weaken_hyp` 361, `gwp_congr_dec` 370. Drop with linking: `frame_galois` 189,
`wpPre_sep_persistent` 197, `wpClo_sep_persistent` 229, `gwp_mono_iface_pers` 260,
`pwp_sub_iface` 356, `pwp_bot_sim` 88. Docstring 7-22; "(note 1, §5)" at 165; two sections named
`world` (107, 333).

**`Judgment/Adequacy.lean`** (208; C). Drop `wptp_erasedSteps` 108, `wptp_result` 159.

**`Judgment/Total/Judgment.lean`** (343; P; decision 6). Drop the lone unused rules
`twp_value_inv` 85, `twp_step_inv` 98, `twp_lift_step` 106, `twp_lift_atomic_step` 114,
`twp_lift_pure_det_step` 122, `twp_pure_step` 129, `twp_pure_exec` 134, `twp_fupd` 240,
`twp_frame_left` 260, `twp_frame_right` 271, `twp_lift_domain` 335. "note 1, §5" at 13.

**`Judgment/Total/Adequacy.lean`** (255; P). Keep.

### 2.8 `ProgramLogic/Level` (becomes `Ranks`), `Knowledge`, `Combined`

**`Level/WeakestPre.lean`** (312; C). Drop `twp_cut_mono` 63, `twp_cut_univ` 67, `fits_twp` 115.
Receives `pwp_weaken_cut`. `HasRank.pwp_iface` 275 and `HasRank.twp` 299 stay.

**`Level/Adequacy.lean`** (218; C). Drop `twp_adequacy` 206. `pwp_invariance` 90 and
`pwp_progress` 118 lose their users with the dropped examples and go unless a document states
them.

**`Knowledge/Claims.lean`** (497; C). Drop `Consistent.impl` (336-357) and the imports of
`Implements` and `Licence`; `runOne_spec` 128; `Consistent.gwp_run` 304, `gwp_run_post` 321;
`Global.valid` 381 (it repeats `Global.known_valid` 377). `known_gwp_run` 453 and
`known_gwp_run_post` 461 go with their row in `docs/consistent-knowledge.md:430`, or stay.
Docstring 45-48.

**`Knowledge/ClaimsTotal.lean`** (171; P; decision 6). Drop `tvalid_iff` 87.

**`Knowledge/Positions.lean`** (202; C). Keep; its unused rules are rows of the positions table.
The citation of `Nested` at 34 goes to `Decorator`.

**`Knowledge/Replacement.lean`** (352; C). The `example`s at 325, 332, 342 move to
`Examples/ProgramLogic/Formula/Positions.lean`.

**`Combined/Claims.lean`** (132; C). The docstring at 16-18 cites `Strata`; it points to
`Formula/Import.lean`.

### 2.9 `ProgramLogic/Formula`

**`Formula.lean`** (372). Receives `Level.plainWp`; `Level.run` and `plain_eq_wp` are stated with
it. The notations of the layer are defined here once.

**`Code.lean`** (173), **`Invariants.lean`** (215), **`Binders.lean`** (141). Keep. `existsData`
and `forallData` exist in one arrangement of universes (`Binders.lean:78-83`); noted, not changed.

**`Logic.lean`** (265). Drop `nested` 225, `lateChoice` 233 with `lateChoice_pred` 238, `cell` 245
with `cell_pred` 250, the notation at 219-221. Docstring 19-23, 35-36.

**`Import.lean`** (219). Use `L.plainWp c` at 120, 133, 143.

**`Replacement.lean`** (309). `plainWp` 220 moves out. Drop `moves_lateChoice` 194,
`moves_cell` 200 (docstring rows 27-28, 69). `move_read` 124 becomes `moves_read`. Use `PredK`
at 117.

### 2.10 `HeapLang`

**`Basic.lean`** (71), **`Laws.lean`** (465), **`Total.lean`** (123). Keep. The docstring of
`gwp_fork_ctx` (`Laws.lean:431`) mentions linking.

**`Reshape.lean`** (309). Keep, with every instance. `pwp_rec_reshape_coind` 288 loses its user.
`set_option synthInstance.checkSynthOrder false in` at 174 stays, with a comment. The docstring
cites a dropped example.

**`Exec.lean`** (73). Keep `cellState`, `heapOf_cellState_self`, `heapOf_initHeap_one_self` (the
limit examples). Drop `erasedSteps_of_baseStep` 35, `not_notStuck_app_lit` 42 and the two
`_reshape` lemmas at 54, 65.

**`Tactics.lean`** (241). Drop `hl_pures_to_closure` 191 and `hl_closure_guard` (173-186).

**`HeapLang.lean`** (49). Import `Judgment.lean` and `World.lean` in place of the hub.

**`Adequacy.lean`** (128). Drop the `example` at 49, `pwpAt_adequacy_heap` 99,
`pwpAt_adequacy_noLabels` 115, the paragraph at 24-29; import `Ranks/Adequacy.lean`.

## 3. Examples

### 3.1 Examples that go (67 files, 29,859 lines)

| Directory | Files (lines) | Reason |
|---|---|---|
| `Examples/Model/Basics` | `ProofMode` 90 | L: a smoke test whose question is settled; its docstring says nothing uses it |
| `Examples/Model/Contracts` | `Continuation` 535, `PositiveCone` 372, `RelationalTests` 910; `Switch/` `FixedHandler` 137, `Hart` 430, `Instance` 825, `ReflectionRegistry` 226 | L (R0): tests of note 3 and a port of the Rocq proof of concept; decision 4 |
| `Examples/Model/Knowledge` | `MeasuredUpdate` 581 | P: the measured regime in the logic; decision 4 |
| `Examples/Model/Labels` | `Calculations` 331, `LabelSum` 388, `Lookup` 805 | `Calculations` L (note 2); the other two P, with the blocks; decision 4 |
| `Examples/Model/Order` | `MixedFixpoint` 202 | L: a note no file imports |
| `Examples/Model/Tokens` | `NoUniversalTable` 98 | P: a limit of tables; decision 3 |
| `Examples/ProgramLogic/Basics` | `InvNotCovariant` 285 | P: a limit of invariants the frame does not state; decision 17 |
| `Examples/ProgramLogic/Compose` | `MixedFixpoint` 51, `TaskQueueLock` 455, `TaskQueueWithLock` 303, `TaskQueueWorlds` 345 | L (R0): tests of linking; decision 1 |
| `Examples/ProgramLogic/Contracts` | `ContinuationInvariant` 698, `SlotContract` 861 | L (R0); decision 4 |
| `Examples/ProgramLogic/Formula` | `Nested` 122, `Slot` 155 | P: contained in `Decorator` and `Positions`; decision 13. `Slot.known_of_isolated` and `take_wand` move to `Positions` |
| `Examples/ProgramLogic/Kernel` | 13 files, 6,385 | P; it uses `linked_intro` and `pwp_link_mask_union`; decision 7 |
| `Examples/ProgramLogic/Knowledge` | `StoredTaskTotal` 369, `TwoLevels` 539 | P: `KnotFactorial.main_total` tests the total claims; `TwoLevels` rests on `Strata`; decisions 4 and 6 |
| `Examples/ProgramLogic/Labels` | `NodeInvariants` 587, `SameInvariantWP` 424 | the first P (`Modules/Mailbox` shows the same pattern), the second L (note 2) |
| `Examples/ProgramLogic/Library` | `TaskQueue` 900, `TaskQueueClient` 499, `WithLock` 477, `ModifyOnWithLock` 333 | L (R0): the queue as an interface, and tests of linking; decision 1 |
| `Examples/ProgramLogic/Modules` | `BatchBody` 76, `BatchProvider` 53, `Relay` 134, `RelayPair` 85 | P; decision 12 |
| `Examples/ProgramLogic/Scoped` | `LockScoped` 1,060 | L (R0); decision 3 |
| `Examples/ProgramLogic/Static` | 6 files, 2,976 | L (R0): static libraries over tokens; decision 3 |
| `Examples/ProgramLogic/Stored` | `StoredCodeFloor` 1,020, `TaskQueueFloor` 676 | the first P (decision 8), the second L |
| `Examples/ProgramLogic/Tokens` | 10 files, 4,061 | L (R0), with three P files (the closures); decision 3 |

### 3.2 Examples that stay (about 49 files, 8,900 lines)

| File (lines now) | What it is the test of | Action |
|---|---|---|
| `Model/Basics/NegativeFixpoint` (61) | `no_negative_fixpoint`, a stated limit | to `Model/Limits/`; a namespace; the docstring at 23-34 names consistent knowledge in place of the first prototype's ways around the limit |
| `Model/Labels/WorldUpdate` (230) | a validity that is neither monotone nor antitone (`not_monotone_worldUpd`, `not_antitone_worldUpd`) | to `Model/Limits/`; its token (29-130) becomes the shared one-shot cell |
| `Model/Foundations/Storage` (54), `Model/Ghost/SavedSelf` (58) | stratification alone: `native_exact`, both routes of `storable_iff` | merge into `Storage` |
| `Model/Foundations/TwoClaims` (49) | knowledge alone: `known_mem`, the two-claims example of §3 | `valid` 26 gets an entry in the naming allow-list |
| `Model/Knowledge/StoredUpdate` (420) | the combination in the model: `fits_known`, `fits_fupd` | to `Model/Foundations/`; `updateGS` takes an explicit decoder; notes 91-102 go |
| `Model/Ghost/BaseNames` (120) | `ownBaseNamed_alloc` | keep |
| `Model/Ghost/Saved` (475) | `not_fits_savedProp`; a mutable higher-order ghost variable | trim to the nesting section and one pointer variant (about 150) |
| `Model/Ghost/Worlds` (161) | components found by instance search; `savedProp_agree`; adequacy by rank | keep |
| `Model/Ghost/OneShot` (new, about 100) | — | the one-shot cell, from `Model/Tokens/RegCam.lean` |
| `Model/Ranks/RankInference`, `FloorProofMode` (new, about 375) | rank inference; the floor in the proof mode; `not_fits_invP` | the tests moved out of `HasRank.lean`, `RankLe.lean`, `Floor.lean` |
| `ProgramLogic/Basics/HeapLangBasic` (210) | the tour of the instance | keep |
| `ProgramLogic/Basics/Nested` (351) | ranks on programs: nested invariants, a weakest precondition in an invariant, `HasRank.pwp_iface`, `MaskBelow` | each example is written twice (79-130, 241-283); trim to about 250 |
| `ProgramLogic/Basics/OrdinalHeap` (159) | a limit rank; adequacy at `ω + 1` | port from `pwpAt_adequacy_noLabels` and the `_level` rules |
| `ProgramLogic/Foundations/Callback`, `CallbackFlat`, `CallbackTower`, `CallbackDecoder` (630) | one proof on each foundation and on both: `Flat.instRegistry`, `two_routes`, `same_on_support` | keep |
| `ProgramLogic/Knowledge/StoredTask` (501), `KnotFactorial` (551) | the combination without the formula language: `Claims.AtLevel.fits_known`, claims with a result, total claims | the notes at 89-111 and 89-114 go |
| `ProgramLogic/Formula/World` (158) | the assembly of a world | fix the docstring at 37-41; receives the one data cell and the one task claim |
| `ProgramLogic/Formula/Client` (230), `Link` (262) | a library at an abstract signature, linked at two assemblies; a third party's fragment | `Client` docstring 28-33; `Link` drops its import of `Cells` |
| `ProgramLogic/Formula/Cells` (235) | `Encoded.inv_alloc_self` (the factorial); `exchange_known` | drop the wrappers `exchange_run`, `skip_known`, `run_cell`, `demo_closed`; becomes `Factorial.lean` |
| `ProgramLogic/Formula/Positions` (153) | `Claims.negative_intro`, `mixed_intro`, `mixed_elim` | receives two theorems of `Slot` and the three tests of `Knowledge/Replacement.lean` |
| `ProgramLogic/Formula/Decorator` (285), `CellList` (102) | `Level.withdraw`, `deposit`, `positive`, `Moves.elim`, the `moves_` lemmas | `CellList.cells` is defined by `Encoded.bigSep` and moved by `moves_bigSep` |
| `ProgramLogic/Formula/PrivateReader` (113), `ImportReader` (228) | the level above: `Level.above`, `Above.import_plain`, `Above.run`, `Above.subWorld` | the comparison with `TwoLevels` (36-43) goes |
| `ProgramLogic/Formula/PlainNotKnown` (258), `PlainNotKnownCall` (215), `NoSameRankImport` (127), `NoRewriteUnderHandle` (173) | the four stated limits of §5 | `NoRewriteUnderHandle` docstring 9-10; its unused `wandCode_pred` and `level_equal_reading_distinct_tags` go |
| `ProgramLogic/Modules/Contracts`, `Registration`, `Application`, `Facade` (418) | contracts as structures of `Prop`; registration; a client that sees no foundation | `Contracts` docstring 10-12 |
| `ProgramLogic/Modules/PumpBody`, `CounterBody`, `AdapterBody`, `Providers` (244) | one callback per hypothesis of the registration rule | merge into `Providers` |
| `ProgramLogic/Modules/Mailbox`, `MailboxRun`, `MailboxLink`, `MailboxLimit` (506) | the backend on ranks alone, and what it cannot do | `Mailbox` drops its import of `RegCam` |
| `ProgramLogic/Modules/Queue`, `QueueRegistration`, `QueueLink` (394) | the backend on both foundations: `Claims.known_coind`, `Encoded.bigSep_pred`, the limit `scheduleExchange` | drop `Queue.main_safe`, `QueueLink.scheduleBatch`, `QueueLink.relay` |
| `ProgramLogic/Library/TaskQueueCode` (166), `Lock` (793), `LockedQueue` (377), `TaskQueueKnown` (460) | the library under the queue backend | to `Modules/QueueLibrary/`. `TaskQueueCode`: drop the section `Task` (132-161) and the registry of `QBase`. `Lock`: keep 104-400 and 512-553 without `FirstOrder`, `fits_pwp_lockIface`, `pwp_acquire`, `pwp_release`; drop `Impl` (402-510) and the tests (555-788). `LockedQueue`: keep 73-200. `TaskQueueKnown`: drop the example tasks (162-168, 257-340, 402-456) and the import of `TaskQueueClient`; docstring 11, 28-40 |

Across the kept examples: one namespace scheme; the five "What was awkward" sections go; the
redundant imports go (`Cells:5`, `Decorator:3`, `NoSameRankImport`).

## 4. Scripts and root files

| File | Change |
|---|---|
| `no-step-index/NoStepIndex.lean` | imports `NoStepIndex.Theory` and the examples; a module docstring |
| `no-step-index/NoStepIndex/Theory.lean` (new) | imports the theory in the order of the review guide: base, ranks, knowledge, combined, the formula language, the instance |
| `scripts/check-layers.py` | the tier column and rule R5 go; the table loses the dropped directories; `LISTED` and `FOUNDATIONS` name the kept examples; the header no longer repeats the table |
| `scripts/check-citations.py` | the Lantana tagging and the Rocq aliases go |
| `scripts/check-all.sh` | every step can fail; the citations of comments are checked with no finding expected; the naming lint is a step with an allow-list |
| `scripts/Axioms.lean` | `mainTheorems` without `instTokenG`; fails on a declared axiom or a non-standard one |
| `scripts/LintAll.lean` | fails on a finding outside its list |
| `scripts/check-guide.py`, `scripts/AllNames.lean` | unchanged |
| `no-step-index/lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | unchanged |

## 5. Documents

| Document | Lines | Verdict |
|---|---|---|
| `docs/two-foundations.md` | 643 | keep; the edits of the plan's §7 |
| `docs/consistent-knowledge.md` | 464 | keep and trim |
| `docs/no-step-index-review-guide.md` | 666 | regenerate |
| `no-step-index/README.md` | 2,498 | rewrite to about 200 lines |
| `docs/stratified-higher-order-ghost-state.md` | 510 | merge the statements of §4 to §8 into `two-foundations.md` §2, then drop |
| `docs/syntax/cris-syntax-plan.md` | 380 | merge rows 3 and 4 of its §2 table and the points of its §8 into `two-foundations.md` §5, then drop |
| `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md` (note 1), `docs/positive-recursion-and-wp-inside-invariants.md` (note 2), `docs/fixed-points-of-relational-tests.md` (note 3), `docs/xv6-switch-poc.md` | 725 | yours; to `docs/history/no-step-index/` |
| `docs/separate-foundations/separating-lantana-foundations.md`, `docs/syntax/lantana-two-foundations-proposal.md`, `docs/syntax/lantana-cris-syntax.md` | 1,433 | yours; to `docs/history/no-step-index/`. The extension policy (§5) and the motivation for paired constructors (§3) of the last are merged into `two-foundations.md` §5 first |
| `docs/xv6-switch-poc.zip`, `docs/separate-foundations/lantana-model-split.zip`, `docs/syntax/lantana-kwp-evidence.zip`, `docs/syntax/lantana-cris-syntax.zip` | 1.07 MB | drop (decision 16) |
| `docs/self-referential-contracts-without-step-indexing.md`, `docs/stratified-model-and-anchored-fixed-points-digest.md`, `docs/core-theory-and-consistent-knowledge-digest.md`, `docs/prototype-redesign-model-and-program-logic.md`, `docs/prototype-redesign-review-guide.md`, `docs/ghost-state-redesign-proposal.md`, `docs/ghost-state-redesign-plan.md`, `docs/ghost-state-redesign-handoff.md`, `docs/syntax/implementation-plan.md` | 3,886 | drop: records of R0 to R4 |
| `docs/simplifying-the-port.md`, `docs/studying-the-prototype.md`, `docs/task-queue-without-step-indexing.md` | 2,565 | drop here: documents of the port lane, identical on `agent/no-step-index-port` |
| `docs/ghost-state-check/` | 34 files, 6,576 lines | drop |
| the 19 documents of the main library, `NOTICE`, the root `README.md` | — | not in scope; the root README gains one line that points to the prototype |

Defects of the current documents to fix in passing: `docs/two-foundations.md:22` (a pointer to
the R2 design), `:186-187`, `:421` (a path), `:550` (`pwpAt_adequacy`);
`docs/consistent-knowledge.md:329`, `:355`, `:454-460` ("§3" for the formula language), `:353`,
`:344`, `:347` (history), `:11`, `:244` (note 1 as the model); the review guide's rows that say
nothing (`:153`, `:154`, `:181`, `:385`, `:501`) and its wrong rows (`:364`, `:418`, `:579`).

## 6. Dependences to cut

Kept modules that import a module that goes:

| Kept module | Imports | Cut |
|---|---|---|
| `ProgramLogic/Knowledge/Claims` | `Judgment/Implements`, `Judgment/Licence` | drop `Consistent.impl`; move `CallSpec.family` |
| `ProgramLogic/Judgment/Adequacy`, `ProgramLogic/Level/WeakestPre`, `HeapLang/HeapLang` | `Judgment/WeakestPre` | import `Judgment.lean`, `World.lean`, `CallSpec.lean` |
| `HeapLang/Adequacy` | `Level/Level` | drop the two `pwpAt` wrappers |
| `Examples/…/Library/Lock` | `Level/Compose` | drop its linking tests |
| `Examples/…/Library/TaskQueueCode` | `Level/Level`, `Model/Tokens/RegCam` | drop its section `Task`; `QBase` without the registry |
| `Examples/…/Library/TaskQueueKnown` | `Library/TaskQueueClient` | move `foreverV`, `helperV`, `helper2V`, or drop its example tasks |
| `Examples/…/Modules/QueueLink` | `Modules/BatchProvider`, `Modules/RelayPair` | drop `scheduleBatch`, `relay` |
| `Examples/…/Modules/Mailbox` | `Model/Tokens/RegCam` | unused import |
| `Examples/Model/Knowledge/StoredUpdate` | `Model/Tokens/RegCam` | `RCell` from `Examples/Model/Ghost/OneShot` |

Uses of dropped declarations inside kept files, outside comments:

| Declaration | Kept files that use it |
|---|---|
| `pwpAt` and its lemmas | `HeapLang/Adequacy` 5, `Library/Lock` 11, `Library/TaskQueueCode` 1, `Basics/OrdinalHeap` 2 |
| `LabelGS` | `Model/Ghost/Labels` (its definition), `Model/InvTower/Invariants` 4, `HeapLang/Adequacy` 4, `Library/Lock` 5, `Library/TaskQueueCode` 1, `Basics/OrdinalHeap` 2, `Model/Knowledge/StoredUpdate` 1 |
| `Callable` | `Judgment/Call` (its definition), `Library/Lock` 8, `Library/LockedQueue` 2 |
| `Iface.Sub`, `pwp_call_sub`, `pwp_sub_iface` | `Judgment/Call`, `CallSpec`, `World` (their definitions), `Library/Lock` 4 |
| `linked`, `Implements`, `Impl` | `Knowledge/Claims` 2, `Library/Lock` 6 |
| `RegCam`, `RCell` | `Model/Knowledge/StoredUpdate` 12, `Library/TaskQueueCode` 2, `Modules/Mailbox` 1 |
| `PersFrame`, `FirstOrder` | `Judgment/Iface`, `CallSpec` (their definitions), `Library/Lock` 3 |
| `knownAmong`, `Robust` | `Model/Knowledge/Robust` (kept in part), `Model/Knowledge/BIKnowledge` 3 |
| `fits_measured` | `Model/Combined/Support` (its definition) |

No kept file uses the tokens, the stored judgment, the blocks, the anchored contracts, the strata
or `pwp_weaken_cut_dec`.

## 7. The data

The surveys behind this inventory are rebuilt by `docs/cleanup/tools/survey.sh` on a built tree:

- the import graph (`tools/graph.py`): the `import` lines of the 226 modules, with transitive
  closures;
- the survey of uses (`tools/Usage.lean`): for each of the 5,340 declarations of the package, its
  kind, module and lines, and the number of other declarations that use it in the theory, in the
  examples and in its own module;
- a search of each "unused" name in the sources with comments removed (`tools/mentions.py`);
- the kept set against the graph (`tools/kept-set.py`, with the lists `tools/drop-theory.txt` and
  `tools/drop-examples.txt`).

The round in which each file entered is read from `git log --follow`. The ten readings that this
inventory condenses are in [`readings/`](readings/README.md).

Their blind spots: anonymous `example` blocks (198 in the package), `rfl` lemmas that `simp` uses,
instances reached only by instance search, macros and notations. At `8a4f3bca` the survey reports
2,534 declarations of the theory, of which 594 are used by no other declaration and 284 only by
examples.
