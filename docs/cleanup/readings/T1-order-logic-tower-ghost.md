# Findings of lane T1: `Model/Order`, `Model/Logic`, `Model/Tower`, `Model/Ghost`

I ran `git grep -w` in `no-step-index/NoStepIndex/` on every name I call unused. Four results changed the first report:

- **The four lattice forms in `FitsFix` are no longer LEGACY.** `fits_sInf`, `fits_sSup`, `fits_lattice_gfp` and `fits_lattice_lfp` are cited by the docstring of `Model/Combined/Descent.lean` (lines 30-33 and 62-63) as part of the note-3 descent ("`Fits r` is a complete sublattice"). They are now CURRENT BUT PERIPHERAL and go with the decision on the contract and descent library. `FitsFix` moves from KEEP AND TRIM to KEEP.
- **`decAt_inl` and `decAt_inr` are used**, by `simp only` in `Examples/Model/Labels/Lookup.lean` (lines 416, 422, 516, 559). They move with `decAt`.
- **`ownGhost` is also named** in the docstring at `Ghost/In.lean:13`, which must change if it is dropped.
- **`BILoeb`, `BIPersistentlyForall` and the Floor proof-mode instances** have no use by name, but instance search could reach them. I judge them as interfaces and say a build must confirm.
- The other names showed no new uses. `BIFix.lfp_le_gfp` is still unused: the use in `Labels/Calculations.lean:266` is the `Lattice` version.

Paths are relative to `no-step-index/NoStepIndex/`, except those starting with `docs/` (repository root), `no-step-index/` or `scripts/` (under `no-step-index/`).

# Summary

**Counts.** 19 files, 4903 lines:
- **KEEP:** 4 — `Logic/Pred`, `Tower/IProp`, `Tower/FitsFix`, `Ghost/In`.
- **KEEP AND TRIM:** 12 — `Lattice`, `BIFix`, `Logic/Instance`, `Logic/Own`, `Rank`, `World`, `Fits`, `HasRank`, `Floor`, `Ghost/Own`, `Base`, `Labels`.
- **MERGE:** 3 — `RankLe` into `HasRank` and `Floor`; `Names` and `Named` into one file.
- **DROP:** 0.

Every file is CURRENT. The estimates in lines:
- About 385 can be dropped: LEGACY or used by nothing.
- About 550 can move to examples: about 375 of `example` tests in theory files, about 35 of `decAt`, about 140 of order theory used only by examples.
- About 330 are CURRENT BUT PERIPHERAL and left to you: the floor's laws and proof mode, `ownBaseNamed`, the contract and descent toolbox.
- Before your decisions, the 4903 lines become about 3950.

**Main findings**
1. **The in-file tests hide most of the "unused" instances.** 26 of the 27 "unused" instances in `Model/Tower` are exercised by `example` tests in the theory files (`HasRank.lean:207-411`, `RankLe.lean:104-166`, `Floor.lean:376-487`). The exception is `instORADiscreteFun`, which is LEGACY. These instances are the interface: rank inference for every connective. Keep them and move the tests to an example file.
2. **LEGACY clusters:**
   - **Discreteness** (first prototype; superseded by `UpdV` in the round of ghost state over any `GF`): `World.lean:45,50,187-190`, `Logic/Own.bupd_ownM_updateP` (:86), `UpdV.of_updateP` (`Ghost/Own.lean:41`), `ownBaseIn_updateP` (`Base.lean:124`), `World.base_updateP` (`Ghost/Own.lean:114`).
   - **Indexed variants:** 13 `validN`/`ordN` lemmas in `World.lean` (first prototype).
   - **Note-2 calculations:** the sharp simplification (`Lattice.lean:521-556`), `gfp_env_eq`/`gfp_env_le`/`le_env_iff` (595-606), and `not_fits_emp_wand_ownM_point` (`Fits.lean:396`).
   - **Smaller items:** `instBILoeb` (`Instance.lean:136`); `ownGhost`/`fits_ownGhost` (`Ghost/Own.lean:141,215`); `IsInteriorOperator` with `isInteriorOperator_floor` (`Lattice.lean:439`, `Floor.lean:139`). Dropping the last removes `Floor`'s only reason to import `Lattice`.
3. **Order theory that only examples or the contract library use:**
   - Only examples: `GaloisAnti`, `IsClosureOperator`, `MapsSSupToSInf`, `iInf`/`iSup`, 6 `set_*` lemmas, `env_prop_iff`, `Runs`. Their users are `RelationalTests`, `Calculations`, `Continuation` and `ReflectionRegistry`.
   - Only the contract and descent library (`Model/Contracts`, `Regimes/Strata`, `Combined/Descent`): products, `lfp_le_of_eq`/`le_gfp_of_eq`, the map form of Knaster–Tarski, and the four lattice forms in `FitsFix`.
   - `Model/Order` has no bundled maps.
4. **What the kept theory needs from three files:**
   - `Floor`: about 60 lines (57-120).
   - `RankLe`: the class and `RankLe.zero`. The syntax layer asks for `[RankLe s (Rank.succ r)]` (`Formula.lean:335,344,349`, `Code.lean:105,112`, `Replacement.lean:112,190`, `Logic.lean:217`), and `RankLe.zero` discharges it at HeapLang's program rank `Rank.zero` (`HeapLang/Adequacy.lean:57-59`).
   - `FitsFix`: `fits_gfp_of`, `fits_lfp_of`, `fits_lfp` and `fits_sInf_apply`.
5. **`Model/Ghost`:**
   - Merge `Names`, `Named` and the `BNamed` section of `Base` into one file.
   - Move `UpdV` (`Ghost/Own.lean:34`) to `Logic/Own`. It restates `bupd_ownM_updateP_of_valid` (`Logic/Own.lean:76`), whose alias is `bupd_ownM_updV`.
   - `GhostIn` (`In.lean:29-83`) and `BaseIn` (`Base.lean:31-84`) are copies of each other.
   - The same 4-line update proof appears four times.
   - `decAt` (`Labels.lean:110-144`) is used only by the `Lookup` example.
   - `NoLabels` means "no names"; `LabelGS` does not hold ghost names.
6. **Rank instances:**
   - `instRankNat` (`Rank.lean:172`): in the theory, only the `Nat` instances and tests of `HasRank`/`RankLe`; 50 example modules.
   - `instRankOrdinal` (:193): in the theory, only the `HasRank` tests; 19 example modules, including every formula example.
7. **Conventions are uniform.** The only blemish is a redundant `open ORA (core pcore unit)` in five `Ghost` files.
8. **Stale text:**
   - "note 1/note 2 §n" at `Lattice.lean:5,254,521,558,561,625`, `BIFix.lean:9`, `Fits.lean:7,14,67,396`.
   - The note-2 table at `no-step-index/README.md:1996-2004` names declarations to be dropped.

**Worth keeping beyond the bare theory (main entries)**
- **`HasRank`/`RankEq` rank inference.** `invP N P` and `savedProp_alloc_native` find the rank themselves, so no hand-made `Fits` proof is needed. KEEP AND TIDY: move the tests; keep all connective instances.
- **`RankLe`.** The syntax layer's rank side condition is discharged silently. KEEP AND TIDY: merge.
- **`Fits` closure rules.** A fragment author proves an algebra's `fits` field by composing them. KEEP AS IT IS.
- **`GhostIn`/`BaseIn` components.** A library is written once for any world that contains it. KEEP AND TIDY: unify the copies.
- **Named `own`/`own_alloc`.** KEEP; `ownBaseNamed` is CURRENT BUT PERIPHERAL.
- **`LabelGS`,** a decoder that carries its `Stratified` proof. KEEP; consider renaming.
- **`UpdV`.** KEEP AND TIDY: move it.
- **Floor proof mode.** CURRENT BUT PERIPHERAL: it lives with the floor examples.
- **Bundled maps in `Model/Order`.** None exist: NOT WORTH KEEPING.

**Main questions for you**
1. Keep the floor's proof mode and its connective laws?
2. Move the tests to one example file, or drop them?
3. Keep the contract and descent toolbox (`Lattice` parts, `FitsFix` lattice forms, `Model/Contracts`, `Regimes/Strata`, `Combined/Descent`)?
4. Drop the note-2 leftovers along with the README table and the comment citations?
5. Keep `ownBaseNamed`? It is in `mainTheorems` but used only by an example.
6. Renames and unifications: rename `NoLabels`, `LabelGS` and `Hlt`; unify `GhostIn` with `BaseIn`; define `BIFix.lfp`/`gfp` as the `Lattice` versions.

---

# Full findings

**Caveat on the data.** I checked every "used by nothing" below with `git grep -w`. Some cases still need a build before removal:
- Instances reached by instance search.
- `@[simp] … := rfl` lemmas (`World.lean:127,132`, `Labels.lean:70`).
- The notations at `Lattice.lean:108-110`.

**History:**
- 2026-12-08, first prototype: `Lattice`, `BIFix`, `Logic/*`, `Rank`, `World`, `Fits`, `HasRank`, `FitsFix`, `Labels` core, `IProp`.
- 2026-12-10, port round: `Floor`, `RankLe`.
- 2026-12-12, ghost state over any `GF`: `Ghost/Own`, `In`, `Names`, `Named`, `Base`.

**Classes:** CURRENT; LEGACY (with the round it comes from and what superseded it); PERIPHERAL (short for CURRENT BUT PERIPHERAL).

## 1. Per file

### `Model/Order/Lattice.lean` (774)

1. **Role.** Shared base: lattices, Knaster–Tarski, the lattices `Prop`, `A → L` and `PROP`, families. It also holds toolboxes for libraries and examples.
2. **Verdict.** KEEP AND TRIM; CURRENT. Core: 47-322, 324-413, 417-425, 500-503, 563-593, 608-621, 625-665, 735-771.
   - **Theory users of the core:**

     | Part | Used by |
     |---|---|
     | The core of 47-322 | everywhere |
     | Closure form | `FitsFix`, `Contracts.Descent` |
     | Map form | `Contracts.Antitone/Descent`, `Combined.Descent` |
     | `GaloisConnection` | `Coinduction.Simulation` |
     | `env`, `env_le_apply`, `le_env` | `Knowledge.Robust` |
     | `env_eq_of_monotone` | `Regimes.Monotone` |
     | `pgfp` | `GPaco`, `Simulation` |
     | Families | `Judgment`, `BIKnowledge`, `BIFix` |

   - **PERIPHERAL, for libraries no kept layer needs:**
     - Products `prod_le_iff` and `instCompleteLatticeProd` (224-252): used only by `Regimes.Strata` and `TwoLevels`.
     - `instLEProd` and `instIsPartialOrderProd`: used by `Contracts.Antitone/Reflection`.
     - `lfp_le_of_eq` (285) and `le_gfp_of_eq` (288): used only by `Contracts.Reflection`.
3. **Drop.**
   - **Used by nothing:** `sup_le_iff` (123), `sup_comm` (141), `prop_le_iff` (184), `prop_sSup_iff` (188), `pi_le_iff` (204), `lfp_const` (315), `GaloisAnti.isClosureOperator_right` (485), `pi_bot_apply` (744).
   - **LEGACY, first prototype, note 2 §1, a settled question:** `Monotone.iInf_eq_apply_bot` (530), `Monotone.iSup_eq_apply_top` (534), `forall_bientails_apply_false` (544), `exists_bientails_apply_true` (550).
   - **LEGACY, note 2 §5:** `gfp_env_eq` (595), `gfp_env_le` (599), `le_env_iff` (604).
   - **LEGACY, port round:** `IsInteriorOperator` (439), together with `Floor.isInteriorOperator_floor`.
   - About 90 lines in all.
   - **Keep:** `env_not`, `gfp_env_not`, `exists_gfp_env_ne` (608-621). They are cited at `Robust.lean:27` and in `docs/consistent-knowledge.md`.
   - **PERIPHERAL, move with their examples:**
     - `iInf`/`iSup` and 4 lemmas (151-165), `GaloisAnti` and 9 lemmas, `IsClosureOperator` and 2 lemmas, `MapsSSupToSInf` (427-519), six `set_*` lemmas (671-708): used by `RelationalTests` (note 3).
     - `env_prop_iff` (574): used by `Calculations`.
     - `Runs` (710-733): used by `Continuation` and `ReflectionRegistry`.
     - About 140 lines.
   - **Keep, although only examples use them:**
     - `prop_sInf_iff` (186) and `set_le_iff` (207): used by `TwoClaims`, an essential example.
     - `le_pgfp_iff` (659): the law of paco, cited in the README.
4. **Text.** The docstring is "the order-theoretic content of … ("note 2")"; the headings cite note-2 §§ (254, 521, 558, 625); line 561 refers to "the stronger, uniform specification `S_∀` of the note". `no-step-index/README.md:1996-2004` maps note 2 onto these declarations.
5. **Structure.** Optionally split off `Coinduction.lean` (paco and the envelope).

### `Model/Order/BIFix.lean` (130)

1. **Role.** Shared base: `lfp`/`gfp` on `A → PROP` with entailment laws. Used by the judgment, `Total`, `Stored`, `Combined/Block`, `BIMonotone`, `FitsFix`, `Level/WeakestPre`.
2. **Verdict.** KEEP AND TRIM; CURRENT.
3. **Drop.**
   - `lfp_unfold_1` (78) and `lfp_le_gfp` (124): used by nothing.
   - `gfp_unfold_1` (106): used only by `MixedFixpoint` (lines 160 and 163); optional.
   - Keep `lfp_mono`, `gfp_fold` and `gfp_mono`.
4. **Text.** Cites note 2 §1.
5. **Structure.**
   - `Mono`/`lfp`/`gfp` (26-34) duplicate the `Lattice` notions through the bridges at 43, 47 and 55: a relic of the first prototype.
   - Optional: define them as the `Lattice` ones.
   - There is a name clash when `Lattice` is opened.

### `Model/Logic/Pred.lean` (252)

KEEP; CURRENT. The characterization lemmas run from `pure_holds` (170) to `bupd_holds` (246). `intuitionistically_holds` is used by nothing; keep it, since it completes the family. The docstring is accurate.

### `Model/Logic/Instance.lean` (164)

KEEP AND TRIM; CURRENT.
- `instBILoeb` (136): no use by name and no Löb tactic in the package. LEGACY: copied from `UPred` in the first prototype, and out of place in a logic without later. A build must confirm.
- `instBIPersistentlyForall` (127): PERIPHERAL, optional.
- The docstring (7) lists both.

### `Model/Logic/Own.lean` (123)

KEEP AND TRIM; CURRENT.
- **Drop:** `ownM_mono` (47), `ownM_unit` (54), `intuitionistically_ownM_core` (63). Also `bupd_ownM_updateP` (86): LEGACY, the discrete route, superseded by `UpdV`.
- **Keep** the soundness lemmas (101-119).
- **Move** `UpdV` and `UpdV.of_update` here. State `bupd_ownM_updateP_of_valid` (76) with `UpdV` under the name `bupd_ownM_updV`, and drop the alias `Ghost/Own.lean:48`.
- The docstring (10-15) describes the discrete route.

### `Model/Tower/Rank.lean` (204)

KEEP AND TRIM; CURRENT.
- **Drop (PERIPHERAL, about 20 lines):** `lt_asymm` (45), `le_antisymm` (66), `le_total` (79), `not_le` (83), `max_lt_iff` (135), `max_le_iff` (139), `lt_max_iff` (143), `max_succ_succ` (162).
- The `le_refl`/`le_rfl` pair (51, 53) follows Mathlib; acceptable.
- **Instances:**
  - `instRankNat` (172) and `Rank.max_eq_nat_max`: in the theory only `HasRank` (`RankEq.max_nat`, tests) and `RankLe` (`nat_*`); 50 example modules.
  - `instRankOrdinal` (193): in the theory only the `HasRank` tests; 19 example modules, including the formula world. The `Ordinals` import serves only this instance.

### `Model/Tower/World.lean` (571)

KEEP AND TRIM; CURRENT. About 140 lines can go.
- **LEGACY, indexed variants:** `World.validN_iff` (216), `Hlt.validN_iff` (255), `proj_validN` (293), `proj_mono_ordN` (305), `glue_validN_iff` (344), `glue_validN` (357), `validN_of_glue_validN` (363), `glue_mono_ordN` (378), `sect_validN_iff` (415), `sect_validN` (420), `sect_mono_ordN` (429), `point_validN_iff` (493), `base_validN_iff` (538).
- **LEGACY, discreteness:** `instOFEDiscreteFun` (45), `instORADiscreteFun` (50; its only consumer is the example at 187-190), the examples at 187-190, and "discrete when those are" (21).
- **PERIPHERAL, used by nothing:**
  - `Hlt.op_fst`, `op_snd`, `unit_fst`, `unit_snd`, `core_fst`, `core_snd`, `valid_iff`, `ord_iff`, `inc_iff` (235-262). Keep `Hlt.core_eq` (244).
  - `toPred_injective` (97), `ofPred_injective` (100), `glue_glue` (169), `World.op_fst` (196), `World.unit_fst` (200), `World.valid_iff` (214), `proj_pcore` (290), `proj_mono` (299), `sect_op` (401), `sect_mono` (423), `point_fst` (452), `point_mono` (500), `point_inc_iff` (506), `base_mono` (541), `base_inc_iff` (546), `proj_base` (552), `sect_base` (554), `base_op_ghost` (562).
- `proj_fst` (127) and `glue_fst` (132) are simp rfl lemmas: confirm by a build.
- `Hlt` versus `Below` (68): optional rename. The lint finding on `toPred` (86) is a false positive.

### `Model/Tower/IProp.lean` (34)

KEEP; CURRENT. Optionally move `LivesBelow` to `Fits.lean`.

### `Model/Tower/Fits.lean` (410)

KEEP AND TRIM; CURRENT.
- **Drop:**
  - `not_fits_emp_wand_ownM_point` (396): LEGACY, note 2 §1.
  - `exists_lift_eq_lift` (115) with `lift_repr_lift` (110): redundant; medium confidence.
  - `livesBelow_unit` (343), `livesBelow_op` (347), `LivesBelow.mono` (353), `fits_pure_imp` (319): PERIPHERAL.
- **Keep** `Fits.iff_exists_lift` (101): cited at `Cut.lean:117` and in the frame.
- **Text:** note 1 §2 at 7, 14, 67.
- `Fits.intuitionisticallyIf` (`Floor.lean:281`) belongs here.

### `Model/Tower/HasRank.lean` (415)

KEEP AND TRIM (the trim is moving the tests); CURRENT.
- **Role.** Rank inference. It feeds `invP` (`InvTower/Invariants.lean:118`), `savedProp_alloc_native` (`Saved/Saved.lean:128`), `twp`, `fupd`, heap and tokens.
- **Move** the tests (207-411, about 200 lines) to an example.
- **Drop** `ownM_of_livesBelow` (202).
- **Keep all 14 instances that nothing uses by name.**
  - `later`, `and`, `imp`, `iff`, `wandIff`, `persistently`, `affinely`, `intuitionistically`, `bupd`, `val`, `RankEq.max_succ_left` (76) and `max_nat` (85) are exercised by the tests.
  - `bigSepM` (167) and `bigSepS` (172) are untested; they complete `bigSepL`.
- `of_eq` (100) and `lift_repr_of_le` (103) are used by the tests (276; 270, 385).
- The docstring lines 26-40 describe the tests.

### `Model/Tower/RankLe.lean` (170)

MERGE. CURRENT for the class and generic instances (36-67), which go to `HasRank`. PERIPHERAL for `FitsBelow` (93), `FitsBelow.of_hasRank` (98) and the `Nat` instances (71-83), which go to `Floor`. The tests go to an example.
- **What the kept theory needs:** the class and `RankLe.zero` (45).
- **Drop** `of_lt` (65).

### `Model/Tower/Floor.lean` (491)

KEEP AND TRIM. 57-120 are CURRENT; the rest is PERIPHERAL.
- **What the kept theory needs:**
  - `floor` (58): `Level`, `Combined/Stored`, `InvTower`, `Formula`, `Cut`.
  - `floor_holds_sect` (67), `fits_floor` (76), `floor_intro` (101), `floor_of_fits` (107), `Fits.iff_floor_eq` (111).
  - Helpers: 62, 80, 86, 96, 114.
- **Laws (131-276):** used only by the proof mode and the README. `floor_iff_exists` (237) and `floor_wand_converse_fails` (254) are cited at `no-step-index/README.md:807,2037`.
- **Proof mode (278-374):** used only by `Stored/StoredCodeFloor`, `Stored/TaskQueueFloor`, `Tokens/Submit`, `Tokens/TokenQueueSaved`, `Tokens/ClosuresSpec`.
- **Tests (376-487):** move.
- **Drop:**
  - `isInteriorOperator_floor` (139), LEGACY; with it goes the `Lattice` import (line 2).
  - `floor_emp` (144), `floor_pure` (147), `floor_true` (151), `floor_forall`, `floor_affinely`, `floor_intuitionistically`, `floor_wand`, `floor_imp`: used by nothing.
- `sect_proj_ord` (80) and `ord_sect_proj_of_ord_sect` (86) belong in `World`.
- `set_option synthInstance.checkSynthOrder false in` (307) is needed; keep it with a comment.
- The docstring (5-44) is long.

### `Model/Tower/FitsFix.lean` (108)

KEEP; CURRENT.
- **Used:** `fits_gfp_of` (78) and `fits_lfp_of` (87) by `Level/WeakestPre`; `fits_lfp` (100) by `Combined/Block`; `fits_sInf_apply` (48) by `Combined/Support`.
- `fits_gfp` (95) is used by nothing, but cited at `no-step-index/README.md:500` and `docs/no-step-index-review-guide.md:107`: keep it.
- **PERIPHERAL (corrected after the grep):** `fits_sInf` (37), `fits_sSup` (42), `fits_lattice_gfp` (62), `fits_lattice_lfp` (68). No code uses them. The docstring of `Model/Combined/Descent.lean:30-33,62-63` cites them as "`Fits r` is a complete sublattice", part of the note-3 descent, and so does `docs/stratified-higher-order-ghost-state.md:97-98`. They go with the decision on the descent library (question 3). If they are dropped, both docstrings must change.

### `Model/Ghost/Own.lean` (228)

KEEP AND TRIM; CURRENT.
- **Drop:**
  - `ownGhost` (141) and `fits_ownGhost` (215): LEGACY generality; `ownGhostIn` is the one used. Also fix `In.lean:13`, which names `ownGhost`.
  - `UpdV.weaken` (44).
  - `World.base_updateP` (114) and `UpdV.of_updateP` (41): LEGACY discrete route.
  - `World.base_ord_mono` (118).
  - `World.point_update` (94) and `ownAt_update` (186).
  - `ownBase_unit` (165): optional.
- **Move** `UpdV` to `Logic/Own`.
- The `open ORA (core pcore unit)` at 23-24 is redundant; the same holds in `In`, `Base`, `Named`, `Names`.
- **Copied proof:** `ownBase_updV` (154), `ownAt_updV` (179), `In.ownIn_updV` (160) and `Base.ownBaseIn_updV` (107).

### `Model/Ghost/In.lean` (241)

KEEP; CURRENT. Keep `ownIn_update` (172), the Iris rule. `GhostIn` is `∀ X, BaseIn (F X) (GF X)`, and the instances at 51-83 copy `Base.lean:52-84`. Unifying them is optional and saves about 35 lines.

### `Model/Ghost/Names.lean` (101), `Named.lean` (75)

MERGE with `Base.lean`'s `BNamed` section (169-221); CURRENT.
- `own_alloc` (42) is in `scripts/Axioms.lean:45`.
- The only theory user is `Saved`, a starred file of the frame; `Named` goes if `Saved` goes.
- Keep `own_update` (50) and `HasRank.own` (67).

### `Model/Ghost/Base.lean` (225)

KEEP AND TRIM. 1-167 are CURRENT: `BaseIn`/`ownBaseIn`, used by `Heap`, `Tokens`, `TokensAdequacy`; `ownBase_pair` (159), used by `HeapTower`.
- The `BNamed` section is PERIPHERAL: used only by the example `BaseNames`, but `ownBaseNamed_alloc` is in `scripts/Axioms.lean:46`. Your decision.
- **Drop** `ownBaseIn_updateP` (124), LEGACY. `ownBaseNamed_persistent` (208) is optional.

### `Model/Ghost/Labels.lean` (187)

KEEP AND TRIM; CURRENT.
- **Move** `decAt` and its lemmas (110-144) with `Examples/Model/Labels/Lookup.lean`, the only user. That includes `decAt_inl` and `decAt_inr`, which `Lookup` uses at lines 416, 422, 516 and 559.
- `Storable.fits` (106) is used by nothing; optional. Keep `dec_inl` (70).
- **Text:**
  - Line 5 calls the carrier "the propositions that fit".
  - `NoLabels` (156) and `noLabelDec` (160) mean "no names".
  - `LabelGS` (175) holds no ghost names.
- `stratified_pEmpty` (149) should be stated at `NoLabels`.
- `Model/Ghost/Labels.lean` and `Model/Labels/` share a name for different things.

## 2. Cross-cutting

1. **The 98 unused declarations of `Model/Tower`:**

   | Group | Count | What to do |
   |---|---|---|
   | Exercised by tests (26 of them instances) | about 30 | keep as the interface |
   | Test helpers | 2 | move with the tests |
   | `World` | 37 | drop |
   | `Rank` | 8 | drop |
   | `Fits` | 7 | drop 6 |
   | `FitsFix` | 3 | PERIPHERAL or cited |
   | Floor laws | about 11 | PERIPHERAL |

2. **LEGACY clusters:** see Summary item 2.
3. **Text.** Replace the note-1/note-2 citations with `docs/two-foundations.md`, `docs/stratified-higher-order-ghost-state.md` or `docs/consistent-knowledge.md`. No history words or lane names appear in scope.
4. **Tests in theory files.** About 375 lines.
5. **Universes and variable blocks are uniform.**
   - `Order` and `Logic` use `Type _`.
   - `Tower` and `Ghost` use `universe u v` (plus `w`) and one world block.
   - Abbreviations take explicit parameters (`World.lean:64`, `IProp.lean:16`, `Labels.lean:41`).
6. **Ghost files after the changes:** `Own`, `In`, `Base` (components), `Named` (merged), `Labels` (without `decAt`).
7. **Sizes:**

   | File | Lines now | Lines after |
   |---|---|---|
   | `Lattice` | 774 | about 540, or about 400 without the toolbox |
   | `World` | 571 | about 430 |
   | `HasRank` + `RankLe` | 585 | about 270 |
   | `Floor` | 491 | about 380, or about 100 |
   | `FitsFix` | 108 | 108, or about 75 without the descent forms |

## 3. Worth keeping beyond the bare theory

1. **Rank inference.**
   - Where: `HasRank.lean:53-205`, plus the atom instances in `Ghost/*` and `HasRank.floor`, `invP`, `savedProp`, `fupd`, `twp`.
   - What a user gains: `invP N P` instead of `Fits.exists fun v => (fits_pure _ _).sep ((fits_ownIn h _).sep …)`.
   - Users: `InvTower`, `Saved`, `Level`, `Cut`, `Heap`, `Tokens`, about 39 example files.
   - Size: about 150 lines, plus 200 of tests.
   - Verdict: **KEEP AND TIDY**.
2. **`RankLe`.**
   - Where: `RankLe.lean:36-67`.
   - What a user gains: no explicit `Rank.zero ≤ Rank.succ r` at `Encoded.call`, `read_call`, `moves_call`.
   - Users: 16 formula modules.
   - Size: about 35 lines.
   - Verdict: **KEEP AND TIDY**.
3. **`Fits` closure rules.**
   - Where: `Fits.lean`, about 120-330, and the `FitsFix` family forms.
   - What a user gains: an algebra's `fits` field and a decoder's `Stratified` are proved by composition.
   - Users: `Formula`, `Level`, `InvTower`, `Combined`, about 40 example files.
   - Verdict: **KEEP AS IT IS**.
4. **Floor proof mode.**
   - Where: `Floor.lean:278-374`, plus `FitsBelow`.
   - What a user gains: `imodintro`, `icases` and `iexists` under a floor, instead of `floor_intro` with a hand-made `Fits` proof of the context.
   - Users: 5 floor examples.
   - Verdict: **PERIPHERAL**.
5. **Floor laws.**
   - Where: `Floor.lean:131-276`.
   - Verdict: **PERIPHERAL**, together with #4.
6. **Components.**
   - Where: `GhostIn`/`GProd`/`ownIn` and `BaseIn`/`ownBaseIn`.
   - What a user gains: a library is written once and linked into any world.
   - Verdict: **KEEP AND TIDY** (unify the copies).
7. **Named ghost state.**
   - Where: `own`/`own_alloc`.
   - Verdict: **KEEP**. `ownBaseNamed` is **PERIPHERAL**.
8. **`LabelGS`.**
   - What it is: a decoder that carries its `Stratified` proof.
   - Users: `Invariants`, `Level`, `Combined/Stored`, `HeapLang`, 30 example modules.
   - Verdict: **KEEP**; consider renaming.
9. **`UpdV`.**
   - What a user gains: updates without discreteness.
   - Verdict: **KEEP AND TIDY**.
10. **The `Pred.*_holds` lemmas and soundness.** **KEEP AS IT IS.**
11. **`BIFix` entailment-form fixed points.** **KEEP AND TIDY.**
12. **Bundled maps in `Model/Order`.** None exist. **NOT WORTH KEEPING.**
13. **The tests.** **KEEP, MOVED** to one example file.

What each kind of user hits:
- **Syntax-layer user:** #2, #3, and `HasRank.fits` (`Formula/Invariants.lean:150`).
- **Ghost-state user:** #1, #6, #7, #8.

## 4. Questions for you

1. Keep the floor's proof mode and laws (about 245 lines)?
2. Move the tests to one example file, or drop them?
3. Keep the contract and descent toolbox: the `Lattice` parts (Galois anti-connections, closure operators, `set_*`, `Runs`, products, map form), the four `FitsFix` lattice forms, `Model/Contracts`, `Regimes/Strata`, `Combined/Descent` and their examples?
4. Drop the note-2 leftovers together with `no-step-index/README.md:1996-2004` and the comment citations?
5. Keep `ownBaseNamed`?
6. Rename `NoLabels`/`noLabelDec`, `LabelGS` and `Hlt`? Unify `GhostIn` with `BaseIn`?
7. Define `BIFix.lfp`/`gfp`/`Mono` as the `Lattice` versions?
8. If every kept example is at the ordinals, may `RankEq.max_nat`, `Rank.max_eq_nat_max` and `RankLe.nat_*` go? `instRankNat` stays.
