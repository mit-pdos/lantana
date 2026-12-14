I ran `git grep` on every declaration I had called "used by nothing", looking for uses outside docstrings and inside `example` blocks. Three corrections came out of it:
- `gwp_cut_mono` and `gwp_cut_univ` are used in `Examples/ProgramLogic/Basics/Nested.lean:255,277`.
- The instance `HasRank.pwp_iface` (with its helper `HasRank.fits_pwp_iface_max`) is reached by `inferInstance` in `Basics/Nested.lean:290` and in `Level/Compose.lean:108-112`.
- I now treat unused instances as interface rather than dead code. That applies to the proof-mode instances (`addModal_fupd_gwp`, `elimModal_bupd_gwp`, `elimModal_bupd_twp`, `addModal_fupd_twp`), `Iface.instTransLe`, and the `Reshape` instances.

Every other "used by nothing" was confirmed: its only textual occurrences are its definition and docstrings.

The classes are those of the second addition. PERIPHERAL is short for CURRENT BUT PERIPHERAL.

---

# Findings T4: the judgment (`ProgramLogic/Judgment/`, `Level/`, `Tokens/Table`, `Scoped/Instance`) and `HeapLang/`

**Scope and sources.**
- Lane T4, read-only, tree `/work/wt/lantana-no-step-index-theory` at `8a4f3bca`.
- Paths are relative to `no-step-index/NoStepIndex/` unless they start with `docs/` or `no-step-index/`.
- All 32 files were read in full.
- Usage comes from `usage.tsv` (column 11, user modules) and `graph.json`.
- I recomputed the users of each declaration for the current theory (`Knowledge/`, `Combined/`, `Formula/`, `Stored/`). I did the same for the current examples: `Formula/`, `Modules/`, `Foundations/`, `Knowledge/`, and `Library/TaskQueueKnown.lean`, which `Modules/Queue.lean:3` builds on.

**Conventions.** A *fact* is what the code or data says. A *judgment* is my recommendation, rated high, medium or low.

**Caveats on the usage data.**
- Macros and `elab`s (`hl_*`), scoped notations and simp lemmas used only inside a macro (`HeapLangSimp.*` through `hl_norm`) show as "used by nothing". I checked these by grep (§C.3).
- Instances reached only by `inferInstance` in an `example` cannot be found by name, so I judge families of instances as an interface.

---

## A. What the current design rests on

### A.1 History (fact, `git log --follow`)

Every file in scope entered between 2026-12-08 and 2026-12-11, that is, in the **first prototype**:

| Date | What entered |
|---|---|
| 12-08 | the judgment (`Core`, `WeakestPre`) |
| 12-10 | the composition layer (`Judgment/Compose`, `Level/Compose`) |
| 12-10 | the level layer (`Level/Level`: "InvGS fixes the decoder of the development; pwpAt b J X") |
| 12-10 | `Scoped` ("(wip)") |
| 12-11 | the split into `Iface`, `CallSpec`, `Call`, `Link`, `Implements` ("group E") |
| 12-11 | the token families (`Licence`, `Level/Licence`) |

The later rounds only moved files and rewrote comments. The one exception is `HeapLang/Adequacy.lean`, changed on 12-14 to add `heapLangProgramRank` for the formula language. So "first prototype" is not a verdict in itself; the verdicts below go by what the current design uses.

### A.2 What the current theory uses of the scope (fact)

| Current theory module | Declarations of the scope it uses |
|---|---|
| `Knowledge/Claims.lean` (42 declarations) | **Core:** `ProgramG`, `wpPre`, `wpPre_mono`, `fupd_wpPre`, `wpPre_mono_world(_post)`, `wpPre_bind`, `wpPre_pure_step`. **Closure:** `wpStep`, `wpStep_elim`, `wpClo`, `wpStep_monotone`, `wpClo_monotone`. **Iface:** `Iface`, `∪`, `≤`, `le_union_left`. **CallSpec:** `CallSpec`, `CallSpec.iface`. **Call:** `CallSpec.gwp_call_le` (Call.lean:41). **Licence:** `CallSpec.family` (Licence.lean:155). **Implements:** `CallSpec.Impl` (Implements.lean:38). **Link:** `linked`, `wpPre_linked` (Link.lean:82, 141). The last two (Implements, Link) are used only in `Claims.Consistent.impl` (Claims.lean:336-357), which nothing uses. **Judgment:** 15 rules: `gwp`, `pwp`, `noHyp`, `gwp_base`, `wpPre_gwp`, `iface_gwp`, `gwp_hyp_mono`, `wpPre_gwp_fold`, `fupd_gwp`, `gwp_bind_wand`, `gwp_strong_mono`, `gwp_mono`, `gwp_mask_mono`, `gwp_mono_iface`, `noHyp_eq_bot`. **World:** `pwp_bot_eq_gpaco`, `pwp_weaken`, `pwp_weaken_wand` |
| `Knowledge/ClaimsTotal.lean` | `ProgramG`, `twp` |
| `Knowledge/Positions.lean` | `wpPre`, `wpPre_mono(_world_post)`, `Iface`, `∅`, `le_refl`, `gwp`, `pwp`, `gwp_of_empty`, `pwp_mono`, `pwp_empty_fp`, `pwp_weaken` |
| `Knowledge/Replacement.lean` | `ProgramG`, `Iface`, `∅` |
| `Combined/Claims.lean` | `CallSpec`, `CallSpec.iface`, `composable_iface`, `Iface.composable_union`, `wpPre`, `pwp`; from Level/WeakestPre: `fits_wpPre`, `fits_twp_of`, `fits_pwp_of`, `fits_callSpec_iface`, `Iface.FitsAt` |
| `Combined/Stored.lean` (imported by nothing but the root) | `Iface.Composable`, `≤`, `pwp`, **`pwpAt`, `pwpAt_mono`** (Level/Level.lean:67, 89), `Iface.FitsAt`, `fits_pwp_iface` |
| `Stored/Judgment.lean` | from Closure: `wpStep`, `wpStep_mono`, `wpClo`, `wpStep_monotone`; `wpPre(_mono)`, `Iface.Composable`, `pwp`, `pwp_eq_gfp`, `twp` |
| `Formula/*` (7 files) | `ProgramG`, `Iface`, `∅`, `le_refl`, `noHyp`, `pwp`, `pwp_weaken`, `ProgramRank`, `Iface.FitsAt.empty`, and nothing else: **no `pwpAt`, no linking, no `Iface.Sub`** |

### A.3 What the current examples use (fact)

**Of the judgment:**
- `Iface` with `∅`, `∪`, `le_refl`, `le_union_left`, `composable_empty/union`, `notValue_empty/union`.
- `CallSpec.iface`, `composable_iface`, `notValue_iface`.
- The rules `gwp`, `pwp`, `gwp_value`, `gwp_wand`, `pwp_wand`, `pwp_mono`, `fupd_gwp`, `gwp_pure_step`, `gwp_base`, `gwp_of_pwp`, `pwp_of_bot`, `gwp_cofix_indexed`, `pwp_pcoind` (StoredTask), `pwp_value_inv`, `elimModal_fupd_gwp`, `elimModal_fupd_gwp_atomic`.
- The step functional: `wpPre`, `fupd_wpPre`, `wpPre_of_toVal_none`, `wpPre_pure_step_elim`, `PureExec.one_step`.
- `pwp_weaken`; `wptp` and `wptp_progress_steps` (CallbackFlat).
- `twp`, `twp_value`, `twp_wand`, `elimModal_fupd_twp(_atomic)` (KnotFactorial, StoredTaskTotal).
- `ProgramRank`, `Iface.FitsAt.empty`, `pwp_weaken_cut` (CallbackTower).

**Of HeapLang:**
- The instance and the closed theorems: `heapLangProgramG`, `heapLangProgramRank`, `pwp_adequacy_heap`, `twp_total_heap`.
- The laws `gwp_alloc/load/store/xchg` and `twp_alloc/load/store`.
- 30 `Reshape` instances, `pureExec_binop`, `pwp/gwp_bind_reshape`, `pwp/gwp_pure_reshape`, `pwp/gwp_rec_reshape`, `pwp_pure_reshape_coind`, `pwp_fork_hyp_reshape` (TaskQueueKnown), `twp_*_reshape`.
- `pwp_seq`, `gwp_seq`, `twp_seq`, and `HeapLangSimp.subst_var_eq/ne`, `subst_rec_ne`, `getD_eval_int`.
- The tactics `hl_norm`, `hl_pure`, `hl_pures`, `hl_rec`, `hl_rec_release`, `hl_bind`, `hl_value`, and `hl_pure_step` (in TaskQueueKnown).
- The notation `↦`.
- From Exec: `cellState`, `heapOf_cellState_self`, `heapOf_initHeap_one`. These serve the limit examples `PlainNotKnown` and `PlainNotKnownCall`, whose theorems are main theorems in `no-step-index/scripts/Axioms.lean:73-79`.

**They use none of:**
- `Iface.Sub` and its instances, or `CallSpec` `∅`/`∪`/`FirstOrder`/`PersFrame`.
- `Callable`, `linked`, `pwp_link*`, `Impl`, `Implements`, `Shift`, `KeepsNames`.
- `Iface.family`, `CallSpec.handle`, `gwp_of_instance`.
- `pwpAt` or anything else in `Level/Level.lean`, or `CallSpec.FitsAt`.
- `Level/Licence.lean`, `Tokens/Table.lean`, `Scoped/Instance.lean`, `HeapLang/TokensAdequacy.lean`, `HeapLang/Scoped.lean`.
- `pwpAt_adequacy_heap`, `pwpAt_adequacy_noLabels`, `hl_pures_to_closure`, `hl_closure_guard`.

**How the current design composes instead (fact):**
- Modules: "A contract is a structure of `Prop`. A module that needs one takes it as a hypothesis … a link is the application of the theorem to the proofs that an implementation gives" (`Examples/ProgramLogic/Modules/Contracts.lean:14-16`).
- Formula libraries are "proved once at an abstract signature and linked by instantiation" (`docs/no-step-index-review-guide.md:347-348`; `Formula/Client.lean`, `Formula/Link.lean`).
- A self-referential licence is closed by knowledge (`Claims.Consistent.pwp_close`, Claims.lean:275).
- Closed theorems use `pwp_adequacy_heap` (HeapLang/Adequacy.lean:75). The users are Cells:207, Client:224, ImportReader:221, Nested:115, NoSameRankImport:71, MailboxLink:36, MailboxLimit:66, QueueLink:75, CallbackTower:130, TwoLevels, StoredTask, KnotFactorial.

### A.4 The minimal judgment (judgment, high confidence on the file list)

These are the files and declarations without which the two foundations, their combination, the syntax layer and one HeapLang example with a closed adequacy theorem cannot be stated:

| File | What is needed | Why |
|---|---|---|
| `Judgment/Core.lean` | all | `ProgramG`, `wpPre` and its laws; the fixed-point laws used by adequacy |
| `Judgment/Iface.lean` | `Iface`, `∅`, `∪`, `≤` and its lattice lemmas, `MaskMono`, `NotValue`, `Composable` with instances for `∅`/`∪`, `context_comp`, `iface_mask_mono`, `iface_ctx_frame`, `iface_post_frame` | the judgment is against an interface, and the licence of a knowledge is one (`Claims.iface`, Claims.lean:145) |
| `Judgment/CallSpec.lean` | `CallSpec`, `mono_post`, `iface`, `iface_eq`, `iface_intro`, `notValue_iface`, `composable_iface`; plus `CallSpec.family`, `family_spec`, `family_intro` moved here from Licence.lean:152-173 | `Claims.runOne`, `Claims.runSpec` |
| `Judgment/Call.lean` | `gwp_call_le`, `gwp_call`, `pwp_call_le`, `pwp_call` (Call.lean:37-67) | `Claims.gwp_run` (Claims.lean:185) |
| `Judgment/Closure.lean` | all | `wpStep`, `wpClo`, `wpClo_wcompatible`; Claims and Stored use them |
| `Judgment/Judgment.lean` | `gwp`, `pwp`, the rules, coinduction, `pwp_eq_gfp`, `pwp_unfold`, `pwp_value_inv`, `pwp_empty_fp` | ★ |
| `Judgment/World.lean` | simulation (`gwp_sim`, `pwp_bot_eq_gpaco`), joint monotonicity (`gwp_mono_world`, `pwp_mono_world`, `gwp_mono_domain`), `pwp_weaken`, `pwp_weaken_wand` | Claims, Positions, Formula/Import, Level/WeakestPre |
| `Judgment/Adequacy.lean` | `wptp`, `wptp_steps`, `wptp_progress_steps`, `wptp_postconditions` | `pwp_adequacy` |
| `Judgment/Total/Judgment.lean` | `twp` and the rules that are used | `ClaimsTotal` → `Combined/Claims` (`fits_twp_of`); `Stored/Judgment` |
| `Level/WeakestPre.lean` | `fits_*`, `Iface.FitsAt`, `ProgramRank`; plus `pwp_weaken_cut` moved here from Level/Compose.lean:129 | `Combined/Claims`, `Formula/Formula`, `CallbackTower` |
| `Level/Adequacy.lean` | `pwp_adequacy` (and `twp_total` for termination) | `pwp_adequacy_heap` |
| `HeapLang/Basic.lean` | all | the instance |
| `HeapLang/Laws.lean` | the `wpPre_fp_*` laws and `gwp_*` | a program needs its heap laws |
| `HeapLang/Adequacy.lean` | `heapLangProgramRank`, `pwp_adequacy_heap` | the closed theorem; the rank instance the formula language asks for |

`Reshape`, `Tactics`, HeapLang's `Total` and `Total/Adequacy` are not needed to *state* the theory; they are what makes the examples provable (§D). `Exec` is needed only by the limit examples.

**Dependences to cut** (fact and judgment):

1. **Claims imports two linking files for three declarations.** `Knowledge/Claims.lean:1,4` imports `Judgment/Implements` and `Judgment/Licence`.
   - `CallSpec.family` should move to CallSpec.lean.
   - `CallSpec.Impl` and `wpPre_linked` are used only by `Claims.Consistent.impl` (Claims.lean:328-357). Nothing uses that theorem, and both its docstring and Claims.lean:45-48 present it as "the bridge to linking".
   - Dropping `Consistent.impl` (Knowledge lane) cuts the dependence. `CallSpec.gwp_call_le` stays in Call.lean.
2. **`Combined/Stored.lean` uses `pwpAt` and `pwpAt_mono`.** By definition `pwpAt b J X` is `pwp (cut b) (dec LabelGS.interp) J X` (Level/Level.lean:67-69). Combined/Stored can say that directly, or be dropped: nothing imports it (Combined lane).
3. **`HeapLang/Adequacy.lean:2` imports `Level/Level` only for the `pwpAt` wrappers** (lines 95-124). `pwp_adequacy_heap` needs only `Level/Adequacy`.
4. **`Judgment/Judgment.lean` imports `Total/Judgment` only for `twp_gwp`** (Judgment.lean:582-588). Its users are `twp_adequacy` (Level/Adequacy.lean:208, used by nothing) and three old examples. Moving `twp_gwp` to the total side (`Total/Adequacy.lean` or `Level/Adequacy.lean`) makes the partial judgment independent of the total one. Low priority.
5. **The declaration-free hub `Judgment/WeakestPre.lean` imports all nine files**, Link, Implements and Licence (via Call/Link) included. `Level/WeakestPre.lean`, `Judgment/Adequacy.lean`, `Scoped/Instance.lean` and `HeapLang/HeapLang.lean` import it. Each needs only `Judgment.lean` or `World.lean` (+ `CallSpec`); re-point them.

---

## B. Per-file reports

The line counts are of the whole file. "≈ N lines" for a drop list is the sum of declaration spans from `usage.tsv`; docstrings are excluded, so the real saving is larger.

### B.1 `ProgramLogic/Judgment/`

#### `Judgment/Core.lean` (419)
1. **Role:** shared base (neither foundation). It defines `ProgramG` (42) and `wpPre` (61) with its laws, the fixed-point laws used by adequacy (268-352), and the pre-fixed-point laws used by HeapLang (360-417).
2. **Verdict: KEEP, CURRENT** (high). Every declaration is used. `wpPre_pure_step_elim` (235) and `PureExec.one_step` (254) are used only by examples, both current (`PlainNotKnownCall`, and 13 Formula/Modules files).
3. **Drop:** none.
4. **Text:** the docstring cites `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md` §5 and `docs/positive-recursion-and-wp-inside-invariants.md` §1, §6 (Core.lean:11-12). Both exist but date from 2026-12-07, before the prototype (an earlier design). Cite `docs/two-foundations.md` instead, or drop the citation.

#### `Judgment/Iface.lean` (316)
1. **Role:** shared base: interfaces, their lattice, and the classes the judgment needs.
2. **Verdict: KEEP AND TRIM.**
   - The core is **CURRENT**.
   - Containment by instance search and persistent framing are **LEGACY**: they belong to the first prototype's linking and calls. In the current design explicit `≤` proofs replace them, for instance `Iface.le_union_left` in `Claims.gwp_run`.
3. **Drop** (≈ 60 lines and an example):
   - `Iface.instCoeFun…` (46), `empty_apply` (65), `le_def` (79): used by nothing.
   - `Iface.const` (60): used only by `gwp_iff_pwp_const` (World.lean:299), which is itself unused.
   - `union_apply` (70; Implements only) and `union_mono` (163; Licence only): they go with those files.
   - LEGACY with linking: `PersFrame` (83) with `persFrame_empty` (95) and `persFrame_union` (99).
   - LEGACY with linking: `Iface.Sub` (167) with `Sub.refl/left/right/union/ofEmpty` (178-194) and the `example` (200). These are used by `pwp_call_sub`, `pwp_sub_iface`, Level/Level, Licence and 105 old example uses, and have no current use. Keep them only if the owner keeps linking.
4. **Text:** the docstring lists `PersFrame` and `Sub`; shorten it after the trim.
5. **Keep:**
   - the lattice: `Iface`, `∅`, `∪`, `≤`, `le_refl/trans`, `empty_le`, `le_union_left/right`, `union_le`;
   - `instTransLe` (an instance, which may serve `calc`; judge it as interface);
   - `MaskMono` with its instances (`Composable` extends it);
   - `context_comp` (217; used by Reshape and CallSpec);
   - `NotValue` with `notValue_empty/union` (current limit examples);
   - `Composable` with its instances, `iface_mask_mono`, `iface_ctx_frame`, `iface_post_frame`.

#### `Judgment/CallSpec.lean` (291)
1. **Role:** shared base; the proof-carrying form of an interface (§D.1).
2. **Verdict: KEEP AND TRIM.**
   - The core is **CURRENT**: the licence of a knowledge is a call specification (`Claims.runOne`, Claims.lean:100).
   - The algebra of call specifications is **LEGACY**.
3. **Drop** (≈ 106 lines and an example):
   - The `∅`/`∪` algebra: `instEmptyCollection` (147), `instUnion` (155), `empty_spec` (170, unused), `union_spec` (174, unused), `iface_empty`, `iface_union`, `iface_empty_le`, `iface_union_le`, `union_iface_le`, `iface_le_union_left` (201, unused), `iface_le_union_right`, `iface_le_of_spec`, `sub_iface_union`, `iface_union_sub` (223, unused).
     - Their users are Call's union lemmas, Implements, Level/Compose and the Static/Compose examples.
     - The current design never joins two call specifications; it joins interfaces: `(A.runSpec G).iface ∪ J`.
   - `FirstOrder` (229) with `firstOrder_empty` (235, unused) and `firstOrder_union`.
   - `PersFrame` (243) with `persFrame_empty` (253, unused), `persFrame_union`, `persFrame_of_firstOrder` (262) and `persFrame_iface` (268).
   - The `example` (280).
   - These are used by Implements (`Shift.of_firstOrder`), Licence and the Static examples only.
4. **Receives** `CallSpec.family`, `family_spec` and `family_intro` from Licence.lean:152-173.
5. **Text:** `persFrame_of_firstOrder` adds `[BIAffine PROP]` locally (262); it goes with the drop.
6. **Keep:** `CallSpec` (33), `mono_post`, `iface`, `iface_eq`, `notValue_iface`, `composable_iface`, `iface_intro`.

#### `Judgment/Closure.lean` (430)
1. **Role:** shared base: one step and the up-to closure, `wpClo_wcompatible` (422).
2. **Verdict: KEEP, CURRENT** (high). All declarations are used; Claims and Stored use `wpStep`, `wpClo` and the `*_monotone` lemmas.

#### `Judgment/Judgment.lean` (813) ★
1. **Role:** shared base; the judgment itself.
2. **Verdict: KEEP AND TRIM, CURRENT** (high).
3. **Drop candidates:**
   - **LEGACY or redundant:**
     - `gwp_coind` (438): the proof-mode form of `gwp_cofix_indexed`, 35 lines, used by nothing. Users apply `gwp_cofix_indexed`.
     - `gwp_eq_gpaco` (78): an unused unfolding lemma.
     - `pwp_coind_bot_strong` (534): used only by `Scoped/LockScoped.lean:1002`.
     - `pwp_idem` (567): used only by `Kernel/Preempt` and `TaskQueueClient`.
   - **Unused standard rules, PERIPHERAL** (the owner decides between a complete rule set and only what is used, Q4): `gwp_bind_strong` (207), `gwp_frame_left/right` (263, 274), `gwp_lift_atomic_step` (295), `gwp_pure_exec` (351), `pwp_bind` (642). Together ≈ 70 lines.
   - **Keep** the proof-mode instances `addModal_fupd_gwp` (392) and `elimModal_bupd_gwp` (386) as interface: they are instances, and a use by inference inside an example cannot be seen by name.
   - **Move** `twp_gwp` (582-588) to the total side (§A.4 item 4).
4. **Text:** the section "The weakest precondition with a coinduction hypothesis" (595-607) is a good user-facing summary of which rule to use.
5. **Structure:** coinduction has ten entry points: `gwp_cofix`, `gwp_cofix_indexed`, `gwp_coind`, `gwp_coind_step`, `gwp_acc`, `pwp_coind`, `pwp_coind_bot`, `pwp_coind_bot_strong`, `pwp_acc`, `pwp_pcoind`. Keep:
   - `gwp_cofix` (★ in two-foundations §6);
   - `gwp_cofix_indexed` (current examples);
   - `gwp_acc` and `pwp_acc` (used inside the file);
   - `pwp_coind` and `pwp_coind_bot` (used by `twp_gwp` and Scoped);
   - `pwp_pcoind` (the readable form; StoredTask and 28 older examples).

#### `Judgment/World.lean` (382)
1. **Role:** shared base; simulation and monotonicity in the world.
2. **Verdict: KEEP AND TRIM, CURRENT** (high for the core, medium for `pwp_bot_sim`).
3. **Drop** (≈ 163 lines):
   - Used by nothing (confirmed by grep): `pwp_lift_domain` (165), `gwp_iff_pwp_const` (299), `pwp_sub` (350), `pwp_weaken_hyp` (361), `gwp_congr_dec` (370).
   - LEGACY with linking:
     - `frame_galois` (189), `wpPre_sep_persistent` (197), `wpClo_sep_persistent` (229): used by Link and inside `gwp_mono_iface_pers`.
     - `gwp_mono_iface_pers` (260): used only by Licence:255.
     - `pwp_sub_iface` (356): built on `Iface.Sub`; old examples only.
     - `pwp_bot_sim` (88): used only by Link:172, 347. Keep it if the simulation theorem is wanted as a statement of its own.
4. **Text:** "(note 1, §5)" (World.lean:165) cites a note that is not identified. The docstring (World.lean:7-22) lists the dropped names.
5. **Structure:** two sections are both named `world` (107, 333).

#### `Judgment/Call.lean` (186)
1. **Role:** the rule of a call, which the licence uses (`Claims.gwp_run`).
2. **Verdict: KEEP AND TRIM.** The rule of a call (37-67) is **CURRENT**; the rest is **LEGACY**.
3. **Drop** (≈ 49 lines, an example and part of the docstring):
   - `gwp_iface_empty` (82, unused) and `gwp_iface_union` (89, used by Implements).
   - `pwp_call_sub` (96): built on `Iface.Sub`; 14 old example files.
   - The `example` (105).
   - `Callable` (141) with `of_le`, `of_sub`, `of_closed`, `mono`, `union` (151-178): "a library built on another" by interface or handle. Only the first-prototype libraries Library/Lock, WithLock, TaskQueue and ModifyOnWithLock use it.
4. **Text:** the docstring of `Callable` cites example files (Call.lean:125-133).
5. **Imports:** `World`, though it needs only `Judgment` and `CallSpec`.

#### `Judgment/Link.lean` (453)
1. **Role:** linking (`pwp_link`, 338): a client plus an implementation gives a judgment against the residual interface.
2. **Verdict: DROP, LEGACY** (medium-high).
   - It is the first prototype's modular linking (12-10/12-11).
   - The current design links by applying theorems to `Prop` contracts (Modules) and closes self-reference by knowledge (Claims).
   - Nothing current uses it except `linked` and `wpPre_linked` in the unused `Claims.Consistent.impl`.
   - `pwp_link_frame` (156-200) is used by nothing at all.
   - If dropped, its dependents are Implements and Licence (both dropped), `Claims.Consistent.impl`, `Level/Level`, and the old examples (Library, Static, Compose, Kernel/Store, Tokens).
   - Owner question Q1: two-foundations.md:513 and 563-564 still list "interfaces and linking (`pwp_link`)".
3. **If kept instead** (PERIPHERAL): drop `pwp_link_frame`, `linked_intro_ctx` and `pwp_link_mask_union`.
4. **Text:** the docstring cites `CallSpec.pwp_link_residual_names_le`, which exists (Implements.lean:378).

#### `Judgment/Implements.lean` (411)
1. **Role:** the algebra of implementations (`Impl`, `Implements`, `Shift`, `KeepsNames`).
2. **Verdict: DROP, LEGACY** (medium-high), for the same reasons as Link.
   - Nothing current uses it except `CallSpec.Impl` in `Claims.Consistent.impl`.
   - Unused even by examples (confirmed by grep: only docstrings mention them):
     - `Implements.empty` (91), `Impl.union` (195), `Impl.congr_client` (201), `Impl.of_shift` (226);
     - `Shift.of_firstOrder/union/congr_client` (233-244);
     - the private `handOver` and its `example` (252-290);
     - `Iface.keepsNames_empty/no_names/union` (338-349), `CallSpec.keepsNames_iface` (369).
3. **If kept** (PERIPHERAL):
   - Keep `Impl`, `Implements`, `union_shared`, `mono`, `of_closed`, `pwp_link_implements(_of_subset)`, `pwp_link_residual`, `pwp_link_union`.
   - Drop `Shift`, `KeepsNames` and the unused list above.
4. **Text:** the docstring of `Shift` says itself "No library or example of the development links through a shift" (Implements.lean:213). It is an experiment kept together with its own test.

#### `Judgment/Licence.lean` (469)
1. **Role:** families over tokens: `Iface.family`, `CallSpec.family`, handles, `Implements.family`.
2. **Verdict: MERGE, then DROP.**
   - `CallSpec.family`, `family_spec` and `family_intro` (152-173, about 22 lines) are **CURRENT**: they are the licence of a knowledge (`Claims.runSpec`, Claims.lean:123). Move them to CallSpec.lean.
   - Everything else is **LEGACY**: token families for run-time instances, from the first prototype (12-11). The consumers are Tokens/Table, Level/Licence and the Static, Tokens and Kernel/Store examples.
   - Used by nothing at all: `Iface.family_apply` (81), `family_le` (91), `Iface.persFrame_family` (97), `notValue_family` (122), `composable_family` (129), `iface_family_le` (204), `persistent_handle` (322), `pwp_call_handle` (357), `Shift.family` (423), `Iface.keepsNames_family` (460).
3. **Text:**
   - The file's title, "The licence of a knowledge" (Licence.lean:3), describes the token families, while the licence in the current design is `Claims.runSpec`.
   - "It replaces an interface that mentions a run-time handle … by a static one" (10-11) is a sentence about history.
   - It cites the Static, Tokens and Kernel examples (50-51, 238).
   - "Licence" is not in the glossary (§7), although Claims.lean:23 uses it as a term.

#### `Judgment/Compose.lean` (150, no declarations)
1. **Role:** a docstring hub, "the overview of composition" (linking, implementations, callable).
2. **Verdict: DROP, LEGACY** (high, given that Link and Implements go). Its only importer is `Level/Compose`.
3. **Text:** it cites old examples (Compose.lean:25 `Kernel/Store.lean`, and 120 `Compose/TaskQueueWithLock.lean`).

#### `Judgment/WeakestPre.lean` (170, no declarations, imports 9 files)
1. **Role:** a docstring hub ("the overview of the judgment") and an import aggregator.
2. **Verdict: MERGE.** The text is CURRENT, but this is the wrong entry point (high).
   - It makes every importer (HeapLang/HeapLang, Level/WeakestPre, Judgment/Adequacy, Scoped/Instance, Kernel/Machine) depend on Link, Implements and Licence.
   - Move the overview (sections Interfaces 25, Closure 46, Coinduction 67, Simulation 83, Closed weakest precondition 144) into the module docstring of `Judgment.lean` or into `docs/`.
   - Drop the section "## Linking" (107-143) and re-point the importers.
3. **Text:** it cites `gwp_rec_reshape` and `gwp_bind_reshape` (HeapLang, downstream) and `fits_pwp_bot` (Level, downstream).

#### `Judgment/Adequacy.lean` (208)
1. **Role:** shared base; adequacy inside the logic, for thread pools.
2. **Verdict: KEEP AND TRIM, CURRENT** (high).
3. **Drop:** `wptp_erasedSteps` (108) and `wptp_result` (159), used by nothing (confirmed by grep; ≈ 23 lines).
4. **Structure:** import `Judgment.lean` instead of the hub. The indentation at 200-201 is odd (`imod … $$ Hwp`, then `    with HΦ`).

#### `Judgment/Total/Judgment.lean` (343)
1. **Role:** total correctness, `twp = lfp (wpPre S d)`.
2. **Verdict: KEEP AND TRIM, PERIPHERAL** (high that it stays).
   - Users: `ClaimsTotal` → `Combined/Claims` (`fits_tvalid`), `Stored/Judgment`, KnotFactorial, StoredTaskTotal.
   - two-foundations.md §6:590 says "termination with the total judgment". §5:499-500 ("Partial correctness only") concerns the formula language.
3. **Unused** (≈ 70 lines; trimming is optional, owner): `twp_value_inv` (85), `twp_step_inv` (98), `twp_lift_step` (106), `twp_lift_atomic_step` (114), `twp_lift_pure_det_step` (122), `twp_pure_step` (129), `twp_pure_exec` (134), `twp_fupd` (240), `twp_frame_left/right` (260, 271), `twp_lift_domain` (335). Keep the proof-mode instances `elimModal_bupd_twp` (153) and `addModal_fupd_twp` (166) as interface.
4. **Text:** "the 'theorem of reuse under extension' that note 1, §5 asks of a program logic" (Total/Judgment.lean:13) cites an unidentified earlier note.

#### `Judgment/Total/Adequacy.lean` (255)
1. **Role:** total adequacy inside the logic (`twptp`).
2. **Verdict: KEEP, PERIPHERAL**, together with the total judgment. Only `Level/Adequacy.twp_total` uses it, for `twp_total_heap`. All its declarations are used.
3. **Other:** `step_append_inv` (36) copies Iris-Lean's private `twptp.step_append_inv`, as its comment says; acceptable.

### B.2 `ProgramLogic/Level/`

#### `Level/WeakestPre.lean` (312)
1. **Role:** ranks; what fits at a cut, `Iface.FitsAt`, `ProgramRank`, and rank inference for a weakest precondition.
2. **Verdict: KEEP AND TRIM, CURRENT** (high). Combined/Claims and Formula rest on it.
3. **Drop** (≈ 35 lines):
   - `twp_cut_mono/univ` (63, 67) and `fits_twp` (115): used by nothing (confirmed by grep).
   - `HasRank.fits_twp_max` (288) with the instance `HasRank.twp` (299). No `example` in the package states `HasRank (twp …)`; owner's call (low).
   - Receives `pwp_weaken_cut` from Level/Compose.lean:129.
4. **Keep, corrected after grep:**
   - `gwp_cut_mono/univ` (55, 59): used in `Examples/ProgramLogic/Basics/Nested.lean:255,277`; PERIPHERAL.
   - `HasRank.pwp_iface` (275) with `HasRank.fits_pwp_iface_max` (261): rank inference for a stored `pwp`, reached by `inferInstance` in `Basics/Nested.lean:290` and in `Level/Compose.lean:108-112`. It is consistent with "a rank stores any proposition that fits at it, natively" (two-foundations §6:597); a usability development (§D.11).
   - `Iface.FitsAt.union` (212): used only by old examples, but it is the `∪` instance of a class the theory uses (5 lines).
5. **Text:** review guide line 285 gives `fits_pwp_bot` as the headline of this file, but only `Kernel/Store` uses it (besides uses inside the file).
6. **Imports:** the hub `Judgment/WeakestPre`, though it needs only `World` and `CallSpec`.

#### `Level/Compose.lean` (146)
1. **Role:** "rules of composition at cuts": `CallSpec.FitsAt`, `pwp_weaken_cut(_dec)`.
2. **Verdict: MERGE, then DROP.**
   - `pwp_weaken_cut` (127-131) is **CURRENT** (CallbackTower); move it to Level/WeakestPre.
   - The rest is **LEGACY**:
     - `CallSpec.FitsAt` (63) with `.empty` (74, unused) and `.union`;
     - `Iface.FitsAt.callSpec_iface` (84);
     - the two `example`s (90, 108);
     - `pwp_weaken_cut_dec` (135; built on the `LabelGS` decoder; Compose examples only).
   - The example at 108 also tests `HasRank.pwp_iface`; `Basics/Nested.lean:290` keeps a test of that instance.
3. **Text:** the docstring cites `Examples/ProgramLogic/Kernel/Store.lean` (`composable_storeIface`, `fits_storeIface`, Compose.lean:21). The file imports the hub `Judgment/Compose`.

#### `Level/Adequacy.lean` (218)
1. **Role:** ranks; adequacy in the model (`pwp_adequacy` 133, `twp_total` 197), from `fupd_soundness_mask` (Model/InvTower/Registry).
2. **Verdict: KEEP AND TRIM, CURRENT** (high).
3. **Drop:** `twp_adequacy` (206): used by nothing, and the only consumer of `twp_gwp`.
4. **Keep:** `pwp_invariance` (90; SlotContract, ContinuationInvariant, SameInvariantWP; its fate follows those examples) and `pwp_invariance_result` (used inside the file).
5. **Name:** the file is general over any decoder. "Level" is the directory of the ranks side, which is fine.

#### `Level/Level.lean` (245) ★ in two-foundations §6
1. **Role:** `pwpAt b J X = pwp (cut b) (dec LabelGS.interp) J X` (67), `ImplementsAt`, linking at a level, `pwpAt_adequacy(_init)`, `pwpAt_floor`.
2. **Verdict: DROP, LEGACY** (medium-high).
   - It is the first prototype's "level layer" (12-10: "InvGS fixes the decoder of the development").
   - The formula language's `Level` supersedes it: `Level.wp` and `Level.plainWp`, with specifications at `pwp L.domain (L.claims.dec L.known) ∅ ⊥` (Formula/Formula.lean:316). So does `Claims.AtLevel`.
   - By grep, `LabelGS` occurs in no current theory file or example except Combined/Stored.
   - Used by nothing at all (confirmed by grep): `pwpAt_sub` (95), **`pwpAt_adequacy` (201)**, `pwpAt_floor` (228).
   - Dependents: Combined/Stored (§A.4 item 2), the HeapLang/Adequacy wrappers, HeapLang/TokensAdequacy (`pwpAt_adequacy_init`), and old examples (Library, Stored, Tokens).
3. **Text outside the file, which must change with it:** two-foundations.md:550 says "`pwpAt_adequacy`: what a closed theorem says", and review guide 66-67 and 288 say the same. But `pwpAt_adequacy` is used by nothing, and every current closed theorem uses `pwp_adequacy_heap`.
4. **Text inside the file:** the docstring says "the tactics of `HeapLang/HeapLang.lean`" (Level.lean:42); the tactics are in `HeapLang/Tactics.lean`.

#### `Level/Licence.lean` (62)
1. **Role:** `CallSpec.FitsAt.family` (36) and its instance (42).
2. **Verdict: DROP, LEGACY** (high). The only consumer is the example `Tokens/ClosuresSpec`.

### B.3 `ProgramLogic/Tokens/Table.lean` (63)
1. **Role:** `CallSpec.Implements.invFam` (48): a table of tokens implements its licence.
2. **Verdict: DROP, LEGACY** (high). It is built on `Implements.family` (Licence), and the only consumer is `Static/TaskQueueStatic`. The docstring cites three example files (Table.lean:22-25).

### B.4 `ProgramLogic/Scoped/Instance.lean` (249)
1. **Role:** the judgment over monotone predicates over scopes (`programGMonPred`).
2. **Verdict: DROP, PERIPHERAL** (the owner decides).
   - two-foundations §6:594-596 names scopes as a separate library for run-time instances.
   - Its only consumer is `Scoped/LockScoped`, via `HeapLang/Scoped`.
   - Unused even there: `liftsProgramG_monPred` (58, an instance) and `monPred_at_pwp_closed` (195).
   - The commit that created it says "(wip)" (12-10).
   - If the owner keeps scopes, keep the file as it is.

### B.5 `HeapLang/`

#### `HeapLang/Basic.lean` (71)
**Verdict: KEEP, CURRENT** (the instance): `heapOf`, `heapLangProgramG` (46), `stateInterp_eq`, and the notations (62-67). The notations' "used by nothing" is a counting artifact: `open HeapLangNotation` appears in 76 example files, and `↦` in 16 Formula/Modules files.

#### `HeapLang/Laws.lean` (465)
- **Verdict: KEEP, CURRENT.** The laws are proved for any pre-fixed point (`wpPre_fp_load/store/alloc/fork/free/xchg/faa/cmpXchg_fail/cmpXchg_suc`, 61-350), then instantiated for `gwp` (371-428) and, in Total.lean, for `twp`.
- **Unused:** `gwp_free` (389), `gwp_faa` (401), `gwp_cmpXchg_fail/suc` (408, 415). They are PERIPHERAL; keep them for the completeness of the instance (medium: an instance without CAS laws looks incomplete; they cost about 25 lines).
- `gwp_fork_ctx` (428) is used by `pwp_fork_hyp_reshape`.
- **Text:** the docstring of `gwp_fork_ctx` (431) speaks of "the linked family (`linked_intro`)"; rewrite it if Link goes.
- **Other:** the nine `wpPre_fp_*` proofs repeat one pattern (about 30 lines each) after `wpPre_fp_lift_atomic_base_step` (42); acceptable.

#### `HeapLang/Reshape.lean` (309)
- **Verdict: KEEP, CURRENT** (high). It is the interface by which evaluation contexts are found:
  - `Reshape` (41), with 28 congruence instances and 20 base instances;
  - `pwp/gwp_bind_reshape`, `pwp/gwp_pure_reshape`, `pwp/gwp_rec_reshape`, `pwp_pure_reshape_coind`, `pwp_rec_reshape_coind`, `pwp_fork_hyp_reshape`.
- **Unused instances:** 19 instances show as unused (unOp, injL, allocNL, free, xchgL, cmpXchg*, faa*, resolve*, and the base instances for var, unop, free, cmpXchg, faa, newProph, resolve). Judge this family as interface and keep it: it makes the coverage of HeapLang complete, at 1-3 lines each.
- **Other:** `set_option synthInstance.checkSynthOrder false in` (174) on `pureExec_binop` is needed because of the instance's argument order; keep it, with a comment.
- **Text:** the docstring cites `StoredCodeFloor.sumTo_spec` (an old example) and the downstream `twp_pure_reshape` and `gwp_seq`.

#### `HeapLang/Exec.lean` (73)
- **Verdict: KEEP AND TRIM.** CURRENT for the limit examples, PERIPHERAL for the rest.
- Its docstring says it is "for the examples … they are not program logic" (Exec.lean:5-8).
- **Current users:** `cellState`, `heapOf_cellState_self`, `heapOf_initHeap_one_self` (PlainNotKnown, PlainNotKnownCall: main theorems).
- `erasedSteps_of_baseStep` (35), `not_notStuck_app_lit` (42) and `erasedStep(s)_…_reshape` (54, 65) serve only SlotContract, SameInvariantWP, InvNotCovariant and ContinuationInvariant; keep or drop them with those examples.
- The file could also MOVE to `Examples/ProgramLogic/` as a helper (owner, low priority).

#### `HeapLang/Total.lean` (123)
- **Verdict: KEEP, PERIPHERAL**, together with the total judgment. The tactics try the `twp_*` forms, so `Tactics.lean` imports this file.
- **Unused:** `twp_free/xchg/cmpXchg_fail/cmpXchg_suc/fork` (47-79), kept for completeness as for `gwp_*`.
- **Other:** `twp_seq` (111) repeats the proof of `gwp_seq` (Tactics.lean:220).

#### `HeapLang/Tactics.lean` (241)
- **Verdict: KEEP AND TRIM, CURRENT** (high). It is the proof mode of HeapLang (§D.8).
- **Drop:** `hl_pures_to_closure` (191) and `hl_closure_guard` (173-186). They are used only by five `Examples/ProgramLogic/Tokens/` files and cite `Closures.pwp_fn_create` (an example); LEGACY with the Tokens examples (about 25 lines).
- **Keep:** `hl_strict` (126), which every macro uses internally.
- **Other:** a blank line is missing before `/-! ## Sequencing` (206).

#### `HeapLang/HeapLang.lean` (49, no declarations)
- **Verdict: KEEP AND TRIM, CURRENT**, as "import this for HeapLang".
- Re-point its first import from the hub `Judgment/WeakestPre` to `Judgment/Judgment` (+ `World`).
- **Text:** its title is "HeapLang in the later-free program logic"; it cites `inv_acc` in `Model/Inv/Invariants.lean`.

#### `HeapLang/Adequacy.lean` (128)
- **Verdict: KEEP AND TRIM, CURRENT** (high).
- **Keep:**
  - `heapLangProgramRank` (57): 12 Formula files and Modules/Queue.
  - `pwp_adequacy_heap` (75): the closed theorem of every current example.
  - `twp_total_heap` (87): PERIPHERAL (KnotFactorial, StoredTaskTotal).
- **Drop, LEGACY:**
  - the `example` (49): `LabelGS` at `NoLabels`;
  - `pwpAt_adequacy_heap` (99): two old examples;
  - `pwpAt_adequacy_noLabels` (115): 12 old example files (OrdinalHeap, Library, Compose, Scoped, Stored);
  - the "No names" paragraph (24-29).
- Then import `Level/Adequacy` instead of `Level/Level` (about 35 lines saved).

#### `HeapLang/TokensAdequacy.lean` (105)
**Verdict: DROP, LEGACY** (high). It states `pwpAt` adequacy with token registries; its only consumers are Static/LockHandle, TaskQueueLockStatic, TaskQueueCompose and TaskQueueStaticClient.

#### `HeapLang/Scoped.lean` (28)
**Verdict: DROP, PERIPHERAL**, together with `Scoped/Instance.lean`; only `LockScoped` uses it.

### B.6 Counts

| Verdict | Files | Lines now |
|---|---|---|
| KEEP | 7: Core, Closure, Total/Adequacy, HeapLang Basic, Laws, Reshape, Total | 1,872 |
| KEEP AND TRIM | 13: Iface, CallSpec, Call, Judgment, World, Adequacy, Total/Judgment, Level/WeakestPre, Level/Adequacy, HeapLang Tactics, Exec, HeapLang, Adequacy | 3,560 |
| MERGE (a few declarations move, the file goes) | 3: Licence, Judgment/WeakestPre, Level/Compose | 785 |
| DROP | 9: Link, Implements, Judgment/Compose, Level/Level, Level/Licence, Tokens/Table, Scoped/Instance, HeapLang/TokensAdequacy, HeapLang/Scoped | 1,766 |

**Estimate after the cleanup** (scope total 8,183 lines):
- Drop: 1,766 lines.
- Merge: about 700 lines go and about 60 move.
- Trims: about 750 lines. Per file: Iface ~75, CallSpec ~120, Call ~110, Judgment ~85, World ~170, Adequacy 23, Total/Judgment ~70 if the owner trims it, Level/WeakestPre ~35, Level/Adequacy ~10, Tactics ~25, Exec ~35, HeapLang/Adequacy ~35.
- Total: **about 3,200 lines removed and 5,000 kept** (±10%).

**Classes:**
- CURRENT: 20 files, most of them trimmed.
- PERIPHERAL: 5 files (Total/Judgment, Total/Adequacy, HeapLang/Total, Scoped/Instance, HeapLang/Scoped).
- LEGACY:
  - whole files: Link, Implements, Compose, Level/Level, Level/Licence, Tokens/Table, TokensAdequacy;
  - remainders of merged files: Licence beyond `family`, the WeakestPre hub's linking section, Level/Compose beyond `pwp_weaken_cut`.

---

## C. Answers to the questions of the task

### C.1 Interfaces, linking, call specs: theory or library?

- **Theory in the current design:** `Iface` (the parameter `J` of the judgment), `CallSpec` (one structure and `iface`), the rule of a call, and `CallSpec.family`.
  - The licence of a knowledge is `(A.runSpec G).iface ∪ J` (Claims.lean:145).
  - The guard and closing argument (§3) is stated against it (`Consistent.wpStep_iface`, Claims.lean:235). Without interfaces the knowledge foundation could not be stated as it is.
- **Not theory:** the linking layer. That covers `Link`, `Implements`, Call's `Callable`, `Iface.Sub`, the call-spec algebra, `Licence` beyond `family`, `Level/Compose` beyond `pwp_weaken_cut`, Level/Level's `pwpAt_link*`, and `Tokens/Table`.
  - Neither the theory nor any current example uses it. It is the first prototype's composition layer, replaced by `Prop` contracts (Modules) and by closing through knowledge.
  - It is not essential; it is a library, and an outdated one.
  - Its only bridge to the theory, `Claims.Consistent.impl`, is used by nothing.
- **The §3 guard** uses interfaces (the licence) and not linking.

### C.2 Total correctness

**Users:**
- `Judgment.lean` (`twp_gwp`; incidental);
- `ClaimsTotal` → `Combined/Claims` (`fits_twp_of`, `Claims.AtLevel.fits_tvalid`);
- `Stored/Judgment` (`twp_eq_knownAt`);
- `Level/Adequacy.twp_total` → `twp_total_heap`;
- HeapLang/Total and the tactics;
- the examples KnotFactorial, StoredTaskTotal, SameInvariantWP and HeapLangBasic.

**Class:** PERIPHERAL. Keep the judgment and its adequacy; trim the unused rules if the owner wants (Q4).

### C.3 HeapLang: what the formula examples need; tactics; Reshape and Exec

- **Instance:** `heapLangProgramG` (Basic.lean:46) and `heapLangProgramRank` (Adequacy.lean:57); the closed theorem is `pwp_adequacy_heap`.
- **Laws:** `gwp_alloc`, `gwp_load`, `gwp_store` (Cells), `gwp_xchg` (Client, Slot). None of free, faa, cmpXchg or fork.
- **Reshape:** `appR`, `appL`, `binOpR`, `if_`, `allocNR`, `storeR`; the base instances for rec, app, binop, if, allocN, load, store and xchg; `pureExec_binop`, `pwp_bind_reshape`, `pwp_pure_reshape`, `pwp_rec_reshape`.
- **Tactics** (grep; files in Formula and Modules / all example files):

  | Tactic | Formula + Modules | All examples |
  |---|---|---|
  | `hl_bind` | 13 | 50 |
  | `hl_pures` | 10 | 46 |
  | `hl_value` | 6 | 33 |
  | `hl_rec` | 4 | 35 |
  | `hl_pure` | 2 | 13 |
  | `hl_norm` | 1 | 14 |
  | `hl_rec_release` | 1 | 3 |
  | `hl_pure_step` | 0 | 6 (incl. TaskQueueKnown, on which Modules/Queue builds) |
  | `hl_pures_to_closure` | 0 | 5 (Tokens only) |

  `hl_strict` and `hl_closure_guard` are used only inside other tactics.
- **Lemmas:** `pwp_seq`, `gwp_seq`, `HeapLangSimp.subst_var_eq/ne`, `subst_rec_ne`, `getD_eval_int`.
- **Exec:** `cellState`, `heapOf_cellState_self` (PlainNotKnown, PlainNotKnownCall).
- **Reshape** is an interface (the mechanism behind `hl_bind` and `hl_pure`), not a leftover. **Exec** is example support, as its own docstring says, and is current for the limit examples.
- **HeapLang's 64 "used by nothing":**
  - 34 are counting artifacts: the 20 `HeapLangSimp.subst_*` lemmas used through `hl_norm`, 11 macros and 3 notations.
  - 19 `Reshape` instances and 9 heap-operation laws give completeness.
  - The real leftovers are the `pwpAt` wrappers, TokensAdequacy, Scoped and the two closure tactics.

### C.4 The judgment's 69 "used by nothing" and 48 "only examples"

- **Interface for users (keep):**
  - the standard rules (peripheral);
  - the proof-mode instances;
  - the `Reshape` instances and the HeapLang laws (completeness);
  - `gwp_cut_mono/univ` and `HasRank.pwp_iface`, which examples use (corrected after grep).
- **Leftovers (drop):**
  - Implements' and Licence's unused lists, `pwp_link_frame`, World's unused list;
  - the call-spec and Iface algebra, and containment by instance search;
  - `Iface.const` and `gwp_iff_pwp_const`, `gwp_coind`;
  - `wptp_erasedSteps`, `wptp_result`;
  - `twp_cut_mono/univ`, `fits_twp`;
  - `pwpAt_sub`, `pwpAt_adequacy`, `pwpAt_floor`, `twp_adequacy`.
- **"Only examples" splits in two:**
  - Uses by current examples, kept: `PureExec.one_step`, `pwp_value_inv`, `gwp_cofix_indexed`, `elimModal_fupd_gwp_atomic`, `notValue_*`, `pwp_pcoind`.
  - Uses by old examples, dropped with the linking machinery: `pwp_call_sub`, `Callable.*`, `Implements.*`, `pwp_sub_iface`, `Iface.Sub.*`, `fits_pwpAt`, `pwpAt_link*`, `CallSpec.FitsAt.*`, `handle_intro`, `gwp_of_handle`, …

### C.5 Names and the split

- **The 15-file split of `Judgment/`** says what each file holds, but two files declare nothing (`WeakestPre`, `Compose`). `WeakestPre.lean` is named like the judgment but is an aggregator. After the cleanup `Judgment/` would have 10 files: Core, Iface, CallSpec, Call, Closure, Judgment, World, Adequacy, Total/Judgment, Total/Adequacy.
- **`Level/`** would hold `WeakestPre.lean` (fitting, `ProgramRank`) and `Adequacy.lean` (adequacy in the tower) after the cleanup. "Level (of a judgment)" is in the glossary (§7), but so is "level (of formulas)", the formula language's `Level`: two meanings. With `Level/Level.lean` gone, the directory could be named after ranks (owner, Q6).
- **Vocabulary:**
  - `cut b` in `Level/` is the set of names of rank below `b` (Model/InvTower/Cut), while the glossary's "cut" is "a knowledge `u` at which the world is closed" (§7). The two clash.
  - "Interface", "call specification" and "licence" are used in §3, §6 and Claims.lean, but they are not in the glossary.

---

## D. Worth keeping beyond the bare theory

| # | What (`path:line`, main declarations) | What a user gains (before → after) | Used now | Size | State | Verdict |
|---|---|---|---|---|---|---|
| D.1 | **Call specifications as a proof-carrying interface**: `CallSpec` (CallSpec.lean:33: a `spec` with the four `Prop` fields `mono`, `wand`, `not_value`, `mask_mono`), `C.iface` (62), and the instances `composable_iface` (94) and `notValue_iface` (81) | Before: an `Iface` given as a raw predicate transformer, with `Composable` (mask monotonicity and context framing) and `NotValue` proved by hand for each interface. After: write the precondition shape of a call once (`Claims.runOne`, Claims.lean:100-116: four one-line obligations) and get `C.iface` with `Composable`/`NotValue` by instance search, hence `pwp_unfold` and `pwp_value_inv` | Claims, Combined/Claims; the examples Cells, Client, PlainNotKnownCall and the Knowledge examples | about 120 lines kept | clean after the trim | **KEEP AND TIDY**: drop the `∅`/`∪` algebra, `FirstOrder` and `PersFrame` |
| D.2 | **`CallSpec.family`** (Licence.lean:155-173): the call specification of a family over tokens; a smart constructor that builds its four `Prop` fields from those of the members | The licence of a knowledge in one line, `A.runSpec G = CallSpec.family G (A.runOne G)` (Claims.lean:124), instead of a hand-made interface "∃ c, G c ∗ …" with its laws | Claims; the Tokens and Static examples | 22 lines | clean | **KEEP AS IT IS**, moved to CallSpec.lean |
| D.3 | **Interface classes discharged by instance search**: `Iface.MaskMono`, `NotValue`, `Composable`, with instances for `∅`, `∪` and `C.iface` (Iface.lean:104-275) | The side conditions of `pwp_eq_gfp`, `pwp_unfold`, `pwp_value_inv` and `gwp_bind_guarded` are found automatically (`[J.Composable]`) | Judgment, Stored, Combined, PlainNotKnown(Call) | about 90 lines | clean | **KEEP AS IT IS** |
| D.4 | `Iface.Sub` (Iface.lean:167-200): containment of interfaces by instance search, used by `pwp_call_sub` and `pwp_sub_iface` | A client lemma stated against "every `J` with `[Iface.Sub C.iface J]`" applies unchanged in a larger program | old examples only (105 uses in Library, Static, Compose, Tokens, Stored, Scoped) | about 35 lines | clean, but LEGACY | **NOT WORTH KEEPING**: the current examples state `≤` explicitly. Keep it only if linking is kept |
| D.5 | **The rules of the judgment in the user's form**: the `pwp` section (Judgment.lean:595-680: `wpPre_pwp`, `iface_pwp`, `pwp_pure_step(_coind)`, `pwp_mono`, `pwp_wand`, `pwp_fupd`, `pwp_of_bot`) and the proof-mode instances `elimModal_fupd_gwp` (379) and `elimModal_fupd_gwp_atomic` (801), with `addModal`/`bupd` | `imod` opens invariants around an atomic step directly on a `gwp` goal; a coinduction hypothesis is carried along without restating `gwp … ⊥ X` | 45 and 49 example files, all current ones included | about 150 lines | clean | **KEEP AS IT IS** |
| D.6 | **Coinduction rules** (Judgment.lean:411-570) | `gwp_cofix_indexed` proves a loop or a server for an indexed family in one step; `pwp_pcoind` turns "`X a ⊢ pwp X a` for all `a`" into `X ⊢ pwp ⊥` | MailboxRun and TaskQueueKnown (`gwp_cofix_indexed`); StoredTask and 28 old files (`pwp_pcoind`) | about 160 lines | ten entry points | **KEEP ONE OF SEVERAL**: keep `gwp_cofix`, `gwp_cofix_indexed`, `gwp_acc`, `pwp_coind(_bot)`, `pwp_acc`, `pwp_pcoind`, `gwp_of_pure_step_self`; drop `gwp_coind` (the unused proof-mode form), `pwp_coind_bot_strong`, `pwp_idem` |
| D.7 | **Evaluation contexts by instance search**: `Reshape` (Reshape.lean:41-170) with `pwp/gwp/twp_bind_reshape`, `*_pure_reshape`, `*_rec_reshape` (Reshape.lean:221-296, Total.lean:92-110) | Before: `iapply gwp_bind (ctx := fun x => App (Val f) x)` with a `Context` proof, and a `PureExec` instance for each step. After: `hl_bind` and `hl_pure` find the redex | every HeapLang example (Formula 6+, Modules 10+) | 309 + 30 lines | clean; the 19 unused instances are coverage | **KEEP AS IT IS** |
| D.8 | **HeapLang tactics** (Tactics.lean:107-241): `hl_norm`, `hl_pure(s)`, `hl_rec`, `hl_rec_release`, `hl_bind`, `hl_value`, `hl_strict`; `pwp_seq`, `gwp_seq`; the simp set `HeapLangSimp` | A proof of a program reads as a sequence of steps (`hl_pures; hl_bind; iapply gwp_load; …`) | all program examples | about 215 lines | clean | **KEEP AND TIDY**: drop `hl_pures_to_closure` and `hl_closure_guard` (Tokens examples only) |
| D.9 | **Laws for any pre-fixed point** (Laws.lean:42-350), instantiated for `gwp` (371-428) and for `twp` (Total.lean:29-90) | One proof per heap operation serves both judgments; the user applies `gwp_load` or `twp_load` | all program examples | 465 + 123 lines | clean, repetitive | **KEEP AS IT IS**; the unused free/faa/cmpXchg laws are completeness |
| D.10 | **Adequacy closed at the instance**: `pwp_adequacy_heap` (HeapLang/Adequacy.lean:75), `twp_total_heap` (87) | A closed theorem is one line, `pwp_adequacy_heap (S := …) (d := …) (φ := …) h` (e.g. `Formula/Cells.lean:207`): safety from the empty heap, with no model in sight | 12+ current examples | about 25 lines | clean | **KEEP AS IT IS**; drop the superseded `pwpAt_adequacy_heap`/`_noLabels` and `TokensAdequacy` |
| D.11 | **Rank side conditions by instance search**: `ProgramRank` (Level/WeakestPre.lean:242) with the instance `heapLangProgramRank` (HeapLang/Adequacy.lean:57); `Iface.FitsAt` (193) with `empty`/`union`; and rank inference for a stored `pwp`, `HasRank.pwp_iface` (275) | The formula language asks for `[ProgramRank I B GF State Val s]` (`Level.atLevel`, Formula/Formula.lean:335), and HeapLang users never prove that the heap interpretation fits. `HasRank (pwp (cut 6) … ) _ := inferInstance` (`Basics/Nested.lean:290`) stores a weakest precondition at a rank with no proof | Formula (12 example files), Modules/Queue, Basics/Nested | about 60 lines | clean | **KEEP AS IT IS**. The `twp` version, `HasRank.twp` (299), is untested: keep it for symmetry or drop it (owner) |
| D.12 | Concrete executions (Exec.lean) | Run a program to exhibit a counterexample (`PlainNotKnown`) without unfolding HeapLang's semantics by hand | limit examples | 73 lines | example support in the instance directory | **KEEP AND TIDY**, or move it to Examples |
| D.13 | The notations `↦`, `↦{q}`, `↦#` (Basic.lean:62-67) | Readable heap assertions | 76 example files open them | 6 lines | clean | **KEEP AS IT IS** |
| D.14 | `CallSpec.Callable` (Call.lean:141-186), the `Implements` algebra, `CallSpec.handle` (Licence.lean:309-370) | A library proved once against a lower library's interface or handle | old Library and Static examples | about 400 lines | LEGACY; superseded by `Prop` contracts (Modules/Contracts.lean:14-16) | **NOT WORTH KEEPING** |

**The shortest demonstrations** (for the example lanes):
- D.1 and D.2: `Claims.runOne` and `runSpec` (Claims.lean:100-124).
- D.7 and D.8: `Examples/ProgramLogic/Formula/Cells.lean` or `Modules/CounterBody.lean`.
- D.10: `Formula/Cells.lean:207`.
- D.6: `Modules/MailboxRun.lean` (`gwp_cofix_indexed`).
- D.11: `Basics/Nested.lean:290`.

---

## E. Cross-cutting findings

1. **The linking layer is the main legacy block in this scope**, about 2,000 lines.
   - It spans Link, Implements, Licence, Compose, Call's `Callable`, `Iface.Sub`, the call-spec algebra, Level/Compose, Level/Level, Level/Licence, Tokens/Table and TokensAdequacy.
   - It survives in the current theory through four declarations: `CallSpec.family`, `gwp_call_le`, and `Impl`/`wpPre_linked` in an unused theorem.
   - Dropping it needs:
     - `Claims.Consistent.impl` removed (Knowledge lane);
     - `Combined/Stored` rewritten without `pwpAt`, or dropped (Combined lane);
     - the old examples that use it dropped (example lanes): Library except TaskQueueKnown, Static, Compose, Tokens, Scoped, Kernel/Store, Stored/StoredCodeFloor, TaskQueueFloor.
2. **The docs name legacy things as central.**
   - two-foundations.md:550 and the review guide (66-67, 288) give `pwpAt_adequacy` as "what a closed theorem says". It is used by nothing; the current closed theorem is `pwp_adequacy_heap`.
   - two-foundations.md:513 and 563-564 list "interfaces and linking (`pwp_link`), licences".
   - The review guide describes the dropped files at 270-275, 285-289, 311-325 and 386-389.
   - `no-step-index/scripts/check-citations.py` checks the declarations the docs cite, so the docs must change together with the code.
3. **The hub `Judgment/WeakestPre.lean` makes everything import the linking layer**, including `HeapLang/HeapLang.lean` and `Level/WeakestPre.lean`. Fixing the imports must come before the drop.
4. **Stale references:**
   - "note 1, §5" (World.lean:165, Total/Judgment.lean:13);
   - pre-prototype docs (Core.lean:11-12);
   - example files cited from theory files: Call.lean:125-133, Compose.lean:25 and 120, Level/Compose.lean:21, Licence.lean:50-51 and 238, Tokens/Table.lean:22-25, the Reshape docstring (`StoredCodeFloor.sumTo_spec`), the Tactics docstring (`Closures.pwp_fn_create`), Exec.lean:6-7;
   - "the tactics of `HeapLang/HeapLang.lean`" (Level.lean:42).
5. **Unused rule sets** (Judgment.lean, Total/Judgment.lean, Laws, the `Reshape` instances) are standard and complete, not legacy. Whether to keep complete rule sets is one owner decision (Q4).
6. **Hygiene:** no `sorry`, no `axiom` and no TODO in the scope; one `set_option` (Reshape.lean:174).

## F. Questions for the owner

- **Q1. Linking.** Is the linking theorem (`pwp_link`, `Implements`) still part of the design you want reviewed, or have contracts as `Prop` structures (Modules) and closing by knowledge superseded it? Everything in §E.1 follows from this answer. My reading is that it is superseded.
- **Q2. `pwpAt`.** Drop `pwpAt` with the fixed decoder `LabelGS` (Level/Level.lean), together with the two wrappers in HeapLang/Adequacy and TokensAdequacy, and point the docs at `pwp_adequacy_heap`? This also decides `Combined/Stored.lean`.
- **Q3. `Claims.Consistent.impl`.** "Consistency is an implementation" is the only bridge from knowledge to linking, and nothing uses it. Drop it?
- **Q4. Complete rule sets.** Keep complete rule sets (the unused `gwp_frame_*`, `twp_lift_*`, free/faa/cmpXchg laws and `Reshape` instances), or only what is used? I recommend complete sets for the HeapLang laws and instances, and trimmed ones for the generic `twp` rules.
- **Q5. Scopes and tokens.** Keep scopes (`Scoped/Instance.lean`, `HeapLang/Scoped.lean`, one example) and the program-logic side of the token library as peripheral libraries, as two-foundations §6 announces, or drop them with their examples?
- **Q6. Names.** After the cleanup, rename `ProgramLogic/Level/` (which would then hold fitting at a rank and adequacy in the tower) to avoid the double meaning of "level" (judgment vs. formulas)? And add "interface", "call specification" and "licence" to the glossary, or avoid them in the frame?
