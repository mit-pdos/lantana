# Findings of lane T3: knowledge, regimes, contracts, combination, coinduction, claims, formula layer

The scope is 33 files and 6,622 lines, not 34 files: `ls` and `wc` agree. Paths are relative to `no-step-index/NoStepIndex/` unless they start with `docs/`, `scripts/` or `Examples/`. Line numbers point at the declaration keyword. `usage.tsv` counts from the start of the docstring instead, which is a few lines earlier.

## 0. Method and limits of the data

- I read all 33 files in full. I also used `usage.tsv`, `graph.json`, `naming/lint5.txt`, `scripts/check-layers.py`, `scripts/check-all.sh`, `docs/two-foundations.md` and `git log`. I ran no Lean and changed nothing in the repository.
- **`usage.tsv` undercounts uses.** I checked each case below.
  - **`rfl` lemmas used through `simp only` or `isimp only`** leave no constant in the proof term, so they look unused.
    - `Encoded.call_pred` is listed as "used by nothing", but `Examples/ProgramLogic/Formula/PlainNotKnown.lean:150,155` uses it.
    - `Encoded.sep_pred` and `existsData_pred` are used at `Examples/ProgramLogic/Modules/Queue.lean:99`.
  - **Anonymous `example`s and instance search** are not seen either. For instance, `Combined/Block.lean:81` `isFixedPoint_blockAt` is an `instance`.
  - To cover both gaps, I ran `git grep -w` on every name I call unused below. Each one has no use outside its own declaration, unless I say so.
- **The gate ties drops to four documents.** `scripts/check-all.sh:40-42` checks the declarations cited in `README.md`, `docs/consistent-knowledge.md`, `docs/two-foundations.md` and `docs/no-step-index-review-guide.md`. Most drop candidates are cited there, mainly in the table at `docs/consistent-knowledge.md:380-455` and in the README. Each drop must edit those documents in the same commit.
- **History words:** none in my scope. "replaces" and "replaced" occur only in the mathematical sense, at `Regimes/Measure.lean:13`, `ClaimsTotal.lean:10,30`, `Knowledge/Replacement.lean:74-76,339` and `Formula/Replacement.lean:56,58`. No lane names, "proposal" or "port".
- **Citations:** every backticked name and path in the comments exists. The one exception is the external `CRIS/CRIS/Lib/SAT.lean`, which is intentional. One citation points at a file that is not imported: `Combined/Claims.lean:16-18` cites `Lattice.knownStrat` in Strata.

## 1. Summary: every file, its class and verdict

| File | Lines | Class | Verdict |
|---|---|---|---|
| Model/Knowledge/Knowledge | 178 | CURRENT (core) | KEEP AND TRIM (`known_eq_apply`; `guard*` moves with total correctness) |
| Model/Knowledge/Cut | 83 | CURRENT (core per §3) | KEEP AND TIDY (2 helpers move to Model/Order) |
| Model/Knowledge/Robust | 196 | PERIPHERAL (the characterization); LEGACY (the rest of the `knownAmong` API) | KEEP AND TRIM to the characterization, or DROP (owner) |
| Model/Knowledge/BIKnowledge | 189 | CURRENT (core) | KEEP AND TRIM (`le_known`; merge into one namespace) |
| Model/Regimes/Monotone | 146 | PERIPHERAL; its `knownAmong` statements LEGACY | KEEP AND TRIM with Block, else DROP |
| Model/Regimes/Antitone | 77 | PERIPHERAL at most (only the contracts' bridge uses it) | DROP |
| Model/Regimes/Measure | 56 | PERIPHERAL (the base of the total claims) | KEEP with total correctness (owner) |
| Model/Regimes/BIMonotone | 51 | PERIPHERAL | goes with Block |
| Model/Regimes/BIMeasure | 45 | PERIPHERAL (one example uses it) | MOVE into Examples/Model/Knowledge/MeasuredUpdate (owner) |
| Model/Regimes/Strata | 229 | LEGACY | DROP |
| Model/Contracts/Antitone | 308 | LEGACY by the criterion; PERIPHERAL if the contract examples stay | owner: DROP, or KEEP AND TRIM without the knowledge bridge |
| Model/Contracts/Descent | 457 | LEGACY | DROP |
| Model/Contracts/Reflection | 230 | LEGACY | DROP unless the Switch examples stay |
| Model/Combined/Support | 162 | CURRENT (the bridge of §4) | KEEP AND TIDY |
| Model/Combined/Block | 243 | PERIPHERAL (a library on the combination) | KEEP AND TRIM, or MOVE with Model/Labels (owner) |
| Model/Combined/Descent | 257 | LEGACY | DROP |
| PL/Coinduction/GPaco | 242 | CURRENT; 9 declarations LEGACY | KEEP AND TRIM |
| PL/Coinduction/Simulation | 171 | CURRENT; `gfp_sim*` LEGACY | KEEP AND TRIM |
| PL/Coinduction/Closing | 47 | CURRENT | KEEP AS IT IS |
| PL/Stored/Judgment | 108 | LEGACY | DROP |
| PL/Knowledge/Claims | 497 | CURRENT | KEEP AND TRIM |
| PL/Knowledge/ClaimsTotal | 171 | PERIPHERAL | KEEP AND TRIM, or DROP with total correctness (owner) |
| PL/Knowledge/Positions | 202 | CURRENT | KEEP |
| PL/Knowledge/Replacement | 352 | CURRENT | KEEP AND TRIM (3 `example`s move out) |
| PL/Combined/Claims | 132 | CURRENT | KEEP AND TRIM (docstring 16-18; the total section goes with ClaimsTotal) |
| PL/Combined/Stored | 99 | LEGACY | DROP |
| PL/Formula/Formula | 372 | CURRENT | KEEP AND TIDY (`Level.plainWp` moves in) |
| PL/Formula/Code | 173 | CURRENT | KEEP AS IT IS |
| PL/Formula/Invariants | 215 | CURRENT | KEEP |
| PL/Formula/Logic | 265 | CURRENT; `nested` LEGACY; `lateChoice` and `cell` likely LEGACY | KEEP AND TRIM |
| PL/Formula/Binders | 141 | CURRENT | KEEP |
| PL/Formula/Import | 219 | CURRENT | KEEP AND TIDY (`plainWp`) |
| PL/Formula/Replacement | 309 | CURRENT | KEEP AND TRIM |

**Counts:**

| Group | Files | Lines | Files in the group |
|---|---|---|---|
| Keep, as current theory | 20 | 4,602 | — |
| DROP | 6 | 1,207 | Strata, Contracts/Descent, Combined/Descent, Stored/Judgment, Combined/Stored, Regimes/Antitone |
| Owner decides, peripheral | 7 | 951 | Robust, Monotone, Measure, BIMonotone, BIMeasure, Block, ClaimsTotal |
| Owner decides, legacy unless the contract examples stay | 2 | 538 | Contracts/Antitone, Reflection |

About 45 declarations inside kept files are trimmed; §3 lists them. If only the current theory is kept, the scope goes from 6,622 lines to about 4,450.

## 2. The questions to settle

### 2.1 The minimal knowledge foundation

The kept theory is:

- `Knowledge/Claims` (partial correctness);
- Closing;
- Positions;
- `Knowledge/Replacement`;
- Support;
- the partial part of `Combined/Claims`;
- the seven files of Formula.

Here is what it uses from the model.

**Knowledge.lean**
- Needed:
  - Core: `Consistent` 56, `Generated` 60, `known` 67, `generated_known` 70.
  - The `Generated` lemmas: `Generated.known_le` 74, `Generated.known_le_apply` 77, `Generated.mem` 84.
  - Rules: `known_consistent` 80, `known_coind` 95, `le_known` 102 (used within the file).
  - Helpers: `generated_top` 91, `known_eq_sInf` 106 (used at 114), `same_generated` 125, `same_known` 140 (for `same_on_support`).
- Needed only by total correctness: `guard` 168, `guard_le` 170, `le_guard` 172.
- Needed only by an example: `known_mem` 112, by TwoClaims.
- Used by nothing:
  - `known_eq_apply` 118. It is Proposition 5(1) of the note (consistent-knowledge.md:399, README:853).
  - `exists_consistent_no_upper_bound` 153. Keep it: it is the limit stated in §3.

**Cut.lean**
- The kept theory reaches it only through BIKnowledge's `knownAt`, then `Support.fits_knownAt`, and only Block uses that.
- `consistent_iff_exists_knownAt` 63 is unused. It is the theorem behind §3's sentence "every consistent knowledge is knowledge at some cut".

**Robust.lean**
- The kept theory needs nothing from it. BIKnowledge imports it only for `le_known` 141, which is unused.

**BIKnowledge.lean**
- Needed:
  - Core: `known` 64, `generated_known` 78, `generated_mem` 92.
  - The `Lattice.Generated` lemmas: `Lattice.Generated.le` 69, `Lattice.Generated.known_elim` 73.
  - Rules: `known_elim` 81, `known_coind` 100, `known_coind_map` 107, `known_intro` 120, `known_fix` 125.
- Needed only by Block, BIMonotone, Stored or `fits_knownAt`: `knownAt` 155, `knownAt_le` 160, `knownAt_top` 181, `knownAt_exact` 185.
- Needed only by the example StoredUpdate: `known_elim_true` 86, `knownAt_elim` 165.
- Used by nothing: `known_iff` 130, `known_exact` 135, `le_known` 141, `knownAt_coind` 170, `knownAt_self` 177.

**Regimes and Contracts**
- The kept theory needs nothing from either. Only ClaimsTotal (total correctness) uses `measured` 25 and `le_of_le_measured` 30.

**Specific answers:**
- **What ClaimsTotal takes from Measure:** `measured` (`tvalid := measured lt (A.total S)`) and `le_of_le_measured`.
- **What Support takes from Measure:** only `fits_measured` (`Support.lean:115`), and only `Examples/Model/Knowledge/MeasuredUpdate.lean:494` uses that. So Support's import of Measure is incidental. `fits_guard` 71 needs only `guard`, from Knowledge.lean.
- **What Stored/Judgment takes from BIMonotone:** `known_eq_gfp` 20 (used at `Stored/Judgment.lean:56`) and `knownAt_lfp` 48. Once Stored goes, BIMonotone's only user is Block.
- **Confirmed:** Strata, BIMeasure, Contracts/Reflection, every contract file, Regimes/Antitone, Combined/Descent, Block and BIMonotone are needed by no kept theory file.
- **Judgment (high confidence):** with the regimes, Block and Stored gone, the knowledge foundation is Knowledge.lean plus the first half of BIKnowledge (lines 55-146). Cut.lean and the second half of BIKnowledge then serve only `fits_knownAt` and the §3 sentence about cuts (owner question 1).

### 2.2 Combined/Block and Combined/Descent

- Fact: Block is imported only by `Examples/Model/Labels/Lookup`. Seven examples depend on it transitively: Lookup, LabelSum, Compose/TaskQueueLock, TaskQueueWithLock, TaskQueueWorlds, Static/LockHandle and TaskQueueLockStatic.
- Fact: Descent has no importers.
- Judgment (high): neither is part of "the combination". The combination is Support plus `ProgramLogic/Combined/Claims`. Block is a library on it; Descent is legacy.

### 2.3 Stored/Judgment and Combined/Stored

- Fact: nothing uses them. `git grep storedAt` finds only the files themselves. The docstring at `Stored/Judgment.lean:15-19` says the stored judgment is `pwp ⊥`: "so nothing is proved twice".
- **Judgment (high): LEGACY.**
  - They come from the round that stored a weakest precondition in an invariant: 2026-12-10, "the floor as a storage modality", and 2026-12-11, "the stored judgment is what is known for the step".
  - The claims supersede them: `Claims.known` and `Claims.known_pwp`, which allow any variance, and `Claims.AtLevel.fits_known`.
  - `stored_eq_knownAt` and `twp_eq_knownAt` are bridges between the old and new formulations.
- **Verdict: DROP both.** These documents and checks must be edited in the same change:
  - two-foundations.md:525,565-566;
  - consistent-knowledge.md:423-424;
  - README:232,446,451,470,547,1391-1404,2046,2326;
  - the review guide at 297 and 334;
  - `scripts/check-layers.py:70,77,125,132`.

### 2.4 Total correctness

- The formula layer, Positions and Replacement use none of it. two-foundations.md:500 says "claims of total correctness have no formulas".
- Its users are the total section of `Combined/Claims.lean:106-126` and the examples KnotFactorial and StoredTaskTotal.
- **Judgment: PERIPHERAL, not legacy.** §6 says "termination with the total judgment".
- It goes or stays as one block:
  - ClaimsTotal;
  - `Combined/Claims.lean:106-126`;
  - `fits_guard`;
  - `guard`, `guard_le`, `le_guard`;
  - Regimes/Measure.

### 2.5 Coinduction

**GPaco**
- 42 theory users, all in the judgment core.
- Unused, 9 declarations:
  - `rclo_mono` 41, which only `gpaco_mono_clo` uses;
  - `gpaco_mono_clo` 82;
  - `gpaco_rclo` 89, which only `gpaco_clo` uses;
  - `gpaco_clo` 91;
  - `gpaco_gen_guard` 94;
  - `gpaco_uclo` 168;
  - `gpaco_weaken` 174;
  - `gpaco_bot_unfold` 215;
  - `wcompatible_sup` 233.
- None of these is cited in a gate-checked document.

**Simulation**
- Used:
  - `gpaco_sim` 86 and `gpaco_bot_sim` 129, by Judgment/World;
  - `gpaco_bot_le_gpaco_bot_of_apply_le` 155, by Closing;
  - `galois_rclo_le` 73 and `gpaco_bot_le_rclo_step` 118, within the file.
- Unused:
  - `gfp_sim` 48, which only `gfp_sim_param` uses;
  - `gfp_sim_param` 57;
  - `gfp_le_gfp_of_apply_le` 164.

**Judgment:** the 9 GPaco declarations and `gfp_sim*` are LEGACY: generality from the port of paco's `gpacoN.v` that the judgment does not use. `gpaco_sim` superseded `gfp_sim` in the same commit (2026-12-10). `gfp_le_gfp_of_apply_le` is cited at consistent-knowledge.md:410, so drop the theorem and the citation together, or keep both.

### 2.6 The formula layer

**Consistency across the seven files (facts):**

1. **Docstrings are uniform.** Each file has a prose module docstring ending in a `| Statement | Here |` table.
2. **Universes differ.**
   - Formula declares `u v l m x`; Code and Import declare `u v l`; Invariants and Logic declare `u v l x`; Replacement declares `u v l d`; Binders declares `d` only.
   - So `existsData` and `forallData` (`Binders.lean:78-83`) and their `moves_` lemmas (`Replacement.lean:282-287`) exist only when `I` and `Mask` are in `Type (d+1)`, `Expr`, `Val` and `B` are in `Type d`, and `L : Level.{d+1,d,d}`. Every other constructor is polymorphic in `u v l`.
3. **Variable blocks repeat.** The same 6-line block appears at Code:53, Invariants:59, 141 and 188, Logic:91, Import:68 and 158, and Replacement:88. A different block appears at Binders:78 and Replacement:282.
4. **Local notations repeat**, each with `set_option hygiene false`.
   - Formula:209-219 defines Fm, Cl and Know; Code:59-70 defines Fm, Cl and PredK; Invariants:64-70 defines Fm and Know; Logic:135-137 defines Know; Binders:85-87 defines Know; Replacement:94-100 defines Cl and Know.
   - `Logic.lean:219-221` puts `Cl` inside `namespace Encoded`, so it generates `Encoded.termCl`. It serves only the closed-language leftovers.
   - `Replacement.lean:117` writes `Know → IProp I B GF` where Code uses `PredK`.
   - These notations generate the 13 private `term*` definitions that the usage data reports as unused.
5. **One concept has three names.**
   - `Level.plainWp` is defined in `Formula/Replacement.lean:220`, after `Level.wp` (Formula:315), `plain_eq_wp` (321) and `run` (328).
   - `Level.run`, `plain_eq_wp` and `Import.lean:120,133,143` write it out as `L.wp c.mask c.expr (fun v => L.eval L.known (c.post v))`.
   - Together with `Claims.plain`, that makes three names for one concept.
   - Fix: define `plainWp` in Formula.lean after `wp`, and state `run` as `L.known c ⊢ L.plainWp c`.
6. **Names.**
   - `move_read` (Replacement:124) is singular beside the `moves_*` family.
   - `Encoded.handle` (Invariants:110) is the proposition and `Encoded.inv` (166) is the code. This is fine and documented.
   - `Level.global_known` (Formula:309) follows `Claims.global_known` (Claims:384), which lint5 flags ("write `Global.known`"). Rename both or neither.
7. **Leftovers of the closed formula language.**
   - The closed language is commit `a63007b1`; commit `53a23bf9` replaced it. `git show 53a23bf9^:…/Formula/Code.lean:179-206` shows `nested`, `lateChoice` and `cell` on the old `Encoded L P`, which was indexed by its meaning.
   - **`Encoded.nested` (Logic:225): LEGACY, DROP.**
     - It is a theorem filed among the derived codes.
     - It equals `execute E e (fun v => (native …).sep (call (c v)))` by `rfl`.
     - No example uses it: `Examples/ProgramLogic/Formula/Nested.lean:92,107` uses `execute` directly.
   - **`lateChoice` and `cell` (likely LEGACY, medium confidence):**
     - Declarations: `lateChoice` 233 with `lateChoice_pred` 238, and `cell` 245 with `cell_pred` 250, plus `moves_lateChoice` and `moves_cell` (Replacement:194,200).
     - In the closed round, `cell` was the example world's cell (`53a23bf9^:Examples/…/World.lean:138`).
     - Today's world builds its cell from `existsData`, `forallData` and `stated` (`World.lean:150` `makeCell`), over a Lean type.
     - No example uses `cell` or `lateChoice`, but the docstring at `Logic.lean:19-23,35-36` and README:1756 still advertise them.

**The 45 "used by nothing" declarations in Formula, judged as an interface:**

15 of them are generated rather than written: the 13 `term*` notation definitions plus `Form.brecOn.eq` and `Ty.brecOn.eq`. There is nothing to decide for those; the fix is point 4 above. The other 30 are source theorems:

| Declaration | Line | Verdict | Reason |
|---|---|---|---|
| `Level.plain_eq_wp` | Formula:321 | KEEP, restated on `plainWp` | links the formula layer to `Claims.plain` |
| `native_pred`, `call_pred`, `node_pred` | Code:98,112,129 | KEEP | one simp `rfl` lemma per constructor; `call_pred` is actually used |
| `stated_pred` | Code:146 | KEEP | deliberately not simp |
| `inv_pred` | Invariants:170 | KEEP | the handle code's `_pred` |
| `sep_pred`, `wand_pred`, `disj_pred`, `box_pred`, `forall_pred`, `exists_pred` | Logic:174-198 | KEEP | one per constructor; `sep_pred` is used |
| `nested` | Logic:225 | DROP | LEGACY |
| `lateChoice_pred`, `cell_pred` | Logic:238,250 | go with their codes | see point 7 |
| `existsData_pred`, `forallData_pred` | Binders:125,130 | KEEP | `existsData_pred` is used |
| `Above.import_known`, `negative_elim`, `import_wp` | Import:126,141,147 | KEEP | they complete the rules across the import |
| `move_read` | Replacement:124 | KEEP | cited in three documents |
| `moves_inv` | Replacement:134 | KEEP | the handle's only replacement rule; cited in two-foundations §5 |
| `moves_fact`, `moves_disj`, `moves_bigSep` | Replacement:147,162,182 | KEEP | they complete the family |
| `moves_lateChoice`, `moves_cell` | Replacement:194,200 | go with their codes | — |
| `Level.rel_withdraw`, `rel_deposit` | Replacement:234,242 | KEEP | the forms under a persistent context |
| `Level.negative` | Replacement:271 | KEEP | the fourth row of the withdraw/deposit table |

Of the 30: 25 KEEP, 1 DROP, and 4 go with `lateChoice` and `cell`.

**Positions and Replacement both stay (medium confidence).**
- Positions defines `Claims.plain` (84), which the others use, and holds the one-claim rules of the §5 table. Replacement generalizes those rules.
- The only overlap is the three `example`s at `Knowledge/Replacement.lean:325,332,342`. They re-derive `negative_intro`, `mixed_intro_plain` and `mixed_elim` from the general rules. Move them to `Examples/ProgramLogic/Formula/Positions.lean`, or replace them with a sentence of prose.
- Deriving Positions from Replacement instead would invert the import and gain nothing.

### 2.7 Namespaces

| Namespace | What lives there |
|---|---|
| `NoStepIndex.Lattice` | order theory: knowledge, cut, robust, regimes, contracts, gpaco, simulation, closing |
| `NoStepIndex` root, BI part | BI-level knowledge (BIKnowledge, BIMonotone, BIMeasure), reusing the short names of `Lattice` |
| `NoStepIndex` root, combination | the combination: `FitsAll`, `fits_known`, `blockAt` |
| `Claims.*` | the claims, declared with dotted names (`Claims.AtLevel` at the root, `Combined/Claims.lean:61`) |
| `NoStepIndex` root | `Polarity` and `Moves` |
| `NoStepIndex.Formula` | the formula layer, with `Level.*` and `Encoded.*` |

Judgment: the convention is uniform enough. Each part is consistent internally. Exceptions:

- `Lattice.Generated.le` and `Lattice.Generated.known_elim` (BIKnowledge:69,73) are BI statements in the `Lattice` namespace.
- `le_known` names two different results: `BIKnowledge.lean:141` (knownAmong ≤ known) and `Lattice.le_known` (Knowledge.lean:102, introduction).
- `Global` also names two concepts: `Lattice.Global` (Robust.lean:115, robust and admissible) and `Claims.Global` / `Level.Global` (generated).
- Both files define `knownAt_self` (Cut:56, BIKnowledge:177). That one is intended.

## 3. Per-file reports

Each report follows the brief's six points where they apply: role, class and verdict, declarations to drop, text, structure and naming, anything else. Points with nothing to report are left out.

**Model/Knowledge/Knowledge.lean (178).**
- Role: consistency, the generated class, what is known and the four rules of §3; also the limit (153) and `guard` (168-172).
- Class: CURRENT. Verdict: KEEP AND TRIM.
- Drop: `known_eq_apply` 118. Keep it only if the note keeps Proposition 5.
- Structure: `guard*` is order theory used only by the measured and total parts, so it should move with Measure.
- Naming: lint5 flags `generated_known` 70.

**Model/Knowledge/Cut.lean (83).**
- Role: `cutAt` 22 and `knownAt` 25.
- Class: CURRENT (core per §3). Verdict: KEEP AND TIDY.
- Dependence: the kept theory reaches it only incidentally, through `fits_knownAt`.
- Keep: `consistent_iff_exists_knownAt` 63 is unused, but it is the theorem behind a §3 sentence (cited at consistent-knowledge.md:388 and README:888).
- Move: `inf_eq_left'` 29 and `inf_eq_right'` 32 to `Model/Order/Lattice.lean`, beside `sup_eq_left` 136.

**Model/Knowledge/Robust.lean (196).**
- Role: `knownAmong := gfp (robust A V)` and the characterization of `known`.
- Class:
  - PERIPHERAL: the characterization `knownAmong_le_known` 180 and `knownAmong_generated` 185. two-foundations.md:191-195 says it "justifies the definition; nothing else depends on it".
  - LEGACY: the rest of the `knownAmong` API.
    - It is the API of the robust definition of 2026-12-11, superseded by "what is known is the meet of the generated class" (2026-12-12).
    - Monotone, Antitone and Strata still use it, for their legacy statements.
- Drop (unused): `Robust.sSup` 74, `sup` 78, `bot` 82, `knownAmong_eq_sSup` 110, `knownAmong_coind` 131, `knownAmong_eq_sInf` 136, `knownAmong_mem` 156, `knownAmong_mono` 161, `knownAmong_eq_apply` 167, `Generated.global` 190.
- Also drop what only the dropped regimes use: `robust_true` 66 and `Robust.consistent` 71 (used by Monotone), `robust_le_apply` 52 and `le_robust` 54 (used by Antitone). I am unsure about the internal proof chain.
- Citations: `Robust.sSup` is a README headline (README:203,303,437,896,905; consistent-knowledge.md:390).
- Vocabulary: "robust" and "admissible" are not in §7.
- Naming: `Global` 115 clashes in meaning with `Claims.Global`.

**Model/Knowledge/BIKnowledge.lean (189).**
- Class: CURRENT. Verdict: KEEP AND TRIM.
- Drop: `le_known` 141. It is LEGACY: the bridge to robust, the only reason Robust is imported, and a name clash.
- Unused rule-set members: `known_iff` 130 (README:920), `known_exact` 135, `knownAt_coind` 170 and `knownAt_self` 177 (README:874,887; consistent-knowledge.md:414). Keep them if the cut is core.
- Structure: two `namespace NoStepIndex` blocks (55-146 and 148-189) with repeated variable blocks (60/66 and 151/157). Merge them.
- Namespace: `Lattice.Generated.le` 69 and `known_elim` 73 are in the wrong namespace.

**Model/Regimes/Monotone.lean (146).**
- Class: PERIPHERAL. It backs §3's "gfp and lfp are two cuts".
- Verdict: KEEP AND TRIM if Block stays, otherwise DROP.
- Drop as LEGACY (robust round): `robust_iff_consistent` 39, `knownAmong_eq_gfp` 44, `knownAmong_const` 48, `gfp_le_knownAmong_of_mixed` 54, `exists_gfp_ne_knownAmong_of_mixed` 78.
- Drop as unused: `knownAt_mono_cut` 113, `le_knownAt_of_eq_apply` 123, `knownAt_top_of_monotone` 128, `lfp_eq_sInf_knownAt` 140.
- Keep: 34, 108, 117, 132, 136.
- Structure: three namespace blocks.

**Model/Regimes/Antitone.lean (77).**
- Its only users, `Consistent.le_apply_of_antitone` 62 and `knownAt_tests` 67, serve the knowledge bridge in Contracts/Antitone (lines 245-308). That bridge is legacy.
- Verdict: DROP.
- LEGACY (robust round): `robust_of_antitone` 25 and `knownAmong_of_antitone` 30.
- Unused: 30 and `knownAt_tests_eq_apply` 72.
- Citation: README:438.

**Model/Regimes/Measure.lean (56).**
- Role: `measured` 25, `le_of_le_measured` 30, and `knownAt_measured_le` 49, which is Theorem 7 of the note (consistent-knowledge.md:408, README:966,1005).
- Class: PERIPHERAL. Verdict: KEEP with total correctness.
- Dependence: ClaimsTotal (essential), Support (incidental), BIMeasure.
- Structure: two namespace blocks.

**Model/Regimes/BIMonotone.lean (51).** PERIPHERAL. After Stored goes, its users are Block (33, 39, 44, 48) and itself (20, used at 45). It goes with Block.

**Model/Regimes/BIMeasure.lean (45).**
- Contents: `measured_intro` 30 and `known_measured_le` 38.
- Only Examples/Model/Knowledge/MeasuredUpdate uses it. These lemmas were moved out of the examples on 2026-12-12.
- Verdict: MOVE back into that example, together with `Support.fits_measured`, or keep them with Measure.
- Citations: consistent-knowledge.md:416, README:224,1009,1152, review guide:144.

**Model/Regimes/Strata.lean (229).**
- Class: LEGACY (medium-high confidence).
  - `knownStrat` is defined via `knownAmong (A r below) (V r below)`, that is, on the robust definition.
  - In the current design, levels are ranks (`Claims.AtLevel`, `Formula.Level`), and the level above is `Level.above` / `Level.Above.import_plain`.
- Only the example TwoLevels uses it (`tri`, `tri_generated_consistent`).
- Verdict: DROP. Remove `Combined/Claims.lean:16-18` with it.
- Citations: consistent-knowledge.md:405-407; README:438,509,962-964,990-999; review guide:142,649.
- Docs: two-foundations §3 (186) and §6 (556) name a "stratified" regime.
- Lint: `prodAdm` 35.

**Model/Contracts/Antitone.lean (308).**
- Role: note 3's anchored fixed points (`Anchored` 54), plus a knowledge bridge (245-308): `Anchored.consistent` 256, `known_le` 263, `anchored_iff_knownAt` 280, `eq_knownAt` 294, `knownAt_eq` 298, `knownAt_tests` 303.
- Class: LEGACY by the criterion (medium confidence).
  - It is the first prototype's way of getting exact solutions (2026-12-08), which the current design says it does not seek (two-foundations.md:591-592).
  - The bridge section links the old formulation to the new one.
- If the contract examples (Continuation, PositiveCone, SlotContract, ContinuationInvariant, Switch/*) are kept: drop the bridge. The file then needs only `Model/Order`, because `compatible : d ≤ C d` is written out. Regimes/Antitone is then orphaned.
- Unused if kept: 94, 100 (cited in the docstring), 121, 156, 190, 207, 238, and the six bridge declarations.
- Vocabulary: "note 3" is a nickname.
- Citations: consistent-knowledge.md:402; README:211,439,546,604,1100; review guide:152.
- Structure: three namespace blocks. Lint: `passes` 188, `preimage` 205.

**Model/Contracts/Descent.lean (457).**
- Class: LEGACY (note 3 §2.6, first prototype). It uses no knowledge.
- Users: only Combined/Descent (dead) and the example RelationalTests.
- Verdict: DROP. 25 declarations are unused.
- Structure: example data sits in the `Lattice` namespace: `SuccFails` 107, `Evens` 114, `Odds` 117, `Probe` 331, `ProbeRel` 344, `ProbeTests` 350.
- Lint: 76, 154, 217, 424.

**Model/Contracts/Reflection.lean (230).** LEGACY: the first prototype, transferred from the Rocq switch proof of concept. Only the Switch examples and RelationalTests use it. DROP unless the Switch examples stay. Lint: `allTests` 63.

**Model/Combined/Support.lean (162).**
- Class: CURRENT. Verdict: KEEP AND TIDY.
- Move: `fits_measured` 115, which only an example uses, together with BIMeasure. That removes the Measure import.
- `fits_guard` 71 goes with total correctness.
- Keep `same_on_support` 141 and `two_routes` 150. Only examples use them, but §4 names them.
- Structure: four namespace blocks (39-77, 79-99, 103-122, 126-162), each repeating `universe u v` and the variables. Make it one namespace.

**Model/Combined/Block.lean (243).**
- Class: PERIPHERAL. It started in the first prototype (note 2) and was reinterpreted at a cut on 2026-12-12.
- Verdict: KEEP AND TRIM, or MOVE with Model/Labels.
- Open question: does the formula language (handle codes, `inv_alloc_self`) supersede it?
- Unused: 85, 126 (consistent-knowledge.md:447, README:1033), 166, 178, 189, 194, 200, 217.
- Not unused: `isFixedPoint_blockAt` 81 is an instance.
- Structure: an `example` at 227-235 should move to Examples/Model/Labels. "note 2" is a nickname.

**Model/Combined/Descent.lean (257).** LEGACY: note 3 §2.6 with FitsFix, from the first prototype. No importers. DROP; 15 declarations are unused.

**PL/Coinduction/GPaco.lean (242).** CURRENT. KEEP AND TRIM the 9 declarations listed in §2.5, which are LEGACY generality.

**PL/Coinduction/Simulation.lean (171).**
- Class: CURRENT. Verdict: KEEP AND TRIM.
- Drop: `gfp_sim` 48 and `gfp_sim_param` 57, which are LEGACY (README cites `gfp_sim`).
- `gfp_le_gfp_of_apply_le` 164 goes together with its row in consistent-knowledge.md:410.
- Rename the heading "## Closing" at 141, which shares a name with Closing.lean. The section has no knowledge content, so it rightly stays here.

**PL/Coinduction/Closing.lean (47).** `Lattice.Consistent.sound` 33. This is the single allowed import of knowledge in Coinduction (`check-layers.py:64-65,144`). CURRENT. KEEP AS IT IS.

**PL/Stored/Judgment.lean (108) and PL/Combined/Stored.lean (99).** LEGACY; DROP both (see §2.3). Stored/Judgment imports `Judgment/Total/Judgment` only for `twp_eq_knownAt`.

**PL/Knowledge/Claims.lean (497).**
- Class: CURRENT ★. Verdict: KEEP AND TRIM.
- Drop: `runOne_spec` 128.
- Drop (PERIPHERAL general-interface variants): `Consistent.gwp_run` 304 (used only by 321) and `Consistent.gwp_run_post` 321.
- Keep if the note keeps it: `Consistent.impl` 336, which links to `CallSpec.Impl` (consistent-knowledge.md:428, README:1543,2496). The lint flag on `impl` is intentional.
- Drop or keep: `Global.valid` 381, which overlaps `Global.known_valid` 377.
- PERIPHERAL: `known_gwp_run` 453 (consistent-knowledge.md:430, README:1548) and `known_gwp_run_post` 461.
- Vocabulary: "licence" is not in §7.
- Naming: lint5 flags `Claims.global_known` 384.

**PL/Knowledge/ClaimsTotal.lean (171).**
- Class: PERIPHERAL. Verdict: KEEP AND TRIM, or DROP with total correctness.
- Drop: `tvalid_iff` 87.
- Keep for symmetry: `TGlobal.le` 115 and `tknown_coind` 156, which mirror `Claims.Global.le` 373 and `known_coind` 393.

**PL/Knowledge/Positions.lean (202).**
- Class: CURRENT. Verdict: KEEP.
- Unused, but each is a row of the positions table: `fixed_call` 131 (README), `known_consequence` 140 (README; docstring of `Examples/.../Nested.lean:29`), `negative_elim_subWorld` 167 (README) and `mixed_intro_plain` 188.
- `PlainNotKnown.lean:246` refutes a strengthening of `mixed_intro_plain`.

**PL/Knowledge/Replacement.lean (352).**
- Class: CURRENT. Verdict: KEEP AND TRIM: move the `example`s at 325, 332 and 342 out.
- Unused, kept as interface: `flip_flip` 102, `Moves.and` 170, `imp` 177, `persistently` 198, `bupd` 208, `weaken` 225, `comp` 233 and `Claims.Global.negative` 318.
- `and`, `imp`, `persistently` and `bupd` have no counterpart connective in Logic. They exist for third-party fragments: `Link.lean:123` defines `Encoded.and` with no `moves_` lemma.

**PL/Combined/Claims.lean (132).**
- Class: CURRENT ★. Verdict: KEEP AND TRIM.
- The docstring at 16-18 cites Strata, which is not imported. Drop it, or point it to Formula/Import.
- The total section (106-126) and docstring lines 37-39 go with ClaimsTotal.

**PL/Formula/Formula.lean (372).** CURRENT. KEEP AND TIDY: add `Level.plainWp`, and define the shared notation here once. The universes `m` and `x` serve only the syntax part.

**PL/Formula/Code.lean (173).** CURRENT. KEEP AS IT IS.

**PL/Formula/Invariants.lean (215).**
- CURRENT. KEEP.
- Low confidence: the ground level (`MaskAt` 191, `Level.ground` 202) may belong beside `Level` in Formula.lean.

**PL/Formula/Logic.lean (265).**
- Class: CURRENT. Verdict: KEEP AND TRIM.
- Drop `nested` 225.
- `lateChoice` and `cell` (233-250): drop, or keep one form of cell (owner question 6). The `Cl` notation at 219-221 goes with them.
- Edit the docstring at 19-23 and 35-36, the review guide and README:1756.

**PL/Formula/Binders.lean (141).** CURRENT. KEEP. Universes: the single-universe arrangement described in §2.6 point 2.

**PL/Formula/Import.lean (219).** CURRENT. KEEP AND TIDY: use `L.plainWp c` at 120, 133 and 143.

**PL/Formula/Replacement.lean (309).**
- Class: CURRENT. Verdict: KEEP AND TRIM.
- `plainWp` 220 moves out to Formula.lean.
- `moves_lateChoice` 194 and `moves_cell` 200 go with their codes, together with docstring rows 27-28 and 69.
- At 117, use `PredK`.

## 4. Cross-cutting findings

1. **Repeated namespaces and variable blocks:**
   - BIKnowledge has 2 namespace blocks and Support has 4 (with `universe u v` declared four times).
   - Monotone has 3, Antitone 2, Measure 2, and Contracts/Antitone 3.
   - Strata and Stored/Judgment also reopen namespaces.
   - Their siblings use one namespace with sections.
2. **`example`s inside theory files:** `Block.lean:227` and `Knowledge/Replacement.lean:325,332,342`.
3. **A generic helper outside Model/Order:** `Cut.lean:29,32`.
4. **Example data in a theory namespace:** `Contracts/Descent.lean:107-140,328-389`.
5. **Names:**
   - `le_known` and `Global` each name two concepts.
   - `Claims.plain`, `Level.plainWp` and the written-out `L.wp …` are three names for one concept.
6. **Vocabulary outside §7:**
   - "licence" is in current code.
   - "robust", "admissible", "note 2" and "note 3" occur only in legacy or peripheral files.
7. **Data limits:**
   - `simp only`, `example`s and instances escape `usage.tsv`.
   - Four documents are gate-checked, so every drop must carry its document edits.
8. **The layer check:** `scripts/check-layers.py:70,77,125,132` (ProgramLogic/Stored) and 117-119 (Combined may import Contracts) must be updated along with the drops.
9. **The robust definition survives through the regimes.** Monotone, Antitone and Strata are what keep the LEGACY `knownAmong` API alive. Dropping Strata, Regimes/Antitone and 5 declarations of Monotone leaves only the §3 characterization in Robust.

## 5. Questions for the owner

1. **Cut:** §3 calls the cut core, but no kept theorem of the claims, the combination or the syntax uses `knownAt`. Keep it as core, or move it with the regimes?
2. **Contracts (note 3) and the Switch case study:** drop Antitone, Reflection and Descent as legacy? Or keep Antitone and Reflection as the examples' library, without the knowledge bridge?
3. **Total correctness:** keep it as peripheral, or drop it for the review? It is one block: ClaimsTotal, `Combined/Claims.lean:106-126`, `fits_guard`, `guard` and Measure. §6 promises termination.
4. **Blocks:** keep Block, Monotone and BIMonotone with Model/Labels? Or does the formula language supersede blocks?
5. **Robust:** keep only the characterization, or drop it together with the §3 paragraph? Is the README headline about `Robust.sSup` still part of the story?
6. **Closed-language leftovers:** drop `lateChoice`, `cell` and `nested`? Or keep one cell constructor over a Lean type, in the style of `makeCell`?
7. **Strata:** do you agree that levels at ranks plus Formula/Import supersede `knownStrat`? §3 and §6 still name a "stratified" regime.

## 6. Worth keeping beyond the bare theory

**W1. Proof-carrying codes: `Formula.Encoded`, its constructors and its rules. KEEP AND TIDY.**

- **What it is:** `Code.lean:74`, a structure with `form` (the formula), `pred` (its meaning) and `read` (the formula reads as `pred G` at every global `G`).
- **What a user gains:**
  - Without it, a user writes `Form.put Connective.sep (fun | .left => .native (repr r R) | .right => .call E e Q)` and then proves the reading at every node by `L.reduce`, `lift_repr hR` and `L.read_call h`.
  - With it, the same formula is `(Encoded.native R hR).sep (Encoded.call c)`, whose `.pred G` is `R ∗ G c` by `rfl`.
  - For invariants, `p.inv_acc h hE` gives `p.pred G` directly. Without it, the user calls `L.inv_acc p.form G hE` and then rewrites the reading.
- **Inventory** (constructor, location, proof carried, `_pred` lemma, `moves_` lemma):

| Constructor | Location | Proof carried | `_pred` | `moves_` |
|---|---|---|---|---|
| `native R hR` | Code:92 | `lift_repr hR` | Code:98 | Repl:108 |
| `call c` | Code:105 | `L.read_call h c` (`ProgramRank` and `RankLe` found by instance) | Code:112 | Repl:112 (positive claims) |
| `node a o p` | Code:120 | `Level.reduce` plus the children's readings | Code:129 | none, by design: a fragment proves its own, as `moves_inv` does |
| `stated p P h` | Code:139 | `h ▸ p.read`, with `rfl` as the default `h` | Code:146 (not simp) | Repl:117 |
| `claim E e p` | Code:154 (a `Claim`, not a code) | — | — | — |
| `fact` | Logic:142 | via `node (logicAlgebra El)` | Logic:170 | Repl:147 |
| `sep`, `wand`, `disj`, `box` | Logic:146-158 | via `node (logicAlgebra El)` | Logic:174-189 | Repl:151, 157 (flipped), 162, 167 |
| `«forall»`, `«exists»` over binder codes | Logic:162,166 | via `node (logicAlgebra El)` | Logic:193,198 | Repl:171,177 |
| `bigSep` | Logic:205 | recursion on the list | Logic:210 | Repl:182 |
| `existsData`, `forallData` over a Lean type | Binders:108,117 | custom `read` that hides `ULift` (private 90, 97) | Binders:125,130 | Repl:298,292 |
| `Encoded.inv p N` | Invariants:166 | via `node handlesAlgebra` | Invariants:170 | Repl:134 (every polarity) |
| `lateChoice`, `cell` | Logic:233,245 | — | Logic:238,250 | Repl:194,200 |
| `nested` (a theorem) | Logic:225 | — | — | — |

- **Rules on codes:**
  - running: `read_known` Code:86, `execute` Code:159;
  - invariants: `inv_acc`, `inv_alloc`, `inv_alloc_self` (Invariants:114-127), `eval_inv` 178;
  - replacement: `move_read`, `plainWp_claim`;
  - withdraw and deposit: `Level.withdraw`, `deposit`, `positive`, `negative`, `rel_withdraw`, `rel_deposit` (Repl:234-271).
- **What uses it now:**
  - every Formula example and Modules/Queue*;
  - by grep: `plainWp` 60 times, `Encoded.call` 30, `claim` 20, `fact` 15, `execute` 13;
  - the shortest file where it pays off is `Examples/ProgramLogic/Formula/World.lean:145-152` (`pt`, `makeCell`).
- **Size:** about 970 lines.
- **State:**
  - complete and uniform: every constructor has a `_pred` lemma, and every code constructor except `node` (by design) has a `moves_` lemma.
  - not uniform in three places:
    - `existsData` and `forallData` exist in a single universe only;
    - one concept has three names (`plainWp`);
    - three closed-language leftovers remain (`nested`, `lateChoice`, `cell`).
  - Nothing exists for total correctness, by design.

**W2. Instance search for fragments: `FragmentIn` (Formula:147), `AlgebraIn` (241), `Connectives` (Logic:120 and 127) and `Handles` (Invariants:154 and 159). KEEP AS IT IS.**

- **Gain:** `p.sep q` finds the slot and the algebra by itself. Without these classes, each node needs a `FragmentIn` proof and a cast.
- **Uses:** every Formula example. A third-party fragment follows the same pattern in about 25 lines: Link's `Conjunction` (`Link.lean:82-135`).
- **Size:** about 40 lines. **State:** clean and uniform.

**W3. The claims interface that hides the foundations. KEEP AS IT IS (the partial part).**

- **What it is:**
  - `Claims.AtLevel` (Combined/Claims:61), with `fits_global` 97 and `fits_known` 102;
  - discharged once for all formula levels by `Level.atLevel` (Formula:335) and `Level.fits_global` 344, so that `read_call` 349 needs no hypothesis;
  - `Level.Global`, `known`, `wp` and `run` (303-330) hide `Claims.known L.domain ∅`.
- **Before:** examples without it (CallbackTower, CallbackDecoder, TwoLevels, KnotFactorial, StoredTask) prove the five fit fields and call `fits_known` themselves.
- **After:** `Level.ground algebras` gives a level. The user never names `Generated`, `FitsAll`, a cut or a floor.
- **Size:** about 100 lines. **State:** clean.

**W4. The compositional `Moves` lemmas (`Knowledge/Replacement.lean:124-242`, 16 rules). KEEP AS IT IS; move the `example`s out.**

- **Gain:** variance is proved by composing rules, for example `Moves.wand (Moves.claim rfl) (Moves.const X)`, instead of a hand proof of `□ Q ∗ P G ⊢ P G'` for each `P`.
- **Uses:** every `moves_` lemma in Formula, plus Decorator and CellList.
- **Size:** about 120 lines.
- **State:** clean. `and`, `imp`, `persistently` and `bupd` serve third-party fragments.

**W5. Positions (202 lines). KEEP.**

- **What it is:** `Claims.plain` and the rules for a single claim in one position.
- **Gain:** moving between a known claim and the plain weakest precondition needs no polarity.
- **Uses:** Import, Replacement, Formula and five examples. §5 cites it.
- **State:** clean. It complements Replacement; it is not "one of several".

**W6. Bundled monotone and antitone maps: there are none in scope (high confidence).**

- The regimes and contracts take unbundled Props (`Model/Order/Lattice.lean:65,69`).
- `Anchored` is a structure of three inequalities, not a bundled map.
- The only structures in scope that carry Props are covered elsewhere in this report: `Encoded`, `Level`, `Algebra`, `AtLevel`, `Level.Above`, `Polarity.Rel`, `Lattice.Global` and `WCompatible`.

**W7. Levels in one line: `MaskAt` and `Level.ground` (Invariants:191-202), `Level.above` and `above_above` (Import:169,188). KEEP AS IT IS.**

- **Gain:** without them, a user fills in the six fields of `Level` and proves `mask_subset` and `fits_rest`.
- **Uses:** every Formula example (`World.lean:116`, `Link.lean:207`) and ImportReader.
- **Size:** about 60 lines.

**W8. The import rules (`Import.lean:119-149`). KEEP AND TIDY.**

- **Gain:** a closed result of a lower level becomes a known claim above in one step, with no `SubWorld` proof.
- **Uses:** ImportReader uses two of the five rules; the other three complete the set.

**W9. User rules of claims and BI knowledge. KEEP AND TIDY.**

- **What it is:** `Claims.known_intro`, `coind`, `fix`, `pwp` and the `_pure_step` variants (Claims:387-425); BI `known_elim`, `intro`, `coind`, `fix` (BIKnowledge:81-125).
- **Gain:** rules stated in the proof mode instead of lattice inequalities.
- **Needs:** trimming the `gwp_run` family, `Global.valid` and BI `le_known`.

**W10. `same_on_support` and `two_routes` (Support:141,150). KEEP AS IT IS.** They are named in §4 and used by CallbackDecoder and CallbackTower.

**Not worth keeping:**
- **The stored judgment:** the claims supersede it, and `stored_eq_pwp` says it is just `pwp ⊥`.
- **`Encoded.nested`:** superseded by `execute`.
