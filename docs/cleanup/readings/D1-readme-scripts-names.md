# Findings of lane D1: README, scripts, root import file, review guide, names, leftovers

**Method.** Tree `/work/wt/lantana-no-step-index-theory` at `8a4f3bca`. Paths are relative to `no-step-index/` unless they start with `docs/`. Nothing was built and no Lean server was started. Counts come from grep, awk and Python over the sources, `usage.tsv`, `graph.json` and `../naming/lint5.txt`. Use counts from `usage.tsv` are lower bounds, because it misses uses inside anonymous `example` blocks. Every claim below that something is used by nothing was re-checked with grep. **J** marks a judgment (with how sure); everything else is fact.

**Classes.** CURRENT; LEGACY, with its round; PERIPHERAL (= CURRENT BUT PERIPHERAL). The rounds:
- **R1:** first prototype, testing notes 1–3 (2026-12-08).
- **R2:** model / program logic, core / libraries (12-11 to 12-12).
- **R3:** ghost state over any `GF`.
- **R4:** the two foundations separated, with `Combined/` (12-12).
- **R5:** the closed formula language.
- **R6:** the open formula language (12-14).

README text was dated with `git log -S` on each heading.

---

## 1. `README.md` (2498 lines, 36,631 words)

For scale: `docs/two-foundations.md` has 7,155 words, `docs/consistent-knowledge.md` 15,012, and the review guide 8,140. **J (sure):** most of the README either restates two-foundations §2–§6 at greater length or reports the R1 test of notes 1–3. A reviewer needs neither.

### 1.1 Section by section

L = start line, n = lines, w = words.

| L | n/w | Section | Fact | History / false | Repeats | Class | Verdict (J) |
|---|---|---|---|---|---|---|---|
| 1 | 77/807 | Title, intro | "This package tests three proposals in Lantana's `docs/`" (l.3); notes 1–4 (l.5–20); a genealogy of six plan docs (l.53–68); build line (l.74–77) | l.57 and l.62 say the docs "describe the package as it was before" | two-foundations intro | LEGACY (R1 framing; R2–R6 genealogy) | SHORTEN to about 12 lines: what the package is, read two-foundations, review with the guide, the Iris-Lean dependency, build and check |
| 118 | 26 | Layer table | 28 directories with tier, foundation and imports | Same table as `scripts/check-layers.py:102-141` and its header l.7–93 (three copies) | check-layers | CURRENT (R2 tiers + R4) | DROP; point to `python3 scripts/check-layers.py` |
| 160 | 17 | The two foundations | Summary | – | two-foundations §2–§4 | CURRENT | SHORTEN to a 3-line pointer |
| 178 | 103 | Statements that carry the development | 15 items | – | two-foundations §6, guide ★ | CURRENT | KEEP ONE: this or two-foundations §6 |
| 282 | 11/183 | "An hour's reading" | Task-queue path (`TaskQueueCode`, `Lock`, `LockedQueue`, `TaskQueue`, `TaskQueueClient`, `StoredCodeFloor`, `TokenQueue`) | 1aaf7aad (before R4); none of these files is ★; contradicts guide l.15 and two-foundations §6 | – | LEGACY (R1/R2) | DROP |
| 294 | 22 | Other reading paths | Per-topic paths | – | guide | PERIPHERAL | DROP |
| 317 | 28 | Each foundation by itself | The `Foundations/` examples | bd88c814 (R4) | two-foundations "What it gives alone"; guide l.411–412, 476–479 | CURRENT | SHORTEN to 5 lines |
| 346 | 25 | Where each mechanism is shown | Mechanism → example table | – | guide | PERIPHERAL | MOVE to the guide or DROP |
| 372 | 13 | Conventions | Naming, `gwp`/`pwp`, the "two routes" pairs | Pair list misses `main3_spec`/`main3_spec_seq` (`Compose/TaskQueueLock.lean:311,319`) and `Rank.le_refl`/`le_rfl` (`Model/Tower/Rank.lean:51,53`) | `docs/naming.md` | CURRENT | KEEP 3 lines |
| 388 | 87/1268 | The theory in two parts | Model vs program logic; chapter table l.430–452 | b28e335b (R2 rewrite) | two-foundations §1, §6 | LEGACY framing (R2) | DROP |
| 475 | 119/1755 | The core and the libraries | Tiers (rule R5); libraries table l.542–550 | l.560–573 "What changed, and what it costs": "used to argue the opposite design", "now defined", "no longer unfold", "the old definitions are the theorems" | check-layers R5 | LEGACY (R2); the remark "Why tokens and scopes are not `known`" (l.574–) is PERIPHERAL | DROP; move the tokens/scopes remark to consistent-knowledge §2.4 if it is missing there |
| 594 | 26/508 | One scheme | One table: every device as a knowledge | b28e335b (R2) | consistent-knowledge §2.4 (l.308) | LEGACY (R2) | DROP |
| 622 | 9/63 | The logic | `Pred`, the BI instance | – | – | CURRENT | fold into the layout |
| 631 | 35/387 | The tower | – | – | two-foundations §2 | CURRENT | SHORTEN to a pointer |
| 666 | 38/480 | Labels and decoders | – | – | §2 | CURRENT | SHORTEN to a pointer |
| 704 | 73/870 | Ghost state | – | R3 | §2, stratified-ghost-state doc | CURRENT | SHORTEN to a pointer |
| 777 | 10/87 | Cuts | `Model/InvTower/Cut.lean`: the domain of names below rank `b` | A second meaning of "cut"; the glossary has only the knowledge cut | – | CURRENT | rename (§5c) |
| 787 | 26/323 | The floor | – | – | §2 | CURRENT | SHORTEN |
| 813 | 11/83 | Fixed points | `Model/Order/` | **False**: l.818 puts "the calculations of note 2 on lattices of sets" in `Model/Order/`, which has only `Lattice.lean` and `BIFix.lean`; they are in `Examples/Model/Labels/Calculations.lean` (`lfp_jobBody`) | – | CURRENT | FIX |
| 824 | 119/1285 | Knowledge at a cut | – | – | §3, consistent-knowledge §1.2–§1.4 | CURRENT | SHORTEN to a pointer |
| 943 | 71/772 | Regimes | – | – | consistent-knowledge §1.5–§1.6 | PERIPHERAL | DROP from README |
| 1014 | 31/346 | Recursive blocks at a cut | – | – | guide | PERIPHERAL | DROP |
| 1045 | 12/106 | Recursive invariant-protected data | One example | – | – | PERIPHERAL | DROP |
| 1057 | 24/271 | Saved propositions | ★ in guide | R3 | guide l.172 | CURRENT | SHORTEN to 2 lines |
| 1081 | 33/399 | Relational tests | `Model/Contracts` (note 3) | R1 | consistent-knowledge §1.7 | PERIPHERAL | DROP from README |
| 1114 | 52/629 | What the model gives without a program | Limits | – | "What it cannot do" sections | CURRENT | SHORTEN to a list of limits |
| 1166 | 33/406 | Names at run time | Tokens, heap, scopes | – | – | PERIPHERAL | DROP |
| 1201 | 70/883 | The judgment | – | – | §6 | CURRENT | SHORTEN |
| 1271 | 63/729 | Composition | Interfaces form a lattice; `Iface.Sub` by instance search | – | – | CURRENT (usability) | move to "Using the logic" |
| 1334 | 32/364 | Parameters of `pwp` | – | – | – | CURRENT | SHORTEN |
| 1366 | 15/130 | Adequacy | – | – | – | CURRENT | KEEP |
| 1381 | 28/300 | Stored judgments | – | – | consistent-knowledge §2.4 | PERIPHERAL | DROP |
| 1409 | 49/578 | Static interfaces | – | – | consistent-knowledge §1.8 | PERIPHERAL | DROP |
| 1458 | 57/696 | How a resource refers to code | – | R2 framing | consistent-knowledge §2.4 | LEGACY (R2) | DROP |
| 1515 | 178/2317 | A claim of a knowledge fixed afterwards | Claims, positions, replacement | Updated in R6 (f2a1dd26) | §3, §5 | CURRENT | SHORTEN to a pointer |
| 1693 | 163/1983 | A language for the contracts of a rank | Cites `docs/syntax/cris-syntax-plan.md` | a784a4b4 (R6) | §5 (l.278–501) | CURRENT | SHORTEN to a pointer plus a usability paragraph |
| 1856 | 32/342 | Functions with their own specification | – | – | – | PERIPHERAL | DROP |
| 1888 | 37/457 | Handles indexed by propositions | – | 8de0706b (R2) | – | PERIPHERAL | DROP |
| 1925 | 26/288 | Instances known in a scope | – | 8de0706b | – | PERIPHERAL | DROP |
| 1951 | 27/257 | HeapLang | – | – | – | CURRENT | KEEP 6 lines |
| 1978 | 72/8063 | What is confirmed | 66 rows "**Note 1.** … / Note 2 §…"; lines up to 5,367 characters (l.2036) | 0e06e36a (R1) | Axioms `mainTheorems`, guide | LEGACY (R1 test report) | DROP, or MOVE to a dated report in `docs/` |
| 2050 | 127/1777 | What the tests showed: expressivity | "three forms … the eighth form" | R1 | §6 | LEGACY (R1) | DROP |
| 2177 | 63/857 | What the tests showed: usability bullets | No later; ranks need no annotation; `hl_pures` (l.2219–2221); codes by `rfl` (`Encoded.stated`); `CellList.cells_cons`; one-line link `FormulaWorld.Cells.exchange_safe`; `Decorator.moves_contract` | – | §5 "What a user gets" | CURRENT (usability) | MOVE to "Using the logic" (§7c) |
| 2240 | 117/1314 | For the port revision | Port lane, Lantana correspondence table | Cites files that are not in this tree: l.2310 `NoStepIndex/Tower/World.lean on agent/no-step-index-port`, l.2319 `NoStepIndex/Tower/Saved.lean`, l.2333 `Lantana/ProgramLogic/Interface.lean on …-port-trials` | – | LEGACY (port lane) | DROP; keep "Known restrictions" (l.2346–2355, 3 bullets) as limits if those examples stay |
| 2357 | 142/1262 | Layout | Tree (counts 60/39/10/23/94 verified); example import edges (verified against `graph.json`); checks paragraph l.2462–2498 | **False**: l.2489–2498 says every one of the 83 lint findings is "named by the conventions". Not covered: `main3_spec*`, `Rank.le_refl/le_rfl`, `toPred`, `result3`, `TwoClaims.valid`, `PositiveCone.posStep`, `Kernel.stateN/storeN`, `Kernel.LockSched.lockN`. l.2472 "93 … all intended" was not verified (needs a build) | check-layers, guide | CURRENT | SHORTEN to a 25-line tree plus "How to check" |

**Totals by class (words):**
- LEGACY ≈ 12,800 (35%): intro genealogy 726, "An hour's reading" 183, "What changed" 207, "One scheme" 508, "What is confirmed" 8,063, expressivity 1,777, port 1,314, plus the R2 framing sections.
- PERIPHERAL ≈ 4,000 (11%).
- CURRENT ≈ 19,800. **J (sure):** at least 80% of it restates two-foundations or the guide.

**README parts that exist only because of an earlier design:**
- the notes framing (l.3–20) and the doc genealogy (l.53–68);
- "An hour's reading";
- "The theory in two parts";
- "The core and the libraries", including "What changed, and what it costs";
- "One scheme";
- "How a resource refers to code";
- "What is confirmed";
- the expressivity half of "What the tests showed";
- "For the port revision".

### 1.2 A reviewer's README of the clean theory, about 150–200 lines (J, fairly sure)

1. **What it is** (10 lines): one sentence per part (base, ranks, knowledge, combination, syntax layer, HeapLang); the Iris-Lean revision; no step-indexed model is used.
2. **Where to read** (5 lines): two-foundations, then the guide, then consistent-knowledge.
3. **Layout** (25–35 lines): one table, directory → part → one line. It should be printed or checked by `check-layers.py`, not copied by hand.
4. **Main theorems** (20–30 lines): the same list as `Axioms.lean`'s `mainTheorems`.
5. **Using the logic** (30–40 lines): see §7c.
6. **Limits** (10 lines): `no_negative_fixpoint`, `NoUniversalTable`, `not_fits_invP`, and the formula limits of two-foundations §5.
7. **How to check** (15 lines).
8. **Conventions** (5 lines).

---

## 2. Scripts, `lakefile.toml`, the gate

### 2.1 What each script checks (fact)

| Script | Lines | Checks | Can it fail the gate? |
|---|---|---|---|
| `check-all.sh` | 55 | Runs steps 1–6 | – |
| 1 `lake build` (l.26–30) | – | Success line present; no `warning` or `sorry` | yes |
| `check-layers.py` | 420 | R1–R6, VARIANCE, `ONLY_IN`, `INVARIANTS`, `FOUNDATIONS` | yes (l.33) |
| `check-citations.py` + `AllNames.lean` | 186 + 27 | Backquoted names against the environment, `../.lake/packages`, Rocq aliases, keywords. Tags `[Lantana]` names found in `../Lantana` and `../LantanaTest` (l.17–18, 32) | Package comments: **no** (l.39 shows only `tail -1`, exit ignored). README + 3 docs: yes (l.41–42) |
| `check-guide.py` | 81 | The guide lists every file once, with its line count | yes (l.46) |
| `LintAll.lean` | 23 | `#lint only unusedArguments docBlame checkType synTaut unusedHavesSuffices impossibleInstance nonClassInstance`; 5 intended findings | **no** (l.49: output piped to `grep`, no `fail=1`) |
| `Axioms.lean` | 111 | Declared axioms; axioms of 97 closed theorems (name contains `safe`, `adequacy` or `soundness`) and 54 `mainTheorems` | **no** (l.52; the file only calls `logInfo`, l.98–111) |
| `lakefile.toml` | – | `packagesDir = "../.lake/packages"`; iris pinned; `autoImplicit false`; `linter.missingDocs false`; `linter.omit false`; one `lean_lib`, theory and examples together | – |

The guide (`docs/no-step-index-review-guide.md:40-50`) says the gate "runs six checks" and that Axioms "establishes" there is no axiom. Only four of the six can fail.

### 2.2 Rules of `check-layers.py`

| Rule | What it checks | Class | Note (J) |
|---|---|---|---|
| R1 | Model reaches no program logic or language | CURRENT if the split stays (R2 origin) | keep |
| R2 | ProgramLogic reaches no HeapLang; every module except Coinduction reaches `Iris.ProgramLogic.Language` | R2 | keep if the split stays |
| R3 | HeapLang reaches Iris HeapLang | R2 | trivial |
| R4 | `Examples/Model` uses no language; `Examples/ProgramLogic` does | R2 | keep only if the examples keep this split |
| R5 tiers (TABLE column 1; `INVARIANTS` l.147) | A core directory imports only core (plus `Model/Inv`, `Model/InvTower`) | **LEGACY (R2)** | Calls `ProgramLogic/Knowledge` (claims, replacement) and `Combined/` "library" while `ProgramLogic/Level` is "core" (TABLE l.123–133). Two-foundations has no such tier. Drop the tier column, keep the foundation column |
| VARIANCE (l.189–191, 396) | No `Monotone`/`Antitone`/`Mono` hypothesis in `Model/Knowledge` | CURRENT (R4) | keep |
| R6 (markers l.151–152) | Each directory uses exactly its foundation | CURRENT (R4/R6) | keep |
| `ONLY_IN` + `FOUNDATION_OF` (l.143–153) | `Coinduction/Closing.lean` alone imports `Model/Knowledge` and counts as knowledge inside a common directory | CURRENT; a layout wart | Moving `Closing.lean` (47 lines, the guard) into `ProgramLogic/Knowledge/` would remove both special cases (fairly sure; check its importers) |
| `LISTED` + `FOUNDATIONS` (l.154–188) | 25 example modules by name, each with its foundation | CURRENT | shrinks with the examples |
| Header prose (l.7–93) | Restates the whole table | duplicate | drop the prose table |

### 2.3 Other lists

| Item | Class | Note (J) |
|---|---|---|
| `[Lantana]` tagging and the `LANTANA` paths in `check-citations.py` | LEGACY | drop with the comparison tables |
| Rocq aliases (l.48, 137) | LEGACY-ish (R1) | drop when the tables in `Model/Contracts/Reflection.lean:5-53` go |
| "93 intended" findings in comments | Mostly LEGACY: Rocq PoC names, 2 Lantana names, 4 CRIS names (`ProgramLogic/Formula/Formula.lean:25`) | after the cleanup this step can gate on 0 findings |
| LintAll's 5 intended findings: `invP` (theory); `NodeInvariants.isNode`; `SavedExamples.ExclPtr.mprop`, `AuthPtr.mpropAuth`, `AuthPtr.mprop` | CURRENT | make the step gate on exactly this list |
| Axioms "closed" by name pattern (97: 18 theory, 79 examples) | CURRENT | shrinks with the examples |
| `mainTheorems`, 54 names typed by hand, including `instHeapG`, `instTokenG`, `Flat.instRegistry` | CURRENT | make it the README's list of main theorems; drop the instances from it |

### 2.4 Is the gate right? (J, sure)

The six kinds of check are right, but two of them cannot fail. A clean gate:
1. build;
2. layers (R1–R4 if the split stays, R6, VARIANCE; no tiers);
3. citations in docs **and** in comments, gating, with 0 expected findings;
4. guide;
5. lint, gating on an exact list;
6. axioms, gating on `declared = 0` and an empty `bad` list;
7. optionally, the repository naming lint with an allow-list.

---

## 3. Root import file `NoStepIndex.lean` (299 lines)

**Facts.**
- No copyright header and no module docstring. It imports exactly the 226 modules.
- Groups: "The model, its core" (l.1), "its libraries" (l.31), the model's combination (l.77), "The program logic, its core" (l.83), "its libraries" (l.112: Stored, **Knowledge/claims/replacement**, Tokens, Scoped), combination (l.125), formula (l.130), instance (l.141), then the examples (l.153–299) in the same file.

**Judgments.**
- The grouping is R2's frame. It puts claims and replacement next to tokens and scopes as "libraries" (sure).
- l.120 "a table of tokens is a consistent knowledge" and l.105 "the licence of a knowledge in the tower" use R2's "every device is a knowledge" wording.
- Theory and examples share one root and one default target, so the theory cannot be built alone. Proposal (owner's call): a theory root ordered base → ranks → knowledge → combined → syntax → instance, plus an examples root.
- The order within groups differs from the guide (e.g. Contracts sits after InvTower here). Use the guide's order everywhere.

---

## 4. Review guide (666 lines, 228 file rows)

**Verified.** Every file is listed once. The order is bottom-up (no row imports a later row). There are 20 ★ rows with 4,905 lines (the guide says "about 5,000", l.15), and they match two-foundations §6.

| Row | Problem (fact) | Fix (J) |
|---|---|---|
| l.10–11 | Cites plan docs (`cris-syntax-plan.md`, `lantana-cris-syntax.md`) | drop, or one history line |
| l.40–50 | Says six checks "establish"; two cannot fail | fix with the gate |
| `NSet.lean` l.181 | "Lemmas on sets of names." | say what for (masks) |
| `Reflection.lean` l.153 | "Reflection of tests; pairs of fixed points." | says nothing (an R1 PoC file) |
| `Model/Contracts/Descent.lean` l.154 | "Stratification, and descent along a projection." | says little |
| `Tactics.lean` l.385 | "The tactics of the examples." | list the tactics (see §7) |
| `Smoke.lean` l.627, `SwtchRoutine.lean` l.629 | "Smoke tests", "The switch as a routine." | example rows |
| `Model/Order/MixedFixpoint` l.418 | "no library imports it": `Examples/.../Compose/MixedFixpoint.lean` imports it | fix |
| `Compose/MixedFixpoint` l.501 | "A note." | says nothing |
| `Calculations.lean` l.440 | "for the note on positive recursion" | R1 vocabulary |
| `NegativeFixpoint.lean` l.405 | "No proposition is a wand from itself"; the actual statement is that no `P ⊣⊢ □(P -∗ False)` | make it precise |
| `Logic.lean` l.364 | Lists `Encoded.nested` as a code; it is a theorem (`ProgramLogic/Formula/Logic.lean:225`) that nothing uses (checked by grep) | fix the row |

**J.** "Bottom-up with a short remark" holds for the order, but about 12 remarks say nothing the file name doesn't. The ★ marks are right for the theory; no usability file is ★.

---

## 5. Names and namespaces

### 5a. The 83 naming-lint findings, by rule

| Rule | n (theory / examples) | Where | J: convention or debt |
|---|---|---|---|
| Prop-valued definition in lowerCamelCase | 58 (9 / 49) | Examples/Model/Contracts 40, Kernel 3, others. Theory: `Lattice.allTests` (`Model/Contracts/Reflection.lean:63`); `descendOp`, `fibreTest`, `image`, `wfSolution` (`Model/Contracts/Descent.lean:424,216,153,73`); `passes`, `preimage` (`Antitone.lean:185,204`); `prodAdm` (`Model/Regimes/Strata.lean:34`); `toPred` (`Model/Tower/World.lean:85`) | Lattice sets and tests follow a documented convention (README l.382–384). False positives: `toPred` (a coercion), `Kernel.stateN/storeN`, `LockSched.lockN` (masks, the `fooN` form). Debt: `TaskQueueLock.result3`, `TwoClaims.valid`, `PositiveCone.posStep`. Most of the 49 go away with the examples |
| Same statement as another declaration | 19 in 8 groups (2 / 17) | `main3_safe`/`_labels`/`main3S_safe`; `main3_spec`/`_seq`; `main_safe`/`main_static_safe`; `decr_spec`/`_coind`; `mainT_safe`/`mainS_safe`; `Cells.exchange_safe`/`CallbackFlat.demo_safe`; `wrapper_run_plain`/`_known`; `factorial_result`/`KnotFactorial.main_result`; `Rank.le_refl`/`le_rfl` (`Rank.lean:51,53`) | The README calls them deliberate "two routes", except two pairs. `le_refl`/`le_rfl` is Mathlib's explicit/implicit pair. The example pairs are debt once one route per statement is kept |
| `N`-suffix namespace constant | 3 (1 / 2) | `Name` (`Model/InvTower/Registry.lean:35`), `PositiveCone.Nonneg/Nonpos` | false positives |
| Beside the family | 2 (2 / 0) | `Lattice.generated_known` (`Model/Knowledge/Knowledge.lean:69`), `Claims.global_known` (`ProgramLogic/Knowledge/Claims.lean:383`) | documented; mild debt |
| Word `impl` | 1 (1 / 0) | `Claims.Consistent.impl` (`Claims.lean:330`) | debt (`docs/naming.md` says `imp`) |

**J.** After the example cut about 12 findings remain, all in the theory. An allow-list of those would make the naming lint gating.

### 5b. Namespaces (`usage.tsv`: 5,151 declarations, 106 top-level namespaces; 50 only in the theory, 56 only in examples, 3 in both)

| Namespace | Decls | Directories | J |
|---|---|---|---|
| root `NoStepIndex` | 1012 | 25 directories (`ProgramLogic/Judgment` 225, `Model/Tower` 159, `Model/InvTower` 97, `Model/Ghost` 94, `HeapLang` 79, …), including 4 example files at root: `Basics/NegativeFixpoint`, `Order/MixedFixpoint` (9), `Tokens/NoUniversalTable` (5), `Compose/MixedFixpoint` | convention for the theory; debt for the 4 example files |
| `Lattice` | 531 | `Model/Order` 134, **`Examples/Model/Contracts` 120**, `Model/Contracts` 112, `Model/Knowledge` 67, `Coinduction` 50, `Regimes` 44, `Combined` 4 | Order theory plus the order-level knowledge in one namespace is deliberate. Debt: examples declare into it (RelationalTests, Switch's `Lattice.CertRegistry`, `Lattice.Shell`) |
| `Formula` | 134 | Theory 131; `Examples/ProgramLogic/Formula/Link.lean` 3 (`Formula.Encoded.and`, `read_and`) | debt |
| `CallSpec` 101, `Claims` 82, `Pred` 65, `World` 54, `HasRank` 53, `Reshape` 52, `Iface` 51, `NSet` 42, `Rank` 42, `Flat` 39 | – | 1–3 related directories each | fine |
| `HCell` 34, `Cell` 22, `RCell` 12 | – | Heap, Inv, Tokens | the names don't say which kind of cell; mild |
| `HeapCam`, `RegCam` | 27, 29 | Heap, Tokens | "Cam" is Rocq-Iris vocabulary; mild |
| `HasRankTest` (`Model/Tower/HasRank.lean:216-411`, 196 lines, 21 `example`s), `InvFamTest` (`Model/Tokens/InvFam.lean:256-339`) | 4, 2 | tests inside theory files | MOVE out (sure) |

**Example namespaces are mixed:**
- file name: `Lock`;
- file + `Examples`: `LookupExamples`, `LabelSumExamples`, `SavedExamples`, `NestedExamples`;
- directory + file: `Foundations.CallbackFlat`, `FormulaWorld.Cells`, `Modules.Queue`;
- one namespace over several files: `TaskQueue` over 4 files, `Closures` over 3, `Kernel.LockSched` over 2;
- four different forms inside `Examples/ProgramLogic/Formula/`.

**J:** use `<Dir>.<File>` for the examples that stay.

### 5c. File and directory names that are real obstacles (J)

| Name now | Problem | Proposal |
|---|---|---|
| `Model/InvTower/Cut.lean` vs `Model/Knowledge/Cut.lean` | Two concepts under one name: the domain of names below a rank, and knowledge at a cut | rename the first (e.g. `Domain.lean`) |
| `Model/Contracts/` | Holds anchored fixed points and descent; "contract" also means the contracts of a rank, and there is `Modules/Contracts.lean` | rename (e.g. `Model/Anchored/`) if kept |
| `Model/Labels/` (blocks) vs `Model/Ghost/Labels.lean` (labels and decoders) | one word, two contents | rename the directory to `Model/Blocks/` |
| `ProgramLogic/Level/` vs `Formula.Level` | "level" has two meanings | owner's call; at least make the glossary say which |
| `Model/Inv` + `Model/InvTower`; files `HeapTower.lean`, `TokensTower.lean`, `Inv/Flat.lean` | "Tower" is used both as a directory suffix and as a file suffix | pick one form |
| `Instance.lean` ×4 (`Model/Logic`, `Model/Scoped`, `ProgramLogic/Scoped`, Switch) | the name says nothing | e.g. `Model/Logic/BI.lean` |
| Single-file directories: `Model/Saved`, `Model/Scoped`, `ProgramLogic/Scoped`, `ProgramLogic/Stored`, `ProgramLogic/Tokens` (`Table.lean`, 63 lines) | a directory for one file | merge or flatten |

**Not obstacles:** `Judgment.lean` ×3, `Adequacy.lean` ×4, `Invariants.lean` ×3; their directories qualify them.

**Path citations in comments use three forms:** 516 `NoStepIndex/…`, 296 `Model/…`, 74 bare `File.lean`. Pick one.

---

## 6. Leftovers in the Lean sources (226 files)

**History and comparisons:**
- **"## What was awkward" sections:** 13 example files (Examples/ProgramLogic: Knowledge 4, Contracts 2, Basics 2, Static 1, Labels 1; Examples/Model/Labels 1; plus `Ghost/Saved`, `StoredUpdate`, `SlotContract`).
- **"note 1–4":** 50 hits in 26 files. The 12 theory files are `Model/Order/Lattice`, `Model/Tower/Fits`, `Model/Inv/WSat`, `Model/Inv/FUpd`, `Model/Labels/Block`, `Model/Combined/Block`, `Model/Combined/Descent`, `Model/Contracts/{Antitone,Descent,Reflection}`, `ProgramLogic/Judgment/World` and `ProgramLogic/Judgment/Total/Judgment`.
- **Comparisons with other developments:**
  - Rocq PoC: 20 hits in 6 files, including a Rocq→Lean table at `Model/Contracts/Reflection.lean:5-53` and `Model/Logic/Pred.lean:20`.
  - "the seed": 19 hits in 3 files (`Reflection.lean:29,39,43,44,53`; `RelationalTests.lean:97`).
  - Lantana: 7 hits (`Examples/ProgramLogic/Library/TaskQueue.lean:5,106`, which has a comparison table; `TaskQueueClient.lean:29,34`).
  - CRIS: 3 hits (`Formula.lean:25`, external path).
  - "step-indexed": 7 hits in 4 files.
- **Experiment wording:** `Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean:9-10` ("after the experiment of `docs/syntax/lantana-cris-syntax.md`"); `Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean:14` ("A claim is now a pair"). Other hits for was/old/now are ordinary domain words (a sample of about 60 was checked).

**Citations:** 59 citations of `docs/` in 52 files; every cited path exists. The only missing files are README l.2310, 2319, 2333 and the external CRIS path.

**`set_option` (22 uses):**
- `hygiene false in`, 13 in the theory, all for a repeated `local notation` (`Fm`, `Cl`, `Know`, `PredK`): `Formula/Code.lean:59,63,67`, `Binders.lean:85`, `Logic.lean:135,219`, `Formula.lean:209,213,217`, `Replacement.lean:94,98`, `Invariants.lean:64,68`.
- `hygiene false in`, 5 in examples: `Client.lean:81`, `Link.lean:118`, `NoRewriteUnderHandle.lean:66,70,74`.
- `synthInstance.checkSynthOrder false in`: `Model/Tower/Floor.lean:307`, `HeapLang/Reshape.lean:174`.
- `linter.heapLang.freeVars false`: `NodeInvariants:174`, `ContinuationInvariant:347`.
- **J:** one scoped notation would likely replace the 13 theory blocks (unsure about elaboration details).

**Other:**
- No TODO, FIXME, sorry, admit or axiom markers.
- Lines over 100 characters: 229. Theory: `ProgramLogic/Judgment` 36, `Level` 11, `Stored` 10. Examples: Static 37, Tokens 36, Library 34. Longest: `MeasuredUpdate.lean:44` (147), `Closures.lean:71` (143).
- Copyright headers: 0 of 226 Lean files; the scripts have them.
- Module docstrings: all 226 files have one.

---

## 7. Worth keeping beyond the bare theory (usability)

### 7a. Where usability is told now

**README:**
- "Composition" l.1271–1333;
- "The floor" l.799–800 (`imodintro` by instance search);
- "The tower" l.649–652 (`HasRank`);
- "HeapLang" l.1957–1958;
- the usability bullets l.2177–2238;
- the formula section l.1693.

**Elsewhere:**
- two-foundations §5 "What a user gets" (`docs/two-foundations.md:401-426`);
- guide rows `HasRank` l.104, `RankLe` l.105, `Floor` l.106, `Iface` l.264, `CallSpec` l.265, `Code` l.363, `Logic` l.364, `Binders` l.365, `Invariants` l.366, `Reshape` l.382, and `Tactics` l.385, which is empty.

**J (sure):** usability is buried. Half of it sits in a section titled as a test report, and no usability file is ★.

### 7b. Inventory

Users are given as theory / example users / example modules, from `usage.tsv` (lower bounds) or grep.

**Proof-carrying structures and smart constructors**

| Item | Proof fields | Constructors | Used by | Class / verdict (J) |
|---|---|---|---|---|
| `Formula.Encoded` (`ProgramLogic/Formula/Code.lean:74`) | `form`, `pred`, `read` | `native` (:92, takes `Fits r R`); `call` (:105, side conditions `[ProgramRank…][RankLe s (Rank.succ r)]` by instance search); `node` (:120); `stated` (:139, `h : p.pred = P := by rfl`); `claim` (:154); in `Logic.lean:142-166` `fact/sep/wand/disj/box/forall/exists`, plus `bigSep` :205, `lateChoice` :233, `cell` :245; in `Binders.lean` `existsData` :108, `forallData` :117; `Encoded.inv` (`Invariants.lean:166`) | `Encoded` 53/80/15; `call` 6/27/13; `fact` 1/27/11; `claim` 2/16/10; `stated` 1/11/9; `sep` 2/11/7; `box` 2/8/6; `existsData` 1/6/5. No example uses `lateChoice` or `Encoded.cell`; nothing uses the theorem `nested` (grep) | CURRENT (R6). **KEEP AND TIDY.** This is the main usability development. Before: state a formula and its meaning, then prove the reading. After: `Encoded.sep (.fact ..) (.call ..)`, with the reading by construction or `rfl`. Tidy: one scoped notation; drop `nested`, and show `lateChoice`/`cell` in an example or drop them |
| `Algebra` (`Formula.lean:178`), `Level` (:190: `mask_subset`, `fits_rest`), `Level.Above` (`Import.lean:80`) | – | `logicAlgebra` (`Logic.lean:98`), `handlesAlgebra` (`Invariants.lean:148`), `Level.ground` (:202), `Level.above` (`Import.lean:169`), `Level.promote` | formula examples | CURRENT; KEEP |
| `Iface` (`ProgramLogic/Judgment/Iface.lean:35`, field `mono`) | `mono` | `∅`, `∪`, `Iface.const`, `CallSpec.iface` (`CallSpec.lean:64`), `Iface.family` (`Licence.lean:77`; used only inside `Licence.lean`) | 345/345/81; `CallSpec.iface` 46/56/24 | CURRENT; KEEP |
| `CallSpec` (`CallSpec.lean:38`) | `mono`, wand, `not_value`, `mask_mono` | `∅`, `∪`, `CallSpec.family` (`Licence.lean:155`), `Claims.runSpec` (`Claims.lean:123`) | 83/90/14 | CURRENT; KEEP |
| `Pred` (`Model/Logic/Pred.lean:30`) | upward closure | – | everywhere | CURRENT (base) |
| `SubBlock` (`Model/Labels/Block.lean:57`), `Block.Cut` (:95) | – | `SubBlock.sum/empty` (`OpenBlock.lean:59,65`); `Block.Cut.top/least` (`Model/Combined/Block.lean:97,104`) | no example uses `Block.Cut` (grep) | PERIPHERAL; a generality that nothing instantiates |
| Replacement rules: `Moves`, `Polarity`, `Claims.withdraw/deposit`, `Level.withdraw/deposit` (`ProgramLogic/Knowledge/Replacement.lean`, `Formula/Replacement.lean`) | – | `Moves.comp`, `moves_inv`, `move_read` | `Level.withdraw/deposit` used only by `Decorator.lean:158,169`; no example uses `Moves.comp`, `moves_inv` or `move_read` | CURRENT (R6); KEEP, but barely exercised: `Decorator.moves_contract` is the one demonstration |

**Side conditions by instance search** (example users / modules)

| Class | Discharges | Users | Verdict |
|---|---|---|---|
| `HasRank` (`Model/Tower/HasRank.lean:54`; 45 theory instances over the connectives) | `P` fits at `r` | 192 / 40 | KEEP AND TIDY (move `HasRankTest` out) |
| `RankLe` (`RankLe.lean:37`), `RankEq`, `FitsBelow` (:93) | rank comparisons | 25/15; 10/2 | KEEP |
| `Stratified` (`Model/Ghost/Labels.lean:63`), `LabelGS` | decoder side conditions | 39/22; 289/30 | KEEP |
| `InvIn` 631/51, `HeapIn` 721/46, `TokenIn` 207/17, `GhostIn` 48/8, `LabelIn` 27/4, `BaseIn` | a component is in `GF` | – | KEEP (`TokenIn` is PERIPHERAL) |
| `MaskBelow` (`Model/InvTower/Cut.lean:184`) | mask inclusion | 0 in the data; `Basics/Nested.lean:48` says it is found by instance search for `cut a` (uses through instance search are invisible to grep; unsure) | KEEP |
| `Iface.Sub` 105/25, `Composable` 15/7, `PersFrame` 17/5, `MaskMono`, `NotValue`, `KeepsNames`, `CallSpec.FirstOrder` 7/5, `CallSpec.FitsAt` 23/8, `Iface.FitsAt` 31/4 | interface side conditions | – | KEEP |
| `ProgramRank` 18/12, `FragmentIn` 14/3, `AlgebraIn` 9/3, `Connectives` 18/5, `Handles` 4/4 | installation of the formula layer | – | KEEP (R6) |
| `Reshape` (`HeapLang/Reshape.lean:41`, 50 instances) | evaluation contexts | through the tactics | KEEP |
| `SubBlock.IsFixedPoint`, `SubBlock.Solves` 14/2 | blocks | – | PERIPHERAL |
| Proof-mode instances `fromModal/elimModal/fromAssumption/intoWand/intoSep/intoExists/intoOr/intoPure_floor` (`Model/Tower/Floor.lean:298-334`); `fromSep/Or/Exists_fupd` (`Model/Inv/FUpd.lean:298-`) | `imodintro` and `imod` through `floor` and `fupd` | `imodintro` 233 uses in 62 files; `imod` 389 in 66 | KEEP (sure) |

**Tactics, notations, simp sets** (`HeapLang/Tactics.lean`, `HeapLang/Basic.lean`; uses / files in examples)
- KEEP: `hl_pures` (:165) 371/46; `hl_bind` (:196) 268/50; `hl_rec` (:148) 114/35; `hl_value` (:203) 57/33; `hl_pures_to_closure` (:191) 37/5; `hl_pure` (:162) 35/13; `hl_norm` (:107), with the 25-lemma `HeapLangSimp` set, 26/14.
- KEEP AND TIDY: `hl_pure_step` (:136) 7/6 and `hl_rec_release` (:157) 5/3. They overlap the tactics above.
- `hl_strict` (elab, :126): no example uses it. NOT WORTH KEEPING unless an example uses it.
- `hl_closure_guard` (:173): used only inside `hl_pures_to_closure`; make it internal.
- Notations `↦` (`Basic.lean:63`, 293/55), `↦{q}` (3 uses), `↦#` (12/4); the scoped lattice notations `⊥ ⊔ ⊓` (`Model/Order/Lattice.lean:108-110`); `⊥ => noHyp` (`Judgment.lean:46`): KEEP.
- `@[simp]` in the theory: Formula 16, Tower 7, Ghost 4, Tokens 4, Labels 2, others 1 each.

**Interfaces that hide a foundation, and closed adequacy:**
- `Iface`/`CallSpec` with `Claims.runSpec`: a client calls a claim without naming a knowledge.
- `Encoded.call` and `Level.Above`: contracts at a rank with no knowledge in view.
- HeapLang adequacy (`HeapLang/Adequacy.lean`, `pwpAt_adequacy`): closes a proof at the empty heap.

All of these are CURRENT; KEEP. `HeapLang/TokensAdequacy.lean` and `HeapLang/Scoped.lean` serve PERIPHERAL libraries.

**Older and newer developments doing the same job (J, fairly sure):**
- For contracts of one rank, `Encoded` codes (R6) are the user-facing tool; labels and decoders (R2/R3) stay as the model mechanism.
- For instances known afterwards, static tables and `InTable` (R2) compete with claims plus replacement (R6). The owner decides.

### 7c. What a cleaned README says about usability (about 35 lines)

A section "Using the logic", each point naming its shortest example:
1. No later: the Iris-Lean proof mode applies (`imodintro` and `imod` through `floor` and `fupd`).
2. Ranks are found, not written: `HasRank`, `RankLe`, `FitsBelow` and `Stratified` by instance search.
3. Contracts of a rank are codes: `Encoded.fact/sep/wand/box/forall/exists/call/claim/stated`, `existsData`, `Encoded.inv`; the reading holds by construction or by `rfl`.
4. Interfaces compose: `∅`, `∪`, containment by instance search; a one-line link (`FormulaWorld.Cells.exchange_safe`).
5. Replacement by polarity (`Moves`, withdraw/deposit), shown by `Decorator.moves_contract`.
6. The HeapLang tactics, one line each.
7. Adequacy closes at the empty heap.

---

## 8. Cross-cutting findings (J unless marked)

1. The README is three documents in one: an R1 test report, an R2 design document, and a restatement of two-foundations. By words it is about 35% LEGACY and 11% PERIPHERAL, and the rest duplicates other docs. A README of about 200 lines would lose nothing a reviewer needs (sure).
2. The layer table exists three times (fact). The reading order exists four times, and "An hour's reading" disagrees with the others (fact).
3. The core/library tier (R5, the root file's groups, "The core and the libraries") is R2's frame. It ranks the knowledge foundation's program logic as a library (sure).
4. Two of the six gate checks cannot fail (fact).
5. Most naming findings, R1 vocabulary, comparison tables, "What was awkward" sections and long lines are in examples. The theory has about 12 naming findings, 13 `hygiene false` blocks, 2 test namespaces and 12 files that cite notes.
6. Usability is substantial and CURRENT, but no document presents it as such.

## 9. Questions for the owner

1. Keep the Model / ProgramLogic split (R1–R4), or lay the package out by part? Drop the core/library tier (R5)?
2. One `lean_lib` and root for theory and examples, or separate theory and examples roots?
3. Move `ProgramLogic/Coinduction/Closing.lean` (the guard) into the knowledge directory?
4. Which "two routes" pairs stay?
5. Are tokens, scopes, static interfaces and handles, stored judgments, regimes, relational tests (`Model/Contracts`) and recursive blocks part of "the theory"?
6. Remove the notes 1–4 vocabulary and the comparison tables (Rocq PoC, Lantana, CRIS) from the sources, keeping design history only in `docs/`?
7. One form for path citations in comments?
8. Copyright headers on the Lean files?
9. Make lint and axioms gating, and add the naming lint with an allow-list?
10. Rename the obstacles of §5c (`InvTower/Cut`, `Model/Contracts`, `Model/Labels`, the two meanings of "level")?
