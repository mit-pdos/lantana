# Findings D2: the documents (`docs/`, `README.md`, `NOTICE`)

Tree: `/work/wt/lantana-no-step-index-theory` at `8a4f3bca`. Paths are relative to it, except paths that start with `Model/`, `ProgramLogic/` or `Examples/`, which are relative to `no-step-index/NoStepIndex/`. "Fact" means read in the files or computed; "Judgment" means my recommendation.

The rounds, from the brief's second addition:

| Round | What it did | Date |
|---|---|---|
| R0 | the first prototype | to 2026-12-11 |
| R1 | model / program logic | 2026-12-12 |
| R2 | ghost state over any `GF` | 2026-12-12 |
| R3 | two separate foundations with `Combined/` | 2026-12-12 |
| R4 | the closed formula language | 2026-12-14 |
| R5 | the open formula language with fragments, algebras, replacement (current) | 2026-12-14 |

## Summary

**Main findings**

- **What `docs/` holds:** 44 Markdown files (the brief said 41), 4 zip archives (1.07 MB), and `docs/ghost-state-check/`.
  - 19 of the Markdown files belong to the main library: 7,653 lines, NOT IN SCOPE.
  - The other 25 are about the prototype.
  - The root `README.md` never mentions `no-step-index/`.
- **The 25 prototype documents:**

  | Kind | Files | Lines |
  |---|---|---|
  | current references | 3 | 1,773 |
  | the owner's inputs (notes 1–3 and the xv6 proof of concept, R0) | 4 | 725 |
  | the owner's proposals for R3, R4, R5 (with evidence archives) | 3 | 1,433 |
  | agent-written plans, handoffs, digests, reports (R0–R5) | 12 | 4,776 |
  | port-lane documents | 3 | 2,565 |

  - 10 of the agent-written documents are byte-identical on `agent/no-step-index-port`, and so are `ghost-state-check/` and `separate-foundations/`. Dropping them here loses nothing.
- **The three current references are accurate against the code.** Every cited name resolves; every file size, line count and layer count (46/32/19/12) is exact. Three defects:
  - `two-foundations.md:22` sends "the proofs (ghost state)" to the R2 design document. That document was written before the redesign, speaks of the R1 package as "today", and uses dead names.
  - `consistent-knowledge.md` labels the formula language "§3" in 6 places, but its §3 is Related work.
  - `no-step-index/README.md:67-68` tells the reader to read an R0 digest first, which contradicts its own `:50`.
- **Duplication:** the layer table appears 4 times, positions/replacement 3 times, the layout 3 times, the combination 2 times, "what is not here" 2 times. README "Design" is a third full account of about 1,600 lines.
- **Legacy passages in the current documents:**
  - `consistent-knowledge.md:353` ("What it costs") argues the R1 choice against the R0 design.
  - `consistent-knowledge.md:344` and `:347` say "stays", which tells history.
  - `consistent-knowledge.md:11` and `:244` cite note 1 as "the" stratified model; R2 replaced that model.
  - `two-foundations.md:22`, the R2 pointer above.
- **`docs/ghost-state-check/` is built by nothing.** Its 26 Lean files are 9 byte-identical duplicates of package files, 15 older versions and 2 orphans. DROP it.
- **Citations from Lean into `docs/`:** 62 lines, 63 citations. 35 of them cite the owner's notes 1–3 and the xv6 proof of concept by path, and 44 more lines cite the notes by number ("note N"). The gate does not check that a cited document exists.
- **Worth keeping beyond the bare theory:** the reasons for the usability developments are written down only in records, so they have to be merged before those records are dropped:
  - why the meaning of a code is a field and not an index;
  - why codes are built together with their reading proof (the before/after);
  - the extension policy;
  - the four roles of users.

  Also, `HasRank` and `RankLe` (a rank found by instance search) are mentioned in neither `two-foundations.md` nor `consistent-knowledge.md`.

**Counts of verdicts**

| Verdict | Count | What |
|---|---|---|
| KEEP | 2 | `two-foundations.md`, the review guide |
| KEEP AND TRIM | 1 | `consistent-knowledge.md`, 15k → ~10k words |
| MERGE, then drop or record | 2 | `stratified-higher-order-ghost-state.md`, `syntax/cris-syntax-plan.md` |
| KEEP AS RECORD (owner decides) | 7 | the owner's notes 1–3, the xv6 proof of concept (md + zip), the R3/R4/R5 proposals |
| DROP | 15 Markdown files (~9,000 lines), 3 archives (1.05 MB) | records, digests, port-lane documents |
| DROP | `ghost-state-check/` | 34 files, 6,576 lines |
| NOT IN SCOPE | 19 | main-library documents |

The proposed reading set:

| # | File | Target size |
|---|---|---|
| 1 | `no-step-index/README.md` | ≤ 200 lines (from 2,498) |
| 2 | `docs/two-foundations.md` | ~600 lines |
| 3 | `docs/consistent-knowledge.md` | ~350 lines |
| 4 | `docs/no-step-index-review-guide.md` | ~350–450 lines |

**Questions for the owner** — the full list is at the end. In short:
1. Notes 1–3 and the xv6 proof of concept: keep them as records with the code's citations, or keep provenance in the README only?
2. The R3–R5 proposals and their archives: keep as records, or rely on git history? One archive contains xv6-licensed files that `NOTICE` does not mention.
3. Where should the prototype's documents live: `docs/` or `no-step-index/docs/`?
4. Does foundation 1 get its own short paper note?
5. Which libraries count as "the theory"? This decides about 3,000 words of `consistent-knowledge.md`.
6. Keep or drop `cris-syntax-plan.md` after merging it?

---

## 0. Counts (facts)

- **`docs/`:**
  - 44 Markdown files (38 at top level, 6 in subdirectories).
  - 4 zip archives (1.07 MB).
  - `docs/ghost-state-check/`: 34 files (26 `.lean`, 2 `.py`, 1 `.sh`, 4 `.txt`, 1 `.md`), 6,576 lines.
  - 81 tracked files in all.
- Of the 38 top-level Markdown files, 19 are documents of the main library (`Lantana/`, 7,653 lines) and 19 are about the prototype. All 6 in subdirectories are about the prototype.
- **Prototype documents by kind (lines):**
  - current references: 3 files, 1,773 lines;
  - the owner's input notes 1–3 and the xv6 proof of concept: 4 files, 725 lines;
  - the owner's proposals for R3, R4, R5: 3 files, 1,433 lines;
  - agent-written plans, handoffs, digests, reports: 12 files, 4,776 lines;
  - port-lane documents: 3 files, 2,565 lines.
- **The root files:**
  - The root `README.md` (210 lines) does not mention `no-step-index/` or any prototype document. Its "Documents" list (`README.md:139-181`) lists only main-library documents.
  - `NOTICE` (76 lines) has one prototype section, CRIS-lean (`NOTICE:60-76`). It is current: keep it.
- **Authorship:** notes 1–3, `xv6-switch-poc.*`, `separate-foundations/*` and `syntax/lantana-*` were committed by the owner with no co-author line (`4f519638`, `5bbf402f`, `89c0d5f0`, `da1b1c5d`, `d3f04a26`, `e396c630`). They are the owner's inputs. Everything else was agent-written.
- **Copies on the port branch** (checked with `git cat-file -e` and `git diff --numstat`):
  - 10 agent-written prototype documents are byte-identical on `agent/no-step-index-port`: `simplifying-the-port`, `studying-the-prototype`, `task-queue-without-step-indexing`, `core-theory-…-digest`, `stratified-higher-order-ghost-state`, `ghost-state-redesign-{proposal,plan,handoff}`, `self-referential-contracts-…`, `stratified-model-…-digest`.
  - `prototype-redesign-model-and-program-logic.md` is there in a longer version (+593 lines).
  - `docs/ghost-state-check/` and `docs/separate-foundations/` are there too.
  - So dropping them here loses nothing that is not also on that branch and in history.
- **Copies inside archives.** Four documents are each byte-identical to a file inside an archive next to it:

  | Document | Its copy |
  |---|---|
  | `xv6-switch-poc.md` | `xv6-switch-poc.zip:xv6-switch-poc/README.md` |
  | `separate-foundations/separating-lantana-foundations.md` | the same name in `lantana-model-split.zip` |
  | `syntax/lantana-cris-syntax.md` | the same name in `lantana-cris-syntax.zip` |
  | `syntax/lantana-two-foundations-proposal.md` | the same name in `lantana-kwp-evidence.zip` |

## 1. Every file of `docs/`

Classes:
- **CUR**: describes the current design.
- **LEG(Rn)**: legacy of round n.
- **PERI**: current but peripheral.
- **INPUT**: one of the owner's input documents; the round it proposed is given with it.
- **n/a**: main library.

### 1.1 Documents of the prototype

| File (lines) | What it is | Kind | Entered | Referred to by | State | Class | Verdict |
|---|---|---|---|---|---|---|---|
| `two-foundations.md` (643) | "Two foundations, and how they combine": the overview of the theory (§1–§5), what to expect from the code (§6), glossary (§7) | theory note (explanation) | 2026-12-12 `ec61f345`; last 12-14 | `no-step-index/README.md:50,308`; review guide `:6,…`; `scripts/check-all.sh:42`; `ProgramLogic/Formula/Formula.lean:8`; 3 examples (`Formula/NoSameRankImport.lean:31`, `PlainNotKnown.lean:47`, `PlainNotKnownCall.lean:28`); the two syntax plans | current; facts checked (§2.2); one legacy pointer (`:22`) | CUR | **KEEP** (trim §6 after the cleanup) |
| `consistent-knowledge.md` (464; 15,012 words) | "Consistent knowledge" (note 4): paper proofs of foundation 2 (Part 1), its use in the logic and the program logic (Part 2), related work (§3), Lean map (§4) | theory note | 2026-12-11 `a3956ff2`; 23 commits; last 12-14 | README `:16,829`; review guide (2); two-foundations `:22`; `check-all.sh:41`; 19 Lean files (§4) | current, with legacy passages and a wrong cross-reference (§2.3) | CUR | **KEEP AND TRIM** (target ~10k words) |
| `no-step-index-review-guide.md` (666) | "Review guide": how to check; every file bottom-up with one line | review guide | 2026-12-11 `f1673f44`; last 12-14 | two-foundations `:24`; README `:52,2359`; `check-all.sh:42`; `scripts/check-guide.py:6,20` (reads it by path) | current; tables checked by the gate | CUR | **KEEP** (regenerate after the cleanup; `:8-11` point to records) |
| `ordinal-semantic-levels-for-higher-order-separation-logic.md` (282) | Note 1: the stratified model, one invariant registry per rank | the owner's research note | 2026-12-07 `4f519638` (owner) | README `:5`; 8 Lean files (7 theory: `Model/Inv/FUpd.lean:8`, `Inv/Invariants.lean:8`, `Inv/Registry.lean:17`, `Inv/WSat.lean:10`, `InvTower/Cut.lean:9`, `InvTower/Invariants.lean:7`, `ProgramLogic/Judgment/Core.lean:11`; 1 example); consistent-knowledge `:11`; "note 1" ×10 in Lean, ×2 in consistent-knowledge | its model is replaced by the world over any `GF` (R2) | INPUT / LEG(R0) | **KEEP AS RECORD** (`docs/history/`), owner decides |
| `positive-recursion-and-wp-inside-invariants.md` (168) | Note 2: monotone blocks at one rank | the owner's research note | 2026-12-07 `5bbf402f` (owner) | README `:8`; 12 Lean files (7 theory, 5 examples); consistent-knowledge `:117`; "note 2" ×16 in Lean | blocks are now knowledge at a cut (R1) | INPUT / LEG(R0) | **KEEP AS RECORD** |
| `fixed-points-of-relational-tests.md` (193) | Note 3: anchored fixed points | the owner's research note | 2026-12-08 `89c0d5f0` (owner) | README `:10`; 9 Lean files (4 theory: `Model/Combined/Descent.lean:6`, `Contracts/Antitone.lean:6`, `Contracts/Descent.lean:5`, `Contracts/Reflection.lean:7`; 5 examples); consistent-knowledge `:5`; "note 3" ×18 in Lean, ×4 in consistent-knowledge | the theory of `Model/Contracts/` (a library); now a regime of knowledge at a cut | INPUT / PERI | **KEEP AS RECORD** (or with `Model/Contracts/` if that library stays) |
| `xv6-switch-poc.md` (82) | "Storing a resumption WP across a context switch": a Rocq proof of concept of note 3 | the owner's input (example) | 2026-12-08 `89c0d5f0` (owner) | README `:12`; `Model/Contracts/Reflection.lean:5`; 4 `Examples/Model/Contracts/Switch/*.lean`; the self-referential report; the stratified digest | identical to the README in its zip | INPUT / PERI | **KEEP AS RECORD** with the zip, or DROP with `Contracts/Switch` |
| `xv6-switch-poc.zip` (26 KB) | 7 files: `README.md`, `Makefile`, `HartSafety.v`, `SwitchCore.v`, `SwitchInstance.v`, `FixedHandler.v`, `check_resumption_wands.py` | evidence (Rocq) | 2026-12-08 (owner) | `Model/Contracts/Reflection.lean:6` | Rocq, not built | INPUT / PERI | as `xv6-switch-poc.md` |
| `self-referential-contracts-without-step-indexing.md` (235) | report on the R0 logic, note 3 and the xv6 example | report | 2026-12-08 `e26bde2e`; last 12-12 | README `:13`; studying; the stratified digest | describes the world as "a registry of the invariants of rank r" (`:24-26`) | LEG(R0) | **DROP** (copy on the port branch) or history |
| `stratified-model-and-anchored-fixed-points-digest.md` (432) | digest of the R0 model and of note 3 | digest | 2026-12-08 `d3fe7954`; last 12-12 | README `:67-68` ("read … first"); studying; the core digest | "one invariant registry per rank" (`:44-50`); branch `agent/no-step-index-proto` (`:430`) | LEG(R0) | **DROP** (copy on the port branch) |
| `core-theory-and-consistent-knowledge-digest.md` (586) | the digest that led to R1 | digest | 2026-12-12 `882a0ded` | README `:55`; prototype-redesign ×2; the R1 review guide | says itself that it describes `f1673f4`, with old paths (`:14-24`); 51 of 52 cited paths do not exist | LEG(R1) | **DROP** (copy on the port branch) |
| `prototype-redesign-model-and-program-logic.md` (1271) | "Proposal: the prototype in two parts" (the R1 plan) | proposal + plan | 2026-12-12 `882a0ded` | README `:54`; the R1 review guide ×2; the core digest ×2; the R2 theory; the R3 proposal | carried out; 73 of 133 cited paths do not exist | LEG(R1) | **DROP** (longer copy on the port branch) |
| `prototype-redesign-review-guide.md` (121) | review guide of the R1 files | review guide | 2026-12-12 `374ca948` | README `:56`; prototype-redesign; the R2 plan and handoff | says itself that the package was redesigned twice since (`:9-30`) | LEG(R1) | **DROP** |
| `stratified-higher-order-ghost-state.md` (510) | "Higher-order ghost state in the stratified model": the theory of R2, written *before* the redesign ("The package today is the case of one constructor", `:47-53`; §10 "Today's constructs as instances" `:363-377`; §12 "The package after the redesign") | design (theory + plan) | 2026-12-12 `e8bfc526`; last `2a0e99de` | **`two-foundations.md:22`** ("the proofs … (ghost state)"); review guide `:9`; README `:59`; the R2 documents; the check README | §3–§8 still describe the code (World, Fits, ownership, components, labels, saved propositions), but in plan tense and with names that no longer exist (`Model/Knowledge/Tower`, `Model/Tower/Registry.lean`; 9 of 55 names) | LEG(R2), content partly CUR | **MERGE** §4–§6 and §8.1–8.2 (statements only, ~40–120 lines) into `two-foundations.md` §2 or a short note, then **DROP** |
| `ghost-state-redesign-proposal.md` (382) | the R2 proposal | proposal | 2026-12-12 `e8bfc526` | R2 theory ×3, handoff ×2, plan, check README | carried out | LEG(R2) | **DROP** |
| `ghost-state-redesign-plan.md` (412) | the R2 plan (phases, port script) | plan | 2026-12-12 | handoff ×2, theory, the R1 guide, proposal, `ghost-state-check/tools/port.py`, check README | carried out; 37 of 84 names gone | LEG(R2) | **DROP** |
| `ghost-state-redesign-handoff.md` (216) | the R2 handoff for the agent | handoff | 2026-12-12 | proposal, plan | carried out | LEG(R2) | **DROP** |
| `ghost-state-check/` (34 files) | the Lean overlay that checked R2 (§3.3) | evidence | 2026-12-12 | the five R2/R3 documents only | superseded by the package | LEG(R2) | **DROP** |
| `separate-foundations/separating-lantana-foundations.md` (302) | "Separating resource stratification and consistent knowledge in Lantana": the R3 proposal | the owner's input (proposal) | 2026-12-12 `da1b1c5d` (owner) | README `:60` | carried out (`Combined/`, R6, the `Foundations/` examples); describes the package before R3, as README `:60-61` says; 7 of 7 paths gone | INPUT / LEG(R3) | **KEEP AS RECORD** (owner) or DROP |
| `separate-foundations/lantana-model-split.zip` (697 KB) | a full copy of the package at R2, the `Separate/` experiment, tools and build logs (§3.2) | evidence | 2026-12-12 (owner) | nothing | superseded | INPUT / LEG(R3) | **DROP** (owner) |
| `syntax/lantana-two-foundations-proposal.md` (901) | "Same-rank specifications across independent libraries": the R4 proposal (closed formula language, roles, registration, polarity rules, xv6, a liveness appendix) | the owner's input (proposal) | 2026-12-14 `e396c630` (owner) | README `:62`; implementation-plan `:4` | its formula language is replaced by R5; its `Modules/` design is current (`Examples/ProgramLogic/Modules/`); 58 of 73 names are names of its archive | INPUT / LEG(R4) | **KEEP AS RECORD** (owner); see §6(b) |
| `syntax/lantana-kwp-evidence.zip` (323 KB) | 42 Lean modules of R4, `archive/{polarity,v1,xv6}` (with `XV6-LICENSE`), logs (§3.1) | evidence | 2026-12-14 (owner) | the proposal's header; implementation-plan `:5` | ported into the package, then rebuilt in R5 | INPUT / LEG(R4) | **DROP** (owner) |
| `syntax/implementation-plan.md` (231) | the plan of R4 in the prototype; §7 "As carried out" | plan | 2026-12-14 `b6c5ee65` | `cris-syntax-plan.md:6` | its §7 says R5 rebuilt it (`:188-191`) | LEG(R4) | **DROP** (its §7 table, `:207-216`, is the only map from the R4 evidence to the names of the `Modules/` examples; keep in history if wanted) |
| `syntax/lantana-cris-syntax.md` (230) | "An extensible, unstratified syntax for Lantana": the R5 proposal | the owner's input (proposal) | 2026-12-14 `d3f04a26` (owner) | README `:64`; review guide `:11`; consistent-knowledge `:363`; `Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean:10`; the cris plan | the current design came from it; 18 of 20 names are its archive's | INPUT / CUR (source) | **KEEP AS RECORD**; MERGE its extension policy (§5) and its motivation for paired constructors (§3) into `two-foundations.md` §5 (§6) |
| `syntax/lantana-cris-syntax.zip` (29 KB) | 8 Lean modules (687 lines), README, NOTICE, LICENSE, `check.sh`, `replay.log` | evidence | 2026-12-14 (owner) | the proposal; cris plan `:4` | rebuilt in the package | INPUT / LEG (R5 experiment) | **DROP** (owner) |
| `syntax/cris-syntax-plan.md` (380) | evaluation of the R5 proposal and the plan; §8 "As carried out", points for the owner | plan + record | 2026-12-14 `4488434d` | README `:63,1698`; review guide `:10`; implementation-plan | current, written as a plan; its §2 table and §8 hold design reasons found nowhere else (§6(b)) | CUR (record) | **MERGE** rows 3–4 of the §2 table and the §8 "points for the owner" into `two-foundations.md` §5 (~25 lines), then KEEP AS RECORD or DROP |
| `simplifying-the-port.md` (1380) | proposals for the port of Lantana | proposal (port lane) | 2026-12-10 `fdacc976` | README `:2243`; studying ×5; task-queue ×2 | about `agent/no-step-index-port` | not the prototype (R0 era) | **DROP here** (identical on the port branch) |
| `studying-the-prototype.md` (452) | handoff for the port revision | handoff (port lane) | 2026-12-11 `6c6f2361` | README `:2245`; simplifying | describes the R0/R1 package | LEG(R0–R1), port | **DROP here** (identical on the port branch) |
| `task-queue-without-step-indexing.md` (733) | design note for the port lane, milestones M8–M9 | design note (port lane) | 2026-12-08 `a328171f` | README `:2025`; studying ×2; simplifying | about the port | not the prototype | **DROP here** (identical on the port branch) |

### 1.2 Documents of the main library (NOT IN SCOPE; 19 files, 7,653 lines)

All 19 are about `Lantana/`. I read their heads. None cites a prototype document, and no prototype document depends on them except `naming.md`. Verdict for all: **NOT IN SCOPE**, leave in place.

| File | Lines | Entered | Subject |
|---|---|---|---|
| `activity.md` | 78 | 2026-11-14 | crashed threads, the thread node |
| `adequacy.md` | 555 | 2026-11-14 | temporal formulas and adequacy (cited by 3 `Lantana/` and 14 `LantanaTest/` files) |
| `budget.md` | 743 | 2026-12-05 | budgets (cited by 17 `Lantana/Budget/` files) |
| `budget-questions.md` | 452 | 2026-12-05 | open questions on budgets |
| `budget-machcsl.md` | 88 | 2026-12-05 | budgeted ToyMach rules against MachCSL |
| `crash-registry.md` | 346 | 2026-11-30 | the crash registry |
| `fairness.md` | 392 | 2026-11-21 | fairness assumptions and witnesses |
| `fuel-clocks.md` | 755 | 2026-12-03 | fuel study ("prototype" there means `scripts/fuel-study/proto/`, not `no-step-index/`) |
| `fuel-modularity.md` | 407 | 2026-12-03 | fuel study |
| `iris-lean-proposal.md` | 119 | 2026-10-16 | proposal to Iris-Lean |
| `model.md` | 264 | 2026-11-14 | the obligation model |
| `naming.md` | 207 | 2026-11-15 | the naming convention; **also the prototype's** (`no-step-index/README.md:372,2498`; the brief's lint) |
| `paper-correspondence.md` | 192 | 2026-10-16 | paper to Lean |
| `performance.md` | 197 | 2026-10-16 | build profile |
| `program-logic.md` | 430 | 2026-11-14 | Lantana's `lWP` |
| `review-guide.md` | 1079 | 2026-12-06 | review guide of `agent/machine` and `agent/fuel-study` (not the prototype's) |
| `rocq.md` | 240 | 2026-11-29 | relation to Rocq |
| `temporal.md` | 214 | 2026-11-09 | the temporal layer |
| `toymach.md` | 895 | 2026-11-30 | ToyMach |

Judgment: a reviewer of the prototype sees two review guides side by side, `docs/review-guide.md` (main library) and `docs/no-step-index-review-guide.md`. If the prototype's documents stay in `docs/`, a subdirectory `docs/no-step-index/` (or `no-step-index/docs/`) would separate them.

## 2. The current references

### 2.1 What each is for, overlaps, reading order

| Document | For | Size |
|---|---|---|
| `docs/two-foundations.md` | the entry: intuitions and key definitions of the two foundations (§2, §3), the combination (§4), the syntax layer (§5), the code (§6), glossary (§7) | 643 lines, 7,155 words |
| `docs/consistent-knowledge.md` | the paper theory of foundation 2 with proofs (Part 1), the logic and the program logic (Part 2), related work (§3), a statement-to-Lean table (§4, 89 rows) | 464 lines, 15,012 words |
| `docs/no-step-index-review-guide.md` | how to check (`:34-68`); every file with one line; "What is not here" (`:639-666`) | 666 lines |
| `no-step-index/README.md` | see the outline below | 2,498 lines |

The outline of `no-step-index/README.md`:
- preamble listing 18 documents: `:1-77`;
- "How to read this": `:78-385`;
- "Design": `:386-1977`, about 1,600 lines (Part I the model, Part II the program logic, HeapLang);
- "What is confirmed": `:1978-2049`;
- "What the tests showed": `:2050-2239`;
- "For the port revision": `:2240-2356`;
- "Layout": `:2357-2498`.

**Overlaps (facts):**
- "What you will not find" (`two-foundations.md:586-603`, 9 items) and "What is not here" (review guide `:639-666`, 11 items) share 7 items: later/step index, fairness, tokens and scopes, the flat world, no bridge, no rewriting under a handle, formulas for total correctness.
- The ★ table of `two-foundations.md` §6 (`:534-551`) is the review guide's `:15-16` plus its 20 ★ rows.
- The layer/foundation table has four copies: `two-foundations.md:521-526`, README `:118-…`, the review guide's line per directory, and the output of `scripts/check-layers.py`.
- Positions and replacement are told three times: `two-foundations.md:427-472`, `consistent-knowledge.md` §2.6 `:351`, review guide `:345-358`.
- The combination is told twice, with the same statements (`fits_known`, `two_routes`, `same_on_support`, `Claims.AtLevel.fits_known`, the callback on the tower): `two-foundations.md` §4 (`:228-276`), and `consistent-knowledge.md:244` with §2.3 (`:295-306`).
- The package layout in prose is told three times: `consistent-knowledge.md` §2.6 "The layout" (`:355`, one paragraph of about 600 words), `two-foundations.md` §6, and README "The theory in two parts" (`:388-…`) with "Layout".
- README "Design" (`:386-1977`) restates most of `two-foundations.md` §2–§5 and `consistent-knowledge.md` Part 2, with more examples.

**Reading order (facts):**
- README `:50-52` says to start from `two-foundations.md`, then the review guide.
- Review guide `:6-11` says to read `two-foundations.md` first.
- `two-foundations.md:21-24` points to `consistent-knowledge.md` for proofs.
- But README `:53-68` then lists eight records, and `:67-68` says "For a short explanation of the model and of note 3's theory, read `docs/stratified-model-and-anchored-fixed-points-digest.md` **first**". That digest is LEG(R0), and the sentence contradicts `:50`.
- Review guide `:8-11` sends the reader for the design to the R2 design document and to the R5 plan and proposal.

**Judgment on the set:**
- The shape is right: one overview (`two-foundations.md`), one paper theory (`consistent-knowledge.md`), one file map (the review guide). The README should be a short front page, not a fourth account.
- There are gaps for a reviewer of *the theory*:
  1. Foundation 1 has no paper account except `two-foundations.md` §2 (about 750 words), and its pointer (`two-foundations.md:22`) goes to an R2 design document in plan tense.
  2. The syntax layer has no paper account except `two-foundations.md` §5 (about 2,400 words). `consistent-knowledge.md` mentions it only in §2.5, §2.6 and related work, and its table labels those rows "§3", which is Related work.
  3. Two divisions carry the same number. "Two parts", the model and the program logic, appear in `consistent-knowledge.md:9,337` and README `:23-41`. "Two foundations" is the title and `:6-8` of `two-foundations.md`. Both are true of the code (`Model/` against `ProgramLogic/`; the R6 foundation of each directory), but a reader is told two different "the theory has two …". Say once, in `two-foundations.md` §6, that each directory has both a part and a foundation.

### 2.2 `docs/two-foundations.md`, read in full

**Facts checked against the code:**
- Every identifier resolves to a declaration of the package. The gate's `check-citations.py` checks names that contain `_` or `.`; I checked the rest against `usage.tsv`, and only math variables, `NOTICE`, `rfl` and the axiom names remain.
- The quoted definitions match the code:
  - `World`: `Model/Tower/World.lean:106`;
  - `Fits`: `Model/Tower/Fits.lean:38-39`;
  - `dec`: `Model/Ghost/Labels.lean:58-60`;
  - `Consistent`, `Generated`, `known`: `Model/Knowledge/Knowledge.lean:56,60,67`;
  - `Form`: `ProgramLogic/Formula/Formula.lean:125-133`.
- The sizes are exact:
  - 226 files and 65,368 lines (`:504`);
  - `Model/` 60 files / 13,684 lines, `ProgramLogic/` 39 / 10,306, `HeapLang/` 10 / 1,592, `Examples/` 117 / 39,786 (`:512-515`);
  - `Knowledge.lean` 178 (`:146`), `Support.lean` 162 (`:236`), `Storage.lean` 54 (`:123`);
  - the ★ table (`:539-551`) sums to 4,905 lines in 20 files;
  - the reading of the layer above (`:568`) is 1,112 lines.
- The 109 theory modules split 46 / 32 / 19 / 12, 7 of them the formula language (`:528-529`). All of this matches `check-layers.py`.
- Not checked: "97 closed theorems and 54 main theorems" (`:507-508`); that needs Lean.

**False, stale or loose:**
- `:22`: "The proofs are in … `docs/stratified-higher-order-ghost-state.md` (ghost state)". That document is the R2 design written before the redesign. It calls the R1 package "today", uses names that no longer exist, and has statements but no proofs. **Legacy pointer (R2).**
- `:186-187`: "These cases are libraries (`Model/Regimes/`), and none is needed to understand the rest." This is loose:
  - `ProgramLogic/Knowledge/ClaimsTotal.lean` and `Model/Combined/Support.lean` use `Lattice.measured` (`Model/Regimes/Measure.lean`);
  - `ProgramLogic/Knowledge/`, `ProgramLogic/Stored/` and `Model/Combined/` import `Model/Regimes/` (check-layers).
- `:421`: `Modules/Queue.lean` is not a path relative to `NoStepIndex/`, as `:24` promises; the path is `Examples/ProgramLogic/Modules/Queue.lean`. Minor.
- `:504-508`, `:510-515`, `:528-529`, `:534-551`, `:577-579` (Kernel "6,400 lines"): numbers that every cleanup changes. The gate does not check them in this document.
- Vocabulary:
  - §6 says the foundation is "neither" or "both" (`:521-526`), but the script and the review guide say "common" and "combined" (review guide `:26-27`).
  - The glossary uses "level" for two concepts: `:624`, the level of a judgment (`ProgramLogic/Level/`), and `:632`, the level of formulas (`Formula.Level`).

**History:** none found. A grep for "now", "was", "redesign", "proposal", "port" in the narrative finds nothing that tells history.

**Passages that describe libraries beside the theory** (they would change if those libraries were dropped):
- Saved propositions: `:29,71,118-119`. They are the illustration of stratification alone, with `Examples/Model/Foundations/Storage.lean`; if `Model/Saved/` goes, §2 "What it gives alone" needs another example.
- Regimes: `:183-187`, `:556-557`, `:591-592`. Robust knowledge: `:189-195` ("nothing else depends on it").
- The flat world: `:216-219`, `:223-226`, `:593` (`Model/Inv/Flat.lean`, in the brief's unused list).
- The modules (task queue, mailbox, registration): `:412-425`, `:495-498`, `:574-575`, `:583-584`.
- The foundation table `:521-526` lists `Model/Scoped/`, `ProgramLogic/Scoped/`, `Model/Tokens/`, `ProgramLogic/Tokens/`, `Model/Heap/`, `Model/Labels/`, `Model/Contracts/`, `Model/Regimes/`, `ProgramLogic/Stored/`.
- "What is derived" (`:553-566`): regimes, blocks, contracts, heap/tokens/scopes, interfaces, linking, licences, the stored judgment.
- Examples, the Library task queue and the Kernel: `:577-584`. Tokens and scopes: `:594-596`.
- Nothing on static interfaces, and nothing on `Model/Contracts` beyond `:560`.

**Longer than needed (judgment):**
- §6 (`:502-604`, 980 words) repeats the review guide. Keep the size table, the foundation table and "What is important". Keep "What you will not find" in one place: here, dropping it from the review guide, or the reverse.
- The §7 glossary (827 words) is useful: keep it.

### 2.3 `docs/consistent-knowledge.md`, read in full

**Facts checked:** every identifier resolves (as above). Every section that a Lean file cites exists and says what the citation says (19 citations, §4).

Words per section: intro 698, §1.4 1,294, §1.5 853, §1.6 646, §1.7 1,065, §2.1 1,253, §2.6 1,573, §3 1,160, §4 1,924.

**False or stale:**
- **"§3" is used for the formula language, but §3 is Related work.**
  - Places: `:329` ("in the formula language of §3"); `:355` ("`ProgramLogic/Formula/`, §3"); the §4 table rows `:454-456` and `:458-460` ("§3, the open syntax …", "§3, a level …", "§3, the connectives …", "§3, invariants …").
  - The note has no section that presents the formula language. Its description is in the Nola paragraph of related work (`:361`).
  - Fix: point to `two-foundations.md` §5.
- `:11` and `:244` cite note 1 as *the* stratified model. Note 1's model is one invariant registry per rank, which R2 replaced by the world over any `GF`. Cite `two-foundations.md` §2 instead.
- `:5`, `:117`, `:149`, `:320`, `:344`, `:355` cite notes 2–3 by file or by number. That is fine for related sources, but they break if the notes move.

**Passages that tell history (LEGACY wording):**
- `:353`, "*What it costs.* Two arguments speak for the other design: a block built beside the theory … and an anchored fixed point kept beside it". This is the R1 argument for deriving blocks and anchored fixed points from knowledge at a cut, against the R0 design. **LEG(R1)**: drop it.
- `:341-347`, "*The exact solutions are regimes … and they are libraries*", says "An anchored fixed point **stays** the three conditions of note 3" (`:344`) and "The total judgment **stays** a least fixed point" (`:347`). This is R1 decision wording: rephrase it as facts.

**Passages about libraries beside the theory** (they would change if those libraries were dropped):
- Tokens and dynamic knowledge: `:11`; §1.8 (`:217-226`); the §2.4 rows `:316-317`; `:323`; `:355` ("Tokens and scopes are the dynamic kind …"); `:371`; table `:448` (`ProgramLogic/Tokens/Table.lean`, in the brief's unused list).
- Blocks: §2.4 row `:318`; `:323`; `:343`; `:353`; table `:445-447`.
- Anchored contracts: `:5`, `:7`, Proposition 5(2) `:144`, `:149`, §2.4 row `:320`, `:344`, table `:402`.
- Strata: §1.6 (`:153-183`), `:345`, table `:404-407`. `Model/Regimes/Strata.lean` is in the unused list; `knownStratAt` has no user, and only `TwoLevels` uses `tri_generated_consistent`.
- Robust knowledge: §1.4 (`:84-133`, 1,294 words), table `:389-396`.
- The measure in the logic: `:416`. `Model/Regimes/BIMeasure.lean` is in the unused list; it is used by `Examples/Model/Knowledge/MeasuredUpdate.lean`.
- The flat world: `:304`, table `:438`. The licence: `:355`, table `:425`. Saved propositions: `:244`, `:306`.
- Interfaces and linking as a device: §2.4 row `:315`, `:209`, table `:444`.
- Scoped names: `:355` only. Static interfaces: none.

**Longer than needed (judgment):**
- §2.6 (1,573 words): keep the paragraphs "The model" and "Positions and replacement". Drop "What it costs" (history) and "The layout" (`:355`, a duplicate of `two-foundations.md` §6).
- §1.4: keep Theorem 3, Proposition 4, the generated class and optimality. Cut the three remarks (`:113-121`) to one.
- §2.4: keep only the rows for what stays.
- §4: regenerate it after the cleanup.
- Target: about 10k words (−33%).

## 3. The subdirectories and archives

### 3.1 `docs/syntax/` (4 Markdown files and 2 zips)

What it holds:
- **The R4 proposal**, `lantana-two-foundations-proposal.md`.
- **Its evidence**, `lantana-kwp-evidence.zip`:
  - 42 top-level Lean modules: `Queue`, `Registration`, `Polarity`, `Variance`, `Opaque`, `OpaqueCall`, `NoShadow`, `Alternate*`, `Relay*`, `Bridge`, `LiveLink`, …;
  - `archive/polarity/`;
  - `archive/v1/`, with an older copy of the proposal (82 KB);
  - `archive/xv6/`: 31 files, including `XV6-LICENSE` and `xv6-switch-comparison.md`;
  - `SHA256SUMS`, `replay.log`, `audit_public.py`.
- **The R4 plan**, `implementation-plan.md`.
- **The R5 proposal**, `lantana-cris-syntax.md`.
- **Its evidence**, `lantana-cris-syntax.zip`: `Core`, `Logic`, `Handles`, `Identity`, `Transport`, `Collections`, `Client`, `Link` (`.lean`); `check.sh`; `replay.log`; README, NOTICE, LICENSE.
- **The R5 plan**, `cris-syntax-plan.md`.

What a reviewer needs: the design decisions of R5 (§6(b)), moved into `two-foundations.md` §5, and the CRIS attribution, which is already in `NOTICE:60-76` and `two-foundations.md:300-303`. Nothing else.

### 3.2 `docs/separate-foundations/` (1 Markdown file and 1 zip)

The R3 proposal, and `lantana-model-split.zip` (697 KB), which holds:
- a full copy of `NoStepIndex/` as it was (Model, ProgramLogic, HeapLang, Examples), including files that no longer exist: `Model/Algebra/Cell.lean`, `Model/Knowledge/Tower.lean`, `Model/Labels/BlockCore.lean`, `ProgramLogic/Knowledge/Closing.lean`, and others;
- `Separate/`, 8 files: `Native`, `Knowledge`, `Join`, `Combined`, `Flat`, `FlatRegistry`, `Protocol`, `Refinement`;
- `tools/`: `assemble.py`, `audit.py`, `extract.py`, `stages.py`, `stored.py`, `compare.sh`, `Compare.lean`;
- `verification/` (build logs), and its own lakefile, manifest and toolchain.

A reviewer needs nothing of it: its recommendation is the current structure (`two-foundations.md` §2–§4, R6, the `Foundations/` examples).

### 3.3 `docs/ghost-state-check/`

**Facts:**
- 26 Lean files under `NoStepIndex/` are an overlay of R2 against commit `374ca94` (`README.md:1-17`).
- Nothing builds them:
  - `no-step-index/lakefile.toml` has one `lean_lib NoStepIndex`, under `no-step-index/`;
  - `scripts/check-all.sh` does not run them;
  - only the five R2/R3 documents mention the directory.
- Compared with the package today:
  - **9 are byte-identical duplicates:** `Model/Ghost/{Base,In,Named,Names,Own}.lean`, `Model/InvTower/Cut.lean`, `Model/Tokens/TokensTower.lean`, `Model/Tower/{FitsFix,IProp}.lean`.
  - **15 are older versions of package files.** Diff lines against the package:

    | File | Diff lines |
    |---|---|
    | `Model/Labels/Block.lean` | 246 |
    | `Labels/Signature.lean` | 246 |
    | `Tower/HasRank.lean` | 225 |
    | `Tower/Floor.lean` | 134 |
    | `Saved/Saved.lean` | 96 |
    | `Tower/RankLe.lean` | 63 |
    | `InvTower/Invariants.lean` | 61 |
    | `HeapLang/Adequacy.lean` | 45 |
    | `HeapLang/TokensAdequacy.lean` | 26 |
    | `Ghost/Labels.lean` | 19 |
    | `InvTower/WorldOrder.lean` | 18 |
    | `InvTower/Registry.lean` | 11 |
    | `Tower/World.lean` | 10 |
    | `Tower/Fits.lean` | 4 |
    | `Heap/HeapTower.lean` | 3 |

  - **2 are orphans:** `Model/InvTower/Test.lean`, `Model/Knowledge/Tower.lean`.
- The rest of the directory:
  - `tools/port.py`, the R2 port script;
  - `tools/build.py`, the overlay compiler;
  - `check.sh`;
  - `drop.txt` (the 6 modules removed in R2), `modules.txt` (149), `status.txt` (170), `removed.txt` (111).

**Verdict: DROP the directory** (LEG(R2); a copy is on the port branch). A reviewer needs none of it.

### 3.4 `docs/xv6-switch-poc.zip`

The Rocq proof of concept (§1.1). Keep it only if `Model/Contracts/Reflection.lean` and `Examples/Model/Contracts/Switch/` stay; `Model/Contracts/Reflection.lean:6` cites it.

**Licensing fact:** `lantana-kwp-evidence.zip` contains `archive/xv6/XV6-LICENSE` and xv6-derived files, and the repository's `NOTICE` mentions neither xv6 nor the archives. If the archives are kept, the owner should check this; if they are dropped, it is moot.

## 4. Citations from the Lean sources into `docs/`

`git grep -n 'docs/' -- no-step-index/NoStepIndex no-step-index/scripts` finds **62 lines with 63 citations** (`check-all.sh:42` names two documents).

| Document | Citations | Theory files | Example files | Scripts |
|---|---|---|---|---|
| `docs/consistent-knowledge.md` | 20 | 13: `Model/Combined/Block.lean:15`, `Model/Contracts/Antitone.lean:30`, `Model/Knowledge/{BIKnowledge:9,Cut:5,Knowledge:5,Robust:5}`, `Model/Regimes/{BIMeasure:8,Measure:7}`, `ProgramLogic/Coinduction/Closing.lean:10`, `ProgramLogic/Combined/Claims.lean:8`, `ProgramLogic/Knowledge/{Claims:14,ClaimsTotal:26}`, `ProgramLogic/Stored/Judgment.lean:21` | 6: `Foundations/TwoClaims:7`, `Knowledge/{MeasuredUpdate:11,StoredUpdate:7}`, `Foundations/Callback:8`, `Knowledge/{KnotFactorial:44,TwoLevels:28}` | `check-all.sh:41` |
| `docs/positive-recursion-and-wp-inside-invariants.md` (note 2) | 12 | 7: `Model/Inv/{Invariants:13,Registry:12}`, `Model/InvTower/Invariants.lean:33`, `Model/Labels/Block.lean:5`, `Model/Order/{BIFix:9,Lattice:5}`, `ProgramLogic/Judgment/Core.lean:12` | 5: `Model/Labels/{Calculations:5,Lookup:6,WorldUpdate:5}`, `Basics/InvNotCovariant:8`, `Labels/SameInvariantWP:9` | — |
| `docs/fixed-points-of-relational-tests.md` (note 3) | 9 | 4: `Model/Combined/Descent.lean:6`, `Model/Contracts/{Antitone:6,Descent:5,Reflection:7}` | 5: `Model/Contracts/{Continuation:5,PositiveCone:5,RelationalTests:6}`, `ProgramLogic/Contracts/{ContinuationInvariant:9,SlotContract:9}` | — |
| `docs/ordinal-semantic-levels-…md` (note 1) | 8 | 7 (listed in §1.1) | 1: `ProgramLogic/Basics/Nested:6` | — |
| `docs/xv6-switch-poc.md` | 5 | 1: `Model/Contracts/Reflection.lean:5` | 4: `Model/Contracts/Switch/{FixedHandler:5,Hart:5,Instance:6,ReflectionRegistry:6}` | — |
| `docs/two-foundations.md` | 5 | 1: `ProgramLogic/Formula/Formula.lean:8` | 3: `Formula/{NoSameRankImport:31,PlainNotKnown:47,PlainNotKnownCall:28}` | `check-all.sh:42` |
| `docs/no-step-index-review-guide.md` | 2 (+1) | — | — | `check-all.sh:42`, `check-guide.py:6` (and the path built at `check-guide.py:20`) |
| `docs/xv6-switch-poc.zip` | 1 | `Model/Contracts/Reflection.lean:6` | — | — |
| `docs/syntax/lantana-cris-syntax.md` | 1 | — | `Formula/NoRewriteUnderHandle:10` | — |

- **By number:** "note 1" ×10, "note 2" ×16, "note 3" ×18 in `NoStepIndex/` (no "note 4"). In `no-step-index/README.md`: ×3, ×8, ×9 and ×10 (note 4).
- **What a move breaks:**
  - Moving notes 1–3 breaks 29 citation lines by path and 44 by number.
  - Moving the three current documents breaks 27 lines and the gate (`check-all.sh:41-42`, `check-guide.py:20`).
- **What the gate checks:** its citation step (`check-all.sh:41-42`) covers README, `consistent-knowledge.md`, `two-foundations.md` and the review guide only. A document cited from Lean is not checked to exist.

## 5. Proposal: the documents of a review-ready prototype (judgment)

**The files a reviewer reads, in order:**

| # | File | Target | Content |
|---|---|---|---|
| 1 | `no-step-index/README.md` | ≤ 200 lines (from 2,498) | what the package is; build and `scripts/check-all.sh`; the reading order (2–4); the layer table once; conventions (naming); provenance in one paragraph (the owner's notes 1–3, CRIS-lean, Nola/RTS) |
| 2 | `docs/two-foundations.md` | ~600 lines | as now, without the R2 pointer at `:22`. §2 gains ~40 lines of ghost-state statements merged from `stratified-higher-order-ghost-state.md` §4–§6 and §8: exact reflection (`Fits.iff_exists_lift`, `lift_repr`, `repr_inj`); ownership and its rank (`not_fits_ownIn`); components (`GhostIn`); names; labels; `HasRank` and `RankLe` by instance search. §5 gains ~30 lines on usability (§6(c)). §6 is recomputed after the cleanup, with the one "What you will not find" list. The glossary stays. |
| 3 | `docs/consistent-knowledge.md` | ~350 lines / ~10k words | Part 1, with §1.4 shortened and §1.5, §1.6, §1.8 kept only for libraries that stay. Part 2: §2.1–§2.3, §2.5, and §2.6 without "What it costs" and "The layout". §3. §4 regenerated. "§3" becomes `two-foundations.md` §5; note 1 becomes `two-foundations.md` §2. |
| 4 | `docs/no-step-index-review-guide.md` | ~350–450 lines (depends on the examples kept) | as now, regenerated by `check-guide.py`. `:8-11` point only to documents 2 and 3. "What is not here" is merged with `two-foundations.md` §6 (keep one). |

**The records of the redesigns** (the owner decides which). Put them in one directory, `docs/history/no-step-index/` (or `no-step-index/docs/history/`), with a 20-line index that names the round of each:
- The owner's notes 1–3 and the xv6 proof of concept. Keep them if the code keeps citing them; otherwise cite them from the README only.
- The owner's proposals: R3 (`separating-lantana-foundations.md`), R4 (`lantana-two-foundations-proposal.md`), R5 (`lantana-cris-syntax.md`).
- Optionally `syntax/cris-syntax-plan.md`, the only record of the R5 decisions, after its content is merged.

**Delete:**
- `docs/ghost-state-check/` (34 files).
- The port-lane documents: `simplifying-the-port.md`, `studying-the-prototype.md`, `task-queue-without-step-indexing.md` (identical on the port branch). Also README "For the port revision" (`:2240-2356`).
- The agent-written plans, handoffs, digests and reports:
  - `core-theory-…-digest`;
  - `stratified-model-…-digest`;
  - `prototype-redesign-model-and-program-logic`;
  - `prototype-redesign-review-guide`;
  - `ghost-state-redesign-{proposal,plan,handoff}`;
  - `stratified-higher-order-ghost-state` (after the merge);
  - `self-referential-contracts-…`;
  - `syntax/implementation-plan`.
- The archives `lantana-model-split.zip`, `lantana-kwp-evidence.zip`, `lantana-cris-syntax.zip` (owner). Also `xv6-switch-poc.zip`, together with `Model/Contracts/Switch/`, if that goes.

In total: up to about 11,000 lines of Markdown, 6,576 lines under `ghost-state-check/`, and 1.05 MB of archives. All of it stays in git history, and most of it is also on `agent/no-step-index-port`.

**Where the prototype's documents live** (owner). Today the three current documents are in the repository's `docs/`, beside 19 unrelated main-library documents, and the root `README.md` does not mention the prototype. Two options:
- Move them to `no-step-index/docs/`, so the package is self-contained. 27 Lean citation lines and two gate paths change.
- Keep them in `docs/` and add one line to the root README's "Documents".

## 6. Worth keeping beyond the bare theory (the documents' scope)

### (a) Where the documents describe usability developments

| Development | `two-foundations.md` | `consistent-knowledge.md` | `docs/syntax/` |
|---|---|---|---|
| proof-carrying codes (`Encoded`: `form` / `pred` / `read`), constructors that compute the meaning, `Encoded.stated` | `:363-373` | `:355` ("A contract is a *code* … built together"), table `:457` | `cris-syntax-plan.md`: `:26-27` (proposal item 4), `:60` (why the meaning is a field), `:158-170` (§3.3), `:330-333` ("A stated meaning is reducible"). `lantana-cris-syntax.md:121-154` (§3): the paired-constructor record `Built` (`:130`); its motivation (`:125`); "A production interface should expose smart constructors or notation" (`:152`) |
| codes of the connectives by `rfl`, open binder codes | `:377-383` | table `:458` | `cris-syntax-plan.md:172-185`, `:310-311`; `lantana-cris-syntax.md:68-73` |
| side conditions by instance search: `FragmentIn`, `AlgebraIn`, `Connectives`, `Handles` | `:325-327`, `:349-354`, `:377-378`, `:388` | table `:454-459` | `cris-syntax-plan.md:22-25`, `:121-126`, `:149-151`, `:176-177`; `lantana-cris-syntax.md:40-55` (the analogue of Iris's `inG`), `:212-218` (bundle the witnesses once) |
| `HasRank`, `RankLe`, `GhostIn`/`InvIn` (rank and components by instance search) | **absent** | **absent** | absent; only review guide `:104-105`, `:116` and the note-1 row of README "What is confirmed" |
| rules derived for use: invariant access and allocation of a code, `Level.run`/`Encoded.execute`, withdraw/deposit, `Moves` per connective | `:360`, `:384-390`, `:427-472` | `:351`, table `:449-452`, `:461-462` | `cris-syntax-plan.md:201-223`; `lantana-two-foundations-proposal.md:290-351` (the R4 polarity rules; its §5.4 is the removed `Variance` traversal, LEG(R4)) |
| interfaces that hide a foundation (contracts, registration, linking by instantiation) | `:401-425` ("What a user gets"); `:495-498` | `:289` (a known claim is run against any interface, and no licence is seen) | `lantana-two-foundations-proposal.md:25-55` ("What a user should see"; the four roles, `:44-53`; "proof-level separate compilation", `:55`), `:473-479` (§9.2, the smallest public contract); `implementation-plan.md:217-225` (`Modules/` by foundation) |
| how to extend the language (a new atom, data type, recursion, type constructor, modality) | `:600-601` (one sentence) | — | `lantana-cris-syntax.md:195-210` (§5, the extension policy table) |
| not done: automation | — | — | `cris-syntax-plan.md:378-379` (no instances or tactic that find `Moves`); `lantana-cris-syntax.md:152-154` (no elaborator or notation) |

### (b) Reasons found only in a record document (dropping it would lose them)

- **Why the meaning of a code is a field and not an index.** In R4, `Encoded L P` had its meaning as an index, "found by higher-order unification under binders", and two lanes reported elaboration failures (`Encoded.forall .val (P := …)`).
  - Only in `cris-syntax-plan.md:60`.
  - `ProgramLogic/Formula/Code.lean:8-10` states the design, not the reason.
- **Why codes are built together with their correspondence proof** (the proof-carrying constructors). In CRIS's elimination stack, the syntax and the semantic invariant are defined apart, and `list_inv_SLRed` takes 321 lines.
  - Only in `lantana-cris-syntax.md:125-127`.
  - `two-foundations.md:368-370` gives the benefit without the before/after.
- **The extension policy** (what a library owes for each kind of new operation): only in `lantana-cris-syntax.md:195-210`.
- **The four roles of users and "the smallest public contract":** only in `lantana-two-foundations-proposal.md:44-53` and `:473-479`. `two-foundations.md:403-419` has three of the four roles, and `Examples/ProgramLogic/Modules/Contracts.lean:1-15` explains the contracts as `Prop` structures.
- **The map from the R4 evidence to the names of the `Modules/` and `Formula/` examples:** only in `syntax/implementation-plan.md:207-216`. That is provenance, not needed for review.
- The other design reasons of R5 are already in `two-foundations.md`:
  - a call is a constructor, not an operation, so algebras never see the knowledge (`:343-344`);
  - replacement does not go into postconditions (`:469-472`);
  - the handle observes the formula (`:388-390`).

### (c) What the reviewer documents should say, and where (judgment)

- **`two-foundations.md` §5:** a short subsection, "Writing a contract" (about 30 lines):
  - A code carries its reading, so one definition gives the formula and the meaning.
  - One before/after line. Without codes, a development defines the formula and the proposition apart and proves `eval G f = P G` by hand, as CRIS's `list_inv_SLRed` does. With codes, `Encoded.sep p q` has the meaning `p.pred G ∗ q.pred G` by `rfl`.
  - Membership and installation are found by instance search (`FragmentIn`, `AlgebraIn`, `Connectives`, `Handles`).
  - The extension table: 5 rows, from `lantana-cris-syntax.md` §5.
  - What is not automated: finding `Moves`.
- **`two-foundations.md` §2:** one paragraph saying that a rank is found by instance search (`HasRank`, `RankLe`) and components by `GhostIn`/`InvIn`, so a user never states a rank or a component by hand.
- **`two-foundations.md` §5 "What a user gets"** (`:401-425`): add the fourth role, the implementer, in one line. Otherwise it is already the right place and says what each user sees.
- **The review guide:** mark the usability files with one word in their rows: `Formula/Code.lean`, `Logic.lean`, `Binders.lean`, `Model/Tower/HasRank.lean`, `RankLe.lean`, `Model/Ghost/In.lean`.

## Cross-cutting findings

1. Half of `docs/` is not about the prototype, and the prototype has no entry point from the root README.
2. The prototype's 25 documents (19 at top level, 6 in subdirectories) are:
   - 3 current references;
   - 4 owner notes, R0 inputs cited by 35 Lean lines;
   - 3 owner proposals for R3–R5, with 3 evidence archives;
   - 12 agent records of R0–R5;
   - 3 port-lane documents.

   Only the 3 current ones describe the code as it is. 10 records exist byte-identical on the port branch.
3. The current references are accurate against the code: names, files, line counts and layer counts all check. There are three defects:
   - the R2 pointer at `two-foundations.md:22`;
   - the "§3" cross-references in `consistent-knowledge.md`;
   - README `:67-68`, which sends readers to an R0 digest first.
4. Content is told 2–4 times (§2.1): the layer table ×4, positions ×3, the layout ×3, the combination ×2, "what is not here" ×2. README "Design" is about 1,600 lines of a third account.
5. The rationale for the usability developments lives only in records (§6(b)). Merge it before deleting them.
6. Lean comments cite records by path (35 lines to notes 1–3 and the xv6 proof of concept, 1 to the R5 proposal) and by "note N" (44). The gate does not check that a cited document exists.

## Questions for the owner

1. **The owner's input notes 1–3 and the xv6 proof of concept.** Keep them as provenance in `docs/history/`, together with the 35 path citations and 44 "note N" references in the code? Or move the provenance to the README and remove the citations from the Lean comments?
2. **The three round proposals (R3, R4, R5) and their archives** (1.05 MB, one with xv6-licensed files that `NOTICE` does not mention). Keep them as records, or rely on git history?
3. **Where should the prototype's documents live?** In `docs/`, with a line in the root README, or in `no-step-index/docs/`, self-contained?
4. **Foundation 1.** Should it get a short paper note of its own, made from `stratified-higher-order-ghost-state.md` §3–§8, or a longer §2 in `two-foundations.md`?
5. **`consistent-knowledge.md` §1.4 (robust knowledge), §1.6 (strata), §1.8 and the tokens rows.** Which of the libraries they describe are "the theory"? This decides about 3,000 words.
6. **The R5 plan `cris-syntax-plan.md`.** Keep it as the record of the current design's decisions after merging its §2 and §8 into `two-foundations.md` §5, or drop it?
