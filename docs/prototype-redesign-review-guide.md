# Reviewing the redesign of the prototype: the files, bottom-up

The package `no-step-index/` was redesigned by the plan of
`docs/prototype-redesign-model-and-program-logic.md`: two parts, the model and the program
logic, and one theory of self-reference, knowledge at a cut, with the other techniques as
libraries derived from it. This guide lists the files to read to review that work, in the order
of the imports, each with a remark on what to look at. It is short on purpose. The guide to the
whole package, with every file, is `docs/no-step-index-review-guide.md`.

The package was since redesigned on general higher-order ghost state, in the commits of this
branch after `374ca94`, the commit with the work of this guide. Since then the world is built
over any ghost state `GF`, the core of the model is the base, the tower, ghost state
(`Model/Ghost/`) and knowledge at a cut, and invariants and saved propositions are libraries of
ghost state. Read `374ca94` for `HEAD` in the commands below. Of the files listed here one
moved: `Model/Tower/Invariants.lean`
(row 3) is `Model/InvTower/Invariants.lean`, with `nspace_union`. The statements of the
files of rows 7, 13, 14, 19, 20, 23, 24 and 25 and of `ProgramLogic/Level/Compose.lean` (row 18)
are over `GF` (`IProp I B GF`, with `[InvIn GF U]` where invariants are used), and the root
module, the layer check and the documents of rows 26 to 30 describe the redesigned package.
The theory of that redesign is `docs/stratified-higher-order-ghost-state.md`, the files are
listed with what each holds in `docs/ghost-state-redesign-plan.md`, and
`docs/no-step-index-review-guide.md` is the guide to the package as it is. The package was then
divided by its two foundations, stratification and knowledge, in the commits after `5aac042`:
the layer check gives every directory a foundation (R6), and a module that uses both is in
`Model/Combined/` or `ProgramLogic/Combined/`. Of the files listed here two moved, and four gave
part of their content to another file. `Model/Knowledge/Tower.lean` (row 7) is
`Model/Combined/Support.lean`, and `ProgramLogic/Knowledge/ClaimsTower.lean` (row 20) is
`ProgramLogic/Combined/Claims.lean`. In `Model/Knowledge/Knowledge.lean` (row 4) what is known is
the meet of the generated knowledges, `known V`, and robust knowledge over a class of admissible
knowledges went to `Model/Knowledge/Robust.lean` as `knownAmong`; `knownAt u V` of row 5 is
`known (cutAt u V)`. `fits_measured` went from `Model/Regimes/BIMeasure.lean` (row 13) to
`Model/Combined/Support.lean`, so that file no longer imports the tower.
`Model/Labels/Block.lean` (row 14) keeps the contract of a block (`Block`, `SubBlock`,
`Block.Cut`); its solutions, `blockAt`, `blockLfp`, `blockGfp` and their theorems, went to
`Model/Combined/Block.lean`, and the open blocks of `Model/Labels/Signature.lean` to
`Model/Labels/OpenBlock.lean`. Of `ProgramLogic/Stored/Judgment.lean` (row 19), the stored
judgment over a cut of the tower (`storedAt`, `storedAt_eq_pwpAt`, `fits_storedAt`,
`storedAt_floor`) went to `ProgramLogic/Combined/Stored.lean`, and `pwpAt_floor` to
`ProgramLogic/Level/Level.lean`. Of the files that the list does not name,
`ProgramLogic/Knowledge/Licence.lean` is `ProgramLogic/Judgment/Licence.lean`,
`ProgramLogic/Knowledge/LicenceTower.lean` is `ProgramLogic/Level/Licence.lean`,
`Model/Contracts/DescentTower.lean` is `Model/Combined/Descent.lean`, and
`Model/InvTower/Cell.lean` is `Model/Inv/Cell.lean`;
`Examples/ProgramLogic/Knowledge/StoredTaskFlat.lean` was removed, and the examples of the two
foundations are in `Examples/Model/Foundations/` and `Examples/ProgramLogic/Foundations/`. Some
lattice declarations were renamed: `known_eq_gfp` of `Model/Regimes/Monotone.lean` (row 8) is
`knownAmong_eq_gfp`, and `known_of_antitone` (row 10) is `knownAmong_of_antitone`, beside
`known_generated_of_antitone` for what is known. In `docs/consistent-knowledge.md` (row 28) what
is known comes first (§1.2, Theorem 1), knowledge at a cut is §1.3 and Theorem 2, and robust
knowledge is §1.4 and Theorem 3; the rule R6 of the layer check (row 27) came with the division.
Every other declaration that a row names exists under its name, in the file that the row names
or in the file it went to.

The work is the commits `f1673f4..HEAD` of the branch `agent/no-step-index-theory`. The package
has 164 files. 137 of them were only moved: apart from comments and import lines their
text is what it was. The other 27 are the rows 1 to 25 below, in the order of the imports.
Paths are relative to `no-step-index/NoStepIndex/`.

- To see what changed in a file that existed: `git diff -M f1673f4 HEAD -- no-step-index/NoStepIndex/<old path> no-step-index/NoStepIndex/<new path>`. §5.1 of the proposal gives the old path of every file.
- To check everything: `cd no-step-index && scripts/check-all.sh` (build, layering, citations, the guide, lint, axioms). It ends with `all checks passed`.

"New" below means new declarations. "Moved" means declarations that existed, with their
statements and proofs unchanged, in another file.

## 1. The model

| | File | Lines | Remark |
|---|---|---|---|
| 1 | `Model/Order/Lattice.lean` | 774 | One lemma added, `pi_top_eq`, beside `pi_bot_eq`. Nothing else changed. |
| 2 | `Model/Inv/WSat.lean` | 418 | Receives `sep_bigSepL_of_persistent`, a lemma of the logic that was in the program logic (`ProgramLogic/Judgment/World.lean`). |
| 3 | `Model/Tower/Invariants.lean` | 435 | Receives `nspace_union`, a fact about sets of names that was in `ProgramLogic/Level/Compose.lean`. |
| 4 | `Model/Knowledge/Knowledge.lean` | 277 | What is left of the old file of 567 lines: consistency, the robust form, `known`, generated knowledges, the guard. Nothing in it is new. Check that no statement assumes a variance and that the file imports the order base only: `Lattice.Consistent.sound`, the one user of `gpaco`, has left (row 17). |
| 5 | `Model/Knowledge/Cut.lean` | 77 | **New, and the centre of the redesign.** `cutAt u V y = V (y ⊓ u) ⊓ u` and `knownAt u V`, what is known for `V` in the world closed at `u`. Its rules on a complete lattice: `knownAt_le`, `knownAt_consistent`, `le_knownAt`, `knownAt_self`, `knownAt_top`, `knownAt_eq_apply`, and `consistent_iff_exists_knownAt` (every consistent knowledge is knowledge at a cut). Short; read all of it. |
| 6 | `Model/Knowledge/BIKnowledge.lean` | 188 | The same in the logic. New: `knownAt` and six rules (`knownAt_le`, `knownAt_elim`, `knownAt_coind`, `knownAt_self`, `knownAt_top`, `knownAt_exact`), and `known_elim_true`. `known_eq_gfp` has left for the monotone regime (row 9). |
| 7 | `Model/Knowledge/Tower.lean` | 78 | Storage, the seventh rule. `FitsAll`, `fits_generated`, `fits_known`, `fits_guard` are moved from `ProgramLogic/Knowledge/ClaimsTower.lean`; `FitsAll.inf` and `fits_knownAt` are new: what is known at a cut that fits, for a validity that preserves fitting, fits. Rows 4 to 7 are the core; nothing in them assumes `Monotone`, `Antitone` or `Mono`. |
| 8 | `Model/Regimes/Monotone.lean` | 147 | The positive regime. Moved from `Model/Knowledge/Knowledge.lean`: `known_eq_gfp` with its companions, and the counterexamples for a mixed validity. New, at a cut: a closed cut gives an exact solution (`knownAt_eq_apply_of_monotone`), the open world the greatest fixed point (`knownAt_top_of_monotone`), the least closed cut the least (`knownAt_lfp`), and `lfp_eq_sInf_knownAt`. |
| 9 | `Model/Regimes/BIMonotone.lean` | 51 | The same in the logic, for `Mono`: `known_eq_gfp` (moved), `knownAt_unfold`, `knownAt_coind_mono`, `knownAt_top_eq_gfp`, `knownAt_lfp` (new). These are what blocks and the judgments use. |
| 10 | `Model/Regimes/Antitone.lean` | 74 | The negative regime. Moved: in the open world what is known is only `V ⊤` (`known_of_antitone`). New: at a cut what is known is what passes the cut (`knownAt_of_antitone`), and at the cut of what passes the tests it is that cut (`knownAt_tests`). This is what answers the old argument that knowledge is of no use for an antitone validity. |
| 11 | `Model/Regimes/Strata.lean` | 221 | Moved: the triangular validity `tri`, `knownStrat` and their theorems. New: `knownStratAt`, knowledge by recursion on the rank with a cut at every rank, and its three theorems. No client uses the new part yet. |
| 12 | `Model/Regimes/Measure.lean` | 56 | `Lattice.measured` and `le_of_le_measured` are moved; `knownAt_measured_le` is new. This is the closing that the model has: it uses no step. |
| 13 | `Model/Regimes/BIMeasure.lean` | 63 | New file, the measure in the logic and in the tower: `measured_intro`, `known_measured_le`, `fits_measured`. They were written for the example of row 25 and are general. One thing to judge: `Claims.tvalid_intro` and `Claims.tknown_twp` of `ProgramLogic/Knowledge/ClaimsTotal.lean` are the first two at the total judgment and are proved without them, because this file imports the tower and that one does not. |
| 14 | `Model/Labels/Block.lean` | 272 | **The one place where a definition changed.** New: `Block.Cut` (a cut at every rank that the operator maps into itself and that fits) and `blockAt`, with storage and unfolding proved once (`stratified_blockAt`, `blockAt_unfold`). `blockLfp` and `blockGfp` are now `blockAt` at the two extreme cuts, and their old definitions are the theorems `blockLfp_eq_lfp` and `blockGfp_eq_gfp`. The statements of all their lemmas are unchanged; check that, and that no client unfolds the two definitions. The old `Lib/Labels/Knowledge.lean` is dissolved here. |
| 15 | `Model/Contracts/Antitone.lean` | 309 | Read the end of the file. `Anchored` is not redefined: it stays three conditions on a partial order. New: `anchored_iff_knownAt` (on a complete lattice an anchored fixed point is knowledge at the cut of its tests), `Anchored.eq_knownAt`, `Anchored.knownAt_eq`, `Anchored.knownAt_tests`. The old `Lib/Contracts/Knowledge.lean` is dissolved here, and the docstrings no longer argue that the two are unrelated. |
| 16 | `Model/Scoped/Instance.lean` | 178 | Divided out of the old `Lib/Scoped/Instance.lean`: the registry, the heap, and the decoder with world satisfaction and updates. All moved. Check that it mentions no program. |

## 2. The program logic

| | File | Lines | Remark |
|---|---|---|---|
| 17 | `ProgramLogic/Coinduction/Closing.lean` | 47 | New file with one moved theorem, `Lattice.Consistent.sound`: for a judgment with the licence law, the judgment relative to a consistent knowledge is the plain judgment. It is the closing by a guard, the only theorem of the old `Lib/Knowledge/Knowledge.lean` that uses `gpaco`, and the model cannot have it. |
| 18 | `ProgramLogic/Judgment/World.lean`, `ProgramLogic/Level/Compose.lean` | 382, 145 | Each lost the lemma of rows 2 and 3. Nothing else. |
| 19 | `ProgramLogic/Stored/Judgment.lean` | 193 | The file that connects the two parts. New, at the end: `stored_eq_knownAt` (the stored judgment is knowledge in the open world of its step) and `twp_eq_knownAt` (the total judgment is knowledge at the least closed cut). `fits_storedAt` keeps its statement and is now one line from `fits_pwp_iface`: the stored judgment fits because it is the judgment. |
| 20 | `ProgramLogic/Knowledge/ClaimsTower.lean` | 130 | What stays after row 7 took the storage lemmas: `Claims.AtLevel` and its six theorems, unchanged. |
| 21 | `ProgramLogic/Scoped/Instance.lean` | 249 | What stays after row 16: the program parameters, the step at an index and the closed judgments, unchanged. |

## 3. HeapLang and the examples

| | File | Lines | Remark |
|---|---|---|---|
| 22 | `HeapLang/Scoped.lean` | 28 | New file with one moved instance, `liftsProgramG_heapLang`, so that the theory of scopes imports no HeapLang. |
| 23 | `Examples/Model/Order/MixedFixpoint.lean`, `Examples/ProgramLogic/Compose/MixedFixpoint.lean` | 201, 50 | One example divided in two. The lattice statements and `fits_mixedFix_of` are an example of the model; `fits_mixedFix_wpPre`, which mentions the judgment, stays with the program logic. |
| 24 | `Examples/Model/Knowledge/StoredUpdate.lean` | 420 | **New, and the test of the view** (§6 of the proposal: if it could not be written, the view was wrong). A knowledge that is no judgment: masked updates that open the invariants of their own rank are what is known for their validity, are stored at that rank (`fits_update`, `dec_slot_update`), and are run by whoever takes them out (`slot_run`). No program is mentioned. Read the module docstring, then `main` and `main_adequate`, which are closed. Two things to judge: the slot holds `□ G c` and not `G c`, and what cannot be had is stated in prose and not proved. |
| 25 | `Examples/Model/Knowledge/MeasuredUpdate.lean` | 577 | **New.** The closing that the model has: claims indexed by `Nat`, the measured validity of a masked update, and a claim whose proof runs the stored claim below it (`pre_stored`). Read the module docstring, then `stored_run`, `client_nat` (closed) and `not_stored_entails_false` (the example is not vacuous). About 200 of its lines are its own algebra of tokens and its sets of names. |

## 4. The package and the documents

| | File | Remark |
|---|---|---|
| 26 | `no-step-index/NoStepIndex.lean` | The root module, regrouped as model, program logic, HeapLang, examples. It is the quickest view of the new layout. |
| 27 | `no-step-index/scripts/check-layers.py` | Rewritten. The header states the rules R1 to R5 and the table of which directory may import which; the rest computes transitive imports. The actual import graph needs no exception. One thing to judge: R4 as written forbids an example of the model from reaching a language, not from importing `ProgramLogic/Coinduction/`; none does. |
| 28 | `docs/consistent-knowledge.md` | The theory, presented at a cut from the start. Read §1.4 (knowledge at a cut, Theorem 4), §1.5 (the regimes), §1.7 (the measure and the guard), §2.1 (what the model gives without a step, with the two examples) and §2.6 (what is fundamental and what is derived). Theorems were renumbered: the closing by a guard is Theorem 8. |
| 29 | `no-step-index/README.md` | Rewritten in two parts. Read "How to read this" (the parts, the layers, the statements that carry the development) and, under "Design", "The core and the libraries" with its paragraph on what changed and what it costs, "Knowledge at a cut", "The regimes of a validity", "Recursive blocks at a cut", "What the model gives without a program, and where it stops" and "Stored judgments as knowledge". |
| 30 | `docs/no-step-index-review-guide.md` | Regrouped as model, program logic, HeapLang, examples. The files to read first are marked ★ there; the main theorems are listed in `no-step-index/scripts/Axioms.lean`. |
| 31 | `docs/prototype-redesign-model-and-program-logic.md`, `docs/core-theory-and-consistent-knowledge-digest.md` | The plan and the view it follows, brought from the branch `agent/no-step-index-port`. Each opens with a note on how it reads from this branch and on where the result differs from the plan. |

## 5. What is not in the list, and how it was checked

- **The files that were only moved.** A dump of every declaration of the package, with a hash of its statement, was taken before and after. No name of `f1673f4` is gone, and no statement of a theorem changed. The only definitions whose value changed are `blockLfp` and `blockGfp` (row 14).
- **Comments.** The paths cited in comments follow the move. The module docstrings of the files above were rewritten to say what is the case now, and four other docstrings follow the new section numbers and the wording of the note.
- **Axioms.** The package declares none and contains no `sorry`. Every theorem and definition that is new since `f1673f4` was checked to depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **Not done.** The third candidate example of the proposal (world satisfaction stored at its own rank) is not written, and the open points of its §11 are open.
