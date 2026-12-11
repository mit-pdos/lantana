# Proposal: the prototype in two parts, a model and a program logic

This is a proposal for the prototype of the logic without step-indexing, the package
`no-step-index/` on the branch `agent/no-step-index-theory`. It follows the view of
`docs/core-theory-and-consistent-knowledge-digest.md`: the theory has two parts, a model and a
program logic, and the theory of self-reference belongs to the model.

**Status.** A proposal, with the owner's decisions of 2026-12-11 recorded below. That branch
belongs to another lane and nothing on it was changed. The proposal describes the package at
commit `f1673f4`, and paths are relative to `no-step-index/NoStepIndex/`. §10 says what was
checked and how.

**Decided by the owner.**

1. `GPaco.lean` and `Simulation.lean` go to the base of the program logic (§4).
2. The directory `Lang/` is split into the general theory and HeapLang as an instance. The
   general theory, which is the heap, goes to the two parts by the rule; all of it is in the
   model. HeapLang gets a directory of its own, `HeapLang/`.
3. The directories are moved. The lighter variant that only checks the division is not taken.
4. Another agent carries the work out.
5. Knowledge at a cut, `knownAt`, is added to the package (§7).

## 1. Summary

1. The theory is told in two parts. Part I, the model, is the logic, stratified storage and
   the theory of self-reference at one rank, which is consistent knowledge with its exact
   regimes. Part II, the program logic, is the judgment, interfaces with the closing theorem,
   and the use of Part I for stored code.
2. The package gets three top-level directories. `Model/` and `ProgramLogic/` are the theory,
   and it is general in the object language. `HeapLang/` is the instance. The examples are
   divided as the theory is.
3. The rule: the model imports nothing of the program logic or of a language, and the theory
   imports nothing of HeapLang.
4. The package is close to this already. Of 152 files, 146 move as they are. Three files are
   divided, and three single declarations move: one theorem up and two lemmas down (§5.2).
5. No definition and no statement changes. One file is added to the model: knowledge at a
   cut, the single construction that covers the exact solutions (§7). Two examples are added,
   as tests of the model with no program (§6).

## 2. Why

In Iris the later belongs to the base logic. It makes storage sound and it makes
self-referential definitions meaningful, and the program logic is built on top. The prototype
replaces the later, so what replaces it belongs where the later was. The digest argues this in
its §1. Seen this way, the present layout has three defects.

- **The theory of self-reference comes after the judgment.** `Lib/Knowledge/Knowledge.lean` and
  `Lib/Knowledge/BIKnowledge.lean` import no program, and neither do `Lib/Labels/` and
  `Lib/Contracts/`. They are libraries above a core that contains the judgment, and the
  documents say that the judgment gives self-reference its meaning. A reader who asks where
  impredicativity comes from is sent to a definition of the weakest precondition.
- **The division exists only inside `Core/`.** `Core/Tower/` does not import `Core/Program/`,
  and `Core/Level/` joins them. Above the core the two are mixed: `Lib/Knowledge/` has two
  files without a program and five with one, and four directories of examples hold both kinds.
- **The model's theory is not tested alone.** The examples that use `known` are the five files
  of `Examples/Knowledge/`, and all are programs. No example without a program imports the
  knowledge library. So the package does not show what consistent knowledge gives without the
  judgment, nor where it stops.

## 3. The theory in two parts

| | Chapter | Main statements |
|---|---|---|
| I | Propositions, invariants over a registry and a decoder | `inv_alloc`, `inv_acc` |
| I | Stratified storage | `Fits`, `floor_intro`, `floor_elim`, `invP_alloc`, `invP_acc`; the limit `not_fits_invP` |
| I | Self-reference at one rank: names and a decoder | `dec`, `Stratified` |
| I | Consistent knowledge, the theory of self-reference | `Lattice.Robust.sSup`, `Lattice.known`, `Lattice.known_generated_consistent`, `Lattice.Generated.mem`; `known_elim`, `known_intro`, `known_coind` |
| I | Its exact regimes | `Lattice.known_generated_eq_gfp`, `blockGfp_eq_known`; `blockLfp`; `Lattice.Anchored.consistent`; `Lattice.knownStrat_eq_of_const` |
| I | What is known can be stored at its own rank | `fits_generated`, `fits_known` |
| I | Use from inside by a measure | `Lattice.le_of_le_measured` |
| I | Names at run time | `savedProp_agree`; `invFam_acc`, `invFam_register` |
| II | The judgment; it is a knowledge | `gwp`, `gwp_cofix`; `stored_eq_pwp` |
| II | Interfaces, the closing theorem, linking | `Lattice.gpaco_bot_sim`, `pwp_link`; `CallSpec.Implements.family` |
| II | The judgment in the model | `pwpAt`, `fits_storedAt`, `pwpAt_adequacy` |
| II | Claims | `Claims.valid`, `Claims.Consistent.pwp_close`, `Claims.known_pwp`, `Claims.AtLevel.fits_known` |
| II | Termination, tables, scopes | `Claims.tknown_twp`, `CallSpec.Implements.invFam` |

Part II takes three things from Part I: the world `(S, d)`, the theorem that what is known
exists and fits, and the measure. It adds one thing that Part I cannot have, a guard. A proof
of a claim is parametric in the knowledge and cannot use a claim that it finds stored. A step
of a program lets it: the claim licenses a call, and the closing theorem removes the licence
afterwards.

Consistent knowledge does not depend on how the judgment is defined. The total judgment `twp`
is a least fixed point with no `gpaco`, and claims work for it by the measure.

## 4. The rule

- **R1.** No module of `Model/` imports a module of `ProgramLogic/` or `HeapLang/`, of
  Iris-Lean's program logic (`Iris.ProgramLogic`), or of an object language (`Iris.HeapLang`).
- **R2.** No module of `ProgramLogic/` imports a module of `HeapLang/` or of `Iris.HeapLang`.
  Every module of `ProgramLogic/` reaches `Iris.ProgramLogic.Language` through its imports,
  except the modules of `ProgramLogic/Coinduction/`. So nothing that could be in the model is
  left in the program logic.
- **R3.** Every module of `HeapLang/` reaches `Iris.HeapLang` through its imports. With R1 and
  R2 this says that a file of the library mentions HeapLang exactly when it is in `HeapLang/`:
  the theory is general in the language, and nothing general is left in the instance.
- **R4.** A file of `Examples/Model/` does not reach a language through its imports, and a file
  of `Examples/ProgramLogic/` does.

**The exception of R2.** `Core/Fixpoint/GPaco.lean` and `Core/Fixpoint/Simulation.lean` are
order theory and import no language. They are placed in the program logic, because their
subject is a judgment with steps, hypotheses and a guard, and the model does not use them once
`Lattice.Consistent.sound` has moved (§5.2). After the move the model contains no notion of a
step.

## 5. The division of the code

### 5.1 Every file

The table assigns each of the 152 files once. A row that does not name its files covers the
whole directory.

| Now | Files | Proposed | Files | Lines |
|---|---|---|---|---|
| `Core/Logic/` | `Instance`, `Own`, `Pred` | `Model/Logic/` | 3 | 539 |
| `Core/Algebra/` | `Cell` | `Model/Algebra/` | 1 | 128 |
| `Core/Fixpoint/` | `BIFix`, `Lattice` | `Model/Order/` | 2 | 900 |
| `Core/Inv/` | all 7 files | `Model/Inv/` | 7 | 1513 |
| `Core/Tower/` | all 13 files | `Model/Tower/` | 13 | 3828 |
| `Lib/Knowledge/` | `BIKnowledge`, `Knowledge` | `Model/Knowledge/` | 2 | 697 |
| `Lib/Labels/` | all 4 files | `Model/Labels/` | 4 | 752 |
| `Lib/Contracts/` | all 5 files | `Model/Contracts/` | 5 | 1209 |
| `Lang/` | `Heap`, `HeapCam`, `HeapTower` | `Model/Heap/` | 3 | 890 |
| `Lib/Tokens/` | `InvFam`, `RegCam`, `Tokens`, `TokensTower` | `Model/Tokens/` | 4 | 1059 |
| `Core/Fixpoint/` | `GPaco`, `Simulation` | `ProgramLogic/Coinduction/` | 2 | 413 |
| `Core/Program/` | all 12 files | `ProgramLogic/Judgment/` | 12 | 4235 |
| `Core/Program/Total/` | `Adequacy`, `Judgment` | `ProgramLogic/Judgment/Total/` | 2 | 598 |
| `Core/Level/` | all 4 files | `ProgramLogic/Level/` | 4 | 904 |
| `Lib/Stored/` | `Judgment` | `ProgramLogic/Level/`, as `Stored` | 1 | 167 |
| `Lib/Knowledge/` | `Claims`, `ClaimsTotal`, `ClaimsTower`, `Licence`, `LicenceTower` | `ProgramLogic/Knowledge/` | 5 | 1358 |
| `Lib/Tokens/` | `Table` | `ProgramLogic/Tokens/` | 1 | 62 |
| `Lib/Scoped/` | `Instance` | `ProgramLogic/Scoped/` | 1 | 423 |
| `Lang/` | `HeapAdequacy`, `HeapLang` | `HeapLang/`; `HeapAdequacy` as `Adequacy` | 2 | 147 |
| `Lang/HeapLang/` | all 6 files | `HeapLang/` | 6 | 1282 |
| `Lib/Tokens/` | `Adequacy` | `HeapLang/`, as `TokensAdequacy` | 1 | 95 |
| `Examples/Basics/` | `NegativeFixpoint`, `ProofMode` | `Examples/Model/Basics/` | 2 | 151 |
| `Examples/Labels/` | `Calculations`, `LabelSum`, `Lookup`, `Saved`, `WorldUpdate` | `Examples/Model/Labels/` | 5 | 1978 |
| `Examples/Contracts/` | `Continuation`, `PositiveCone`, `RelationalTests` | `Examples/Model/Contracts/` | 3 | 1817 |
| `Examples/Contracts/Switch/` | all 4 files | `Examples/Model/Contracts/Switch/` | 4 | 1618 |
| `Examples/Static/` | `NoUniversalTable` | `Examples/Model/Tokens/` | 1 | 97 |
| `Examples/Basics/` | `HeapLangBasic`, `InvNotCovariant`, `Nested`, `OrdinalHeap` | `Examples/ProgramLogic/Basics/` | 4 | 989 |
| `Examples/Labels/` | `NodeInvariants`, `SameInvariantWP` | `Examples/ProgramLogic/Labels/` | 2 | 1010 |
| `Examples/Contracts/` | `ContinuationInvariant`, `SlotContract` | `Examples/ProgramLogic/Contracts/` | 2 | 1545 |
| `Examples/Static/` | the other 6 files | `Examples/ProgramLogic/Static/` | 6 | 2922 |
| `Examples/Library/` | all 7 files | `Examples/ProgramLogic/Library/` | 7 | 3353 |
| `Examples/Compose/` | all 4 files | `Examples/ProgramLogic/Compose/` | 4 | 1292 |
| `Examples/Knowledge/` | all 5 files | `Examples/ProgramLogic/Knowledge/` | 5 | 2091 |
| `Examples/Stored/` | `StoredCodeFloor`, `TaskQueueFloor` | `Examples/ProgramLogic/Stored/` | 2 | 1686 |
| `Examples/Tokens/` | all 10 files | `Examples/ProgramLogic/Tokens/` | 10 | 3960 |
| `Examples/Scoped/` | `LockScoped` | `Examples/ProgramLogic/Scoped/` | 1 | 1037 |
| `Examples/Kernel/` | all 13 files | `Examples/ProgramLogic/Kernel/` | 13 | 6327 |

Before the divisions of §5.2, the totals are:

| | Files | Lines |
|---|---|---|
| `Model/` | 44 | 11,515 |
| `ProgramLogic/` | 28 | 8,160 |
| `HeapLang/` | 9 | 1,524 |
| `Examples/Model/` | 15 | 5,661 |
| `Examples/ProgramLogic/` | 56 | 26,212 |

**How `Lang/` is split.** Three of its files are general: the interface of a heap
(`Heap.lean`), its algebra (`HeapCam.lean`) and the heap in the tower (`HeapTower.lean`). They
are stated over any types of locations and values and import no language, so they are in the
model. `Lib/Tokens/TokensTower.lean`, which models the token interface on a base with that
heap, is general in the same way. The other eight files of `Lang/` are about HeapLang: the
instance of the judgment, its laws, tactics and adequacy. `Lib/Tokens/Adequacy.lean` is
adequacy of HeapLang programs with tokens. These nine are `HeapLang/`. No file of `Lang/` is
general and about programs, so nothing of it goes to `ProgramLogic/`.

### 5.2 The files that are divided

| File | To the model | Stays, or goes elsewhere |
|---|---|---|
| `Lib/Knowledge/ClaimsTower.lean` | `FitsAll`, `FitsAll.sInf`, `fits_generated`, `fits_known`, `fits_guard`, as `Model/Knowledge/Tower.lean`. It imports `Core/Tower/FitsFix.lean` and `Lib/Knowledge/BIKnowledge.lean` | `Claims.AtLevel` and its theorems stay |
| `Lib/Scoped/Instance.lean` | the sections on the registry, on the heap, and on the decoder with world satisfaction and updates (`registryMonPred`, `heapGMonPred`, `liftDec`, `wsat_liftDec`, `inv_liftDec` and their lemmas), as `Model/Scoped/Instance.lean`. It imports `Core/Inv/Invariants.lean` and `Lang/Heap.lean` | the program parameters, the step at an index and the closed judgments stay (`programGMonPred`, `LiftsProgramG`, `monPred_at_pwp_closed`, `pwp_embed_closed`). The one declaration about HeapLang, the instance `liftsProgramG_heapLang`, goes to `HeapLang/Scoped.lean` |
| `Lib/Knowledge/Knowledge.lean` | everything but one theorem. The file then imports `Core/Fixpoint/Lattice.lean` in place of `Core/Fixpoint/Simulation.lean` | `Lattice.Consistent.sound`, the only user of `gpaco` in the file, goes to `ProgramLogic/Coinduction/Closing.lean` |
| `Examples/Compose/MixedFixpoint.lean` | the lattice statements and `fits_mixedFix_of`, as `Examples/Model/Order/MixedFixpoint.lean` | `fits_mixedFix_wpPre` stays |
| `Core/Level/Compose.lean` | `nspace_union`, a fact about sets of names, to `Core/Tower/Invariants.lean`, where `nspace` is defined | the rest stays |
| `Core/Program/World.lean` | `sep_bigSepL_of_persistent`, a lemma of the logic, to a file of `Core/Inv/` | the rest stays |

`Lattice.measured` and `Lattice.le_of_le_measured` stay in the model. They are the closing by a
measure, which uses no law of the judgment and no `gpaco`.

### 5.3 The layers

The present layer order is kept. A directory imports only directories above it in this table.
The second column is what each imports directly, once the files of §5.2 are divided.

| Directory | Imports |
|---|---|
| `Model/Order/`, `Model/Logic/`, `Model/Algebra/` | nothing of the package |
| `Model/Inv/` | `Model/Logic/` |
| `Model/Tower/` | `Model/Order/`, `Model/Logic/`, `Model/Algebra/`, `Model/Inv/` |
| `Model/Knowledge/` | `Model/Order/`; `Model/Tower/` in `Tower.lean` only |
| `Model/Labels/` | `Model/Tower/`, `Model/Knowledge/` |
| `Model/Contracts/` | `Model/Order/`, `Model/Tower/`, `Model/Knowledge/` |
| `Model/Heap/` | `Model/Tower/` |
| `Model/Tokens/` | `Model/Tower/`, `Model/Heap/` |
| `Model/Scoped/` | `Model/Inv/`, `Model/Heap/` |
| `ProgramLogic/Coinduction/` | `Model/Order/`; `Model/Knowledge/` in `Closing.lean` only |
| `ProgramLogic/Judgment/` | `ProgramLogic/Coinduction/`, `Model/Order/`, `Model/Inv/` |
| `ProgramLogic/Level/` | `ProgramLogic/Judgment/`, `Model/Tower/`, `Model/Knowledge/` |
| `ProgramLogic/Knowledge/` | `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `Model/Knowledge/` |
| `ProgramLogic/Tokens/` | `ProgramLogic/Knowledge/`, `Model/Tokens/` |
| `ProgramLogic/Scoped/` | `ProgramLogic/Judgment/`, `Model/Scoped/`, `Model/Inv/` |
| `HeapLang/` | `Model/Heap/`, `Model/Tokens/`, `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `ProgramLogic/Scoped/` |

Two properties of the present layout are kept. The judgment does not know the tower:
`ProgramLogic/Judgment/` imports nothing of `Model/Tower/`. And the former libraries do not
import each other, apart from the model directory of the same name. A third appears: no
directory of the program logic imports the heap. The heap and the judgment meet in `HeapLang/`
only. `Core/` as a directory
disappears. What it meant, the files that every library is built from, is the upper rows of
each half of this table.

## 6. Changes beyond moving

**The judgment is stated as a knowledge where it is defined.** `Lib/Stored/Judgment.lean`
defines the stored judgment as `known (wpStep S d J)` and proves that it is the judgment
(`stored_eq_pwp`). With knowledge below the judgment, this is no longer a library fact. It is
the statement that connects the two parts, and the file sits beside the judgment at a level.
One remark: `fits_pwp_bot` and `fits_storedAt` prove the same fact in two ways, by the fixed
point (`fits_gfp_of`) and by induction on the generation (`generated_mem`). One of the two
proofs is enough.

**Two examples test the model alone.** Neither is written yet.

- *A knowledge that is no judgment, stored at the rank it speaks of.* A validity built from
  invariants and updates only, a label of rank `r` that decodes to `known V c` by `fits_known`,
  and a client outside the proofs of claims that opens the invariant and unfolds the claim by
  `known_elim`. It shows what the model gives without a step.
- *A stored view shift with a measure.* Claims indexed by a well-founded order, validity
  `Lattice.measured` at an update, and a claim whose proof applies a stored claim below it. It
  shows the closing that the model does have.

If the first cannot be written, the view of the digest is wrong at that point and the documents
should say so. `Examples/Labels/WorldUpdate.lean` and `Examples/Basics/NegativeFixpoint.lean`
are already the negative side of the same tests. A third candidate, in the monotone regime, is
world satisfaction stored in an invariant of its own rank (§7 of the digest); the package has
its lemmas (`wsat_mono`, `wsat_union`) and no example.

**The documents.** In `no-step-index/README.md` the section "The core and the derived
libraries" becomes the two parts and the table of §3. In `docs/consistent-knowledge.md`, §2.6
("What is fundamental and what is derived") is rewritten: stratification and consistent
knowledge are the model, and the judgment relative to assumptions is the program logic, which
is the monotone regime with a guard. In `docs/no-step-index-review-guide.md`, sections 3 to 6
are regrouped as model, program logic, HeapLang and examples. The table of devices in §2.4 of
the note already supports the reading and does not change.

**The check.** `scripts/check-layers.py` checks R1 to R4 and the table of §5.3. R2 and R4 need
the transitive imports, which the present script does not compute; it is a few lines.

## 7. One theory of self-reference: knowledge at a cut

The owner asked whether the exact solutions can be unified with consistent knowledge, and
decided that the construction of this section is added to the package. The relation is this.

- **Every exact solution is a consistent knowledge**, and consistency is all that soundness
  asks. So there is one notion already. What differs is how a consistent knowledge is obtained.
- **`known` is the one that needs no choice.** It exists for any validity and it is modular:
  knowledges justified separately are justified together.
- **The exact solutions exist where the validity has a variance, and each gives something that
  `known` does not.** The greatest solution of a monotone validity is `known` itself
  (`Lattice.known_generated_eq_gfp`, `blockGfp_eq_known`). The least solution is smaller and
  gives induction and termination. The anchored fixed point of an antitone validity is larger,
  where `known` is only `V ⊤`; it needs a chosen set of tests, and two choices need not have a
  common consistent upper bound. Recursion on the rank is the stratified knowledge when no
  stratum mentions itself (`Lattice.knownStrat_eq_of_const`).

**They are one construction with one parameter.** Close the world at a knowledge `u`:

    cutAt u V y = V (y ⊓ u) ⊓ u            knownAt u V = known (Generated (cutAt u V)) (cutAt u V)

| Statement | Name in the appendix |
|---|---|
| for any `V` and `u`, `knownAt u V ≤ u` and it is consistent for `V` | `knownAt_le`, `knownAt_consistent` |
| every consistent `x` is `knownAt x V`; so the consistent knowledges are the values of `knownAt` | `knownAt_self`, `consistent_iff_exists_knownAt` |
| the open world: `knownAt ⊤ V` is what is known | `knownAt_top` |
| monotone `V`: at `⊤` the greatest fixed point, at the least fixed point the least fixed point, in general the greatest consistent knowledge below `u` | `knownAt_top_of_monotone`, `knownAt_lfp`, `le_knownAt_of_monotone` |
| antitone `V`: `knownAt u V = V u ⊓ u`; at an anchored fixed point `d` it is `d`; from the tests alone it is `C t` when `C t ≤ C (C t)` | `knownAt_of_antitone`, `Anchored.knownAt_eq`, `knownAt_tests` |

These were compiled against `Core/Fixpoint/Lattice.lean`, `Lib/Knowledge/Knowledge.lean` and
`Lib/Contracts/Antitone.lean` of `f1673f4`, in a scratch directory. The source is the appendix.
They are statements on lattices.

The second row is close to a tautology: a consistent knowledge is the top of the world closed
at itself. The content is the first row, that any cut gives a consistent knowledge, and the
reading: what is known is knowledge in an open world, and an exact solution is knowledge in a
world closed at a chosen cut.

**What is added.**

1. A file of the model, `Model/Knowledge/Cut.lean`, with the first block of the appendix. It
   imports `Knowledge.lean` only.
2. `Anchored.knownAt_eq`, the second block of the appendix, in `Model/Contracts/Knowledge.lean`.
   It cannot be in `Model/Knowledge/`, which does not import `Model/Contracts/`.
3. The forms in the logic, beside `known` in `BIKnowledge.lean`, and in the tower, in
   `Model/Knowledge/Tower.lean`. They are not written. The statements expected are these.

        knownAt u V c ⊢ u c
        knownAt u V c ⊢ V (knownAt u V) c
        FitsAll b u → (∀ G, FitsAll b G → FitsAll b (V G)) → FitsAll b (knownAt u V)

   The last should follow from `fits_known` at `cutAt u V`, since meets preserve fitting
   (`FitsAll.sInf`).
4. In `Model/Labels/Knowledge.lean`, the least interpretation of a block as knowledge at a cut
   (`blockLfp`, by `knownAt_lfp`). It is not written.
5. In the documents, consistent knowledge is the one theory of self-reference, and the exact
   solutions are presented after it as its regimes. The digest is already written so.

`Model/Labels/` and `Model/Contracts/` stay as they are otherwise. They hold more than a
construction: label signatures, saved propositions, descent, reflection.

**What the unification does not remove.** The choice of the cut and the proof that the result
is a fixed point are the content of the exact techniques, and they stay. So do the proof
principles of a regime, induction for a least fixed point in particular. Recursion on the rank
is related to knowledge by a theorem and cannot be defined by it, because the tower is what
builds the lattice of propositions.

## 8. What does not change

- No definition and no statement. In particular `gwp`, `Iface`, `Lattice.known`, `Claims` and
  the closing theorem are as they are.
- No name of a declaration, apart from the namespaces of the modules.
- The layer order inside what is now `Core/`, the rule that the judgment does not know the
  tower, and the rule that a library imports only what is below it.
- The scripts other than the layering check, apart from the paths that they list.

## 9. Order of work

Each step leaves the package building.

1. Divide the six files of §5.2 in place, in the present directories. After this step the
   division by imports is the table of §5.1.
2. Move the directories and rewrite the imports. This is mechanical: one map from old module
   names to new ones, applied to the sources, the root module and the scripts. It touches 439
   import lines and 268 paths cited in docstrings.
3. Replace the rules of `scripts/check-layers.py`.
4. Rewrite the three documents and the paths that the other documents cite, about 900 in 19
   documents (`scripts/check-citations.py` and `scripts/check-guide.py` find them).
5. Add knowledge at a cut (§7): the two blocks of the appendix, then the forms in the logic
   and in the tower.
6. Write the two examples of §6.

## 10. What was checked, and what was not

- **Checked by a script on the import graph of `f1673f4`**, with the imports of the divided
  files replaced by the imports listed in §5.2. Every file is assigned once. No file assigned to
  the model imports a file assigned to the program logic or to `HeapLang/`, nor
  `Iris.ProgramLogic` or `Iris.HeapLang`. No file assigned to the program logic imports a file
  assigned to `HeapLang/`, and each reaches `Iris.ProgramLogic.Language`, except `GPaco.lean`
  and `Simulation.lean`. A file of the library reaches `Iris.HeapLang` exactly when it is
  assigned to `HeapLang/`. The examples satisfy R4. The order of §5.3 holds.
- **Checked by a search of the sources.** The library files of the program logic were scanned
  for declarations that mention no program vocabulary, and the candidates were read. That is
  how §5.2 was found. No declaration of `Knowledge.lean` other than `Lattice.Consistent.sound`
  uses a name declared in `GPaco.lean` or `Simulation.lean`. The search is textual, so a
  declaration that depends on a program only through a section variable could be missed in
  either direction; compiling the divided files settles it.
- **Checked in Lean.** The two blocks of the appendix, as printed, against five files of the
  package compiled alone.
- **Not done.** The package was not built, and no file of that branch was edited. The divided
  files, the two examples, and the statements of §7 in the logic, in the tower and for blocks
  are not written.

## 11. Still open

1. **Names.** `Model/` and `ProgramLogic/` follow the port (`Lantana/BaseLogic/`,
   `Lantana/ProgramLogic/`). `ProgramLogic/Judgment/Judgment.lean` repeats a word, and
   `ProgramLogic/Knowledge/` could be `ProgramLogic/Claims/`.
2. **The examples of contracts.** `Examples/Contracts/Switch/` and three more files define
   their machines themselves and import no language, so they are examples of the model. That
   is the rule applied. It also shows that the antitone regime is worked out with no judgment.
3. **The port.** Nothing changes for it now. If consistent knowledge is ported later, the same
   division applies: knowledge to `Lantana/BaseLogic/`, the licence and claims to
   `Lantana/ProgramLogic/`.

## Appendix: the Lean source of §7

The first block is the new file. Before the move its path is `Lib/Knowledge/Cut.lean`.

    import NoStepIndex.Lib.Knowledge.Knowledge

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L]

    /-- The validity `V` in the world closed at `u`: knowledge is read below `u`, and only
    what is below `u` is valid. -/
    def cutAt (u : L) (V : L → L) (y : L) : L := V (y ⊓ u) ⊓ u

    /-- What is known in the world closed at `u`. -/
    def knownAt (u : L) (V : L → L) : L := known (Generated (cutAt u V)) (cutAt u V)

    variable {V : L → L} {u x : L}

    theorem inf_eq_left' {a b : L} (h : a ≤ b) : a ⊓ b = a :=
      le_antisymm inf_le_left (le_inf (le_refl a) h)

    theorem inf_eq_right' {a b : L} (h : b ≤ a) : a ⊓ b = b :=
      le_antisymm inf_le_right (le_inf h (le_refl b))

    theorem knownAt_le : knownAt u V ≤ u := by
      have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_generated_consistent
      exact le_trans h inf_le_right

    theorem knownAt_consistent : Consistent V (knownAt u V) := by
      have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_generated_consistent
      have h' : knownAt u V ≤ V (knownAt u V ⊓ u) := le_trans h inf_le_left
      rw [inf_eq_left' knownAt_le] at h'
      exact h'

    theorem knownAt_self (h : Consistent V x) : knownAt x V = x := by
      apply le_antisymm knownAt_le
      refine Robust.le_known ?_
      intro y _ hxy
      show x ≤ V (y ⊓ x) ⊓ x
      rw [inf_eq_right' hxy]
      exact le_inf h (le_refl x)

    theorem consistent_iff_exists_knownAt : Consistent V x ↔ ∃ u, knownAt u V = x :=
      ⟨fun h => ⟨x, knownAt_self h⟩, fun ⟨_, e⟩ => e ▸ knownAt_consistent⟩

    theorem cutAt_top : cutAt (⊤ : L) V = V := by
      funext y
      show V (y ⊓ ⊤) ⊓ ⊤ = V y
      rw [inf_eq_left' (le_top y), inf_eq_left' (le_top (V y))]

    theorem knownAt_top : knownAt (⊤ : L) V = known (Generated V) V := by
      unfold knownAt; rw [cutAt_top]

    theorem knownAt_top_of_monotone (hV : Monotone V) : knownAt (⊤ : L) V = gfp V := by
      rw [knownAt_top, known_generated_eq_gfp hV]

    theorem knownAt_lfp (hV : Monotone V) : knownAt (lfp V) V = lfp V :=
      knownAt_self (le_of_eq (lfp_unfold hV))

    theorem le_knownAt_of_monotone (hV : Monotone V) (hx : Consistent V x) (hxu : x ≤ u) :
        x ≤ knownAt u V := by
      refine Robust.le_known ?_
      intro y _ hxy
      show x ≤ V (y ⊓ u) ⊓ u
      exact le_inf (le_trans hx (hV (le_inf hxy hxu))) hxu

    theorem known_generated_of_antitone (hV : Antitone V) : known (Generated V) V = V ⊤ :=
      le_antisymm (Generated.known_le_apply generated_top)
        (Robust.le_known fun y _ _ => hV (le_top y))

    theorem cutAt_antitone (hV : Antitone V) : Antitone (cutAt u V) := fun _ _ h =>
      le_inf (le_trans inf_le_left (hV (le_inf (le_trans inf_le_left h) inf_le_right)))
        inf_le_right

    theorem knownAt_of_antitone (hV : Antitone V) : knownAt u V = V u ⊓ u := by
      unfold knownAt
      rw [known_generated_of_antitone (cutAt_antitone hV)]
      show V (⊤ ⊓ u) ⊓ u = V u ⊓ u
      rw [inf_eq_right' (le_top u)]

    theorem knownAt_tests {C : L → L} {t : L} (hC : Antitone C) (hc : C t ≤ C (C t)) :
        knownAt (C t) C = C t := by
      rw [knownAt_of_antitone hC]
      exact inf_eq_right' hc

    end Lattice
    end NoStepIndex

The second block is the statement for anchored fixed points, for `Lib/Contracts/Knowledge.lean`.
It is printed with the imports that it needs.

    import NoStepIndex.Lib.Knowledge.Cut
    import NoStepIndex.Lib.Contracts.Antitone

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L]

    theorem Anchored.knownAt_eq {C : L → L} {t d : L} (h : Anchored C t d) :
        knownAt d C = d :=
      knownAt_self h.compatible

    end Lattice
    end NoStepIndex
