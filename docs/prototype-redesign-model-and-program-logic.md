# Proposal: the prototype in two parts, a model and a program logic

This is a proposal for the prototype of the logic without step-indexing, the package
`no-step-index/` on the branch `agent/no-step-index-theory`. It follows the view of
`docs/core-theory-and-consistent-knowledge-digest.md`: the theory has two parts, a model and a
program logic, and the theory of self-reference belongs to the model.

**Status.** A proposal. That branch belongs to another lane and nothing on it was changed. The
proposal describes the package at commit `f1673f4`, and paths are relative to
`no-step-index/NoStepIndex/`. §9 says what was checked and how.

## 1. Summary

1. The theory is told in two parts. Part I, the model, is the logic, stratified storage and the
   theory of self-reference at one rank (exact solutions and consistent knowledge). Part II,
   the program logic, is the judgment, interfaces with the closing theorem, and the use of
   Part I for stored code.
2. The package gets two top-level parts, `Model/` and `ProgramLogic/`, and the examples are
   divided the same way.
3. One rule separates them: nothing in the model imports the program logic or a language.
4. The package is close to this already. Of 152 files, 146 move as they are. Three files are
   divided in two, and three single declarations move: one theorem up and two lemmas down
   (§5.2).
5. No definition and no statement changes. Two examples are added, as tests of the model with
   no program (§6).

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
  files without a program and five with one, `Lib/Tokens/` four and two, `Lang/` three and
  eight, and four directories of examples hold both kinds.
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
| I | Exact solutions | `gfp_unfold`, `gfp_coind`; `blockGfp`, `blockLfp`; `Lattice.Anchored` |
| I | Consistent knowledge | `Lattice.Robust.sSup`, `Lattice.known`, `Lattice.known_generated_consistent`, `Lattice.Generated.mem`; `known_elim`, `known_intro`, `known_coind` |
| I | What is known can be stored at its own rank | `fits_generated`, `fits_known` |
| I | Use from inside by a measure | `Lattice.le_of_le_measured` |
| I | Names at run time | `savedProp_agree`; `invFam_acc`, `invFam_register` |
| II | The judgment; it is a knowledge | `gwp`, `gwp_cofix`; `stored_eq_pwp` |
| II | Interfaces, the closing theorem, linking | `Lattice.gpaco_bot_sim`, `pwp_link`; `CallSpec.Implements.family` |
| II | The judgment in the model | `pwpAt`, `fits_storedAt`, `pwpAt_adequacy` |
| II | Claims | `Claims.valid`, `Claims.Consistent.pwp_close`, `Claims.known_pwp`, `Claims.AtLevel.fits_known` |
| II | Termination, tables, scopes, the language | `Claims.tknown_twp`, `CallSpec.Implements.invFam` |

Part II takes three things from Part I: the world `(S, d)`, the theorem that what is known
exists and fits, and the measure. It adds one thing that Part I cannot have, a guard. A proof
of a claim is parametric in the knowledge and cannot use a claim that it finds stored. A step
of a program lets it: the claim licenses a call, and the closing theorem removes the licence
afterwards.

## 4. The rule

- **R1.** No module of `Model/` imports a module of `ProgramLogic/`, of Iris-Lean's program
  logic (`Iris.ProgramLogic`), or of an object language (`Iris.HeapLang`).
- **R2.** Every module of `ProgramLogic/` reaches `Iris.ProgramLogic.Language` through its
  imports, except the modules of `ProgramLogic/Coinduction/`. So nothing that could be in the
  model is left in the program logic.
- **R3.** The examples follow R1 and R2, with `Examples/Model/` and `Examples/ProgramLogic/`.

R1 is the division. R2 keeps it sharp, and it has one listed exception.

**The exception.** `Core/Fixpoint/GPaco.lean` and `Core/Fixpoint/Simulation.lean` are order
theory and import no language. They are placed in the program logic, because their subject is
a judgment with steps, hypotheses and a guard, and the model does not use them once
`Lattice.Consistent.sound` has moved (§5.2). After the move the model contains no notion of a
step. The alternative is in §10.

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
| `Lib/Tokens/` | `InvFam`, `RegCam`, `Tokens`, `TokensTower` | `Model/Tokens/` | 4 | 1059 |
| `Lang/` | `Heap`, `HeapCam`, `HeapTower` | `Model/Heap/` | 3 | 890 |
| `Core/Fixpoint/` | `GPaco`, `Simulation` | `ProgramLogic/Coinduction/` | 2 | 413 |
| `Core/Program/` | all 12 files | `ProgramLogic/Judgment/` | 12 | 4235 |
| `Core/Program/Total/` | `Adequacy`, `Judgment` | `ProgramLogic/Judgment/Total/` | 2 | 598 |
| `Core/Level/` | all 4 files | `ProgramLogic/Level/` | 4 | 904 |
| `Lib/Stored/` | `Judgment` | `ProgramLogic/Level/`, as `Stored` | 1 | 167 |
| `Lib/Knowledge/` | `Claims`, `ClaimsTotal`, `ClaimsTower`, `Licence`, `LicenceTower` | `ProgramLogic/Knowledge/` | 5 | 1358 |
| `Lib/Tokens/` | `Adequacy`, `Table` | `ProgramLogic/Tokens/` | 2 | 157 |
| `Lib/Scoped/` | `Instance` | `ProgramLogic/Scoped/` | 1 | 423 |
| `Lang/` | `HeapAdequacy`, `HeapLang` | `ProgramLogic/Lang/` | 2 | 147 |
| `Lang/HeapLang/` | all 6 files | `ProgramLogic/Lang/HeapLang/` | 6 | 1282 |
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

| | Library | Examples |
|---|---|---|
| Model | 44 files, 11,515 lines | 15 files, 5,661 lines |
| Program logic | 37 files, 9,684 lines | 56 files, 26,212 lines |

### 5.2 The files that are divided

These are the places where a file of the program logic holds declarations that mention no
program.

| File | To the model | Stays, or goes to the program logic |
|---|---|---|
| `Lib/Knowledge/ClaimsTower.lean` | `FitsAll`, `FitsAll.sInf`, `fits_generated`, `fits_known`, `fits_guard`, as `Model/Knowledge/Tower.lean`. It imports `Core/Tower/FitsFix.lean` and `Lib/Knowledge/BIKnowledge.lean` | `Claims.AtLevel` and its theorems |
| `Lib/Scoped/Instance.lean` | the sections on the registry, the heap, and the decoder with world satisfaction and updates (`registryMonPred`, `heapGMonPred`, `liftDec`, `wsat_liftDec`, `inv_liftDec` and their lemmas: 15 declarations), as `Model/Scoped/Instance.lean`. It imports `Core/Inv/Invariants.lean` and `Lang/Heap.lean` | the program parameters, the step at an index, and the closed judgments (`programGMonPred`, `LiftsProgramG`, `monPred_at_pwp_closed`, `pwp_embed_closed`) |
| `Lib/Knowledge/Knowledge.lean` | everything but one theorem. The file then imports `Core/Fixpoint/Lattice.lean` in place of `Core/Fixpoint/Simulation.lean` | `Lattice.Consistent.sound`, the only user of `gpaco` in the file, as `ProgramLogic/Coinduction/Closing.lean` |
| `Examples/Compose/MixedFixpoint.lean` | the lattice statements and `fits_mixedFix_of`, as `Examples/Model/Order/MixedFixpoint.lean` | `fits_mixedFix_wpPre` |
| `Core/Level/Compose.lean` | `nspace_union`, a fact about sets of names, to `Core/Tower/Invariants.lean`, where `nspace` is defined | the rest |
| `Core/Program/World.lean` | `sep_bigSepL_of_persistent`, a lemma of the logic, to a file of `Core/Inv/` | the rest |

`Lattice.measured` and `Lattice.le_of_le_measured` stay in the model. They are the closing by a
measure, which uses no law of the judgment and no `gpaco`.

### 5.3 The layers inside each part

The present layer order is kept inside each part. A directory imports only directories above
it in this table. The second column is what each imports directly today, once the files of
§5.2 are divided.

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
| `ProgramLogic/Lang/` | `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `Model/Heap/` |
| `ProgramLogic/Knowledge/` | `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `Model/Knowledge/` |
| `ProgramLogic/Tokens/` | `ProgramLogic/Knowledge/`, `ProgramLogic/Lang/`, `Model/Tokens/` |
| `ProgramLogic/Scoped/` | `ProgramLogic/Lang/`, `Model/Scoped/`, `Model/Inv/` |

Two properties of the present layout are kept. The judgment does not know the tower:
`ProgramLogic/Judgment/` imports nothing of `Model/Tower/`. And the former libraries do not
import each other, apart from the model directory of the same name. `Core/` as a directory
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
are already the negative side of the same tests.

**The documents.** In `no-step-index/README.md` the section "The core and the derived
libraries" becomes the two parts and the table of §3. In `docs/consistent-knowledge.md`, §2.6
("What is fundamental and what is derived") is rewritten: stratification and the theory of
self-reference are the model, and the judgment relative to assumptions is the program logic,
which is the monotone regime with a guard. In `docs/no-step-index-review-guide.md`, sections 3
to 6 are regrouped as model, program logic and examples. The table of devices in §2.4 of the
note already supports the reading and does not change.

**The check.** `scripts/check-layers.py` checks R1 to R3 and the table of §5.3. R2 needs the
transitive imports, which the present script does not compute; it is a few lines.

## 7. What does not change

- No definition and no statement. In particular `gwp`, `Iface`, `Lattice.known`, `Claims` and
  the closing theorem are as they are.
- No name of a declaration, apart from the namespaces of the modules.
- The layer order inside what is now `Core/`, the rule that the judgment does not know the
  tower, and the rule that a library imports only what is below it.
- The scripts other than the layering check, apart from the paths that they list.

## 8. Order of work

Each step leaves the package building.

1. Divide the six files of §5.2 in place, in the present directories. After this step the
   division by imports is the table of §5.1.
2. Move the directories and rewrite the imports. This is mechanical: one map from old module
   names to new ones, applied to the sources, the root module and the scripts.
3. Replace the rules of `scripts/check-layers.py`.
4. Rewrite the three documents and the paths that the other documents cite
   (`scripts/check-citations.py` and `scripts/check-guide.py` find them).
5. Write the two examples of §6.

Step 2 renames every module, so every `import` line changes and so does every path cited in a
document. The branch has done renames of this kind before: the split into `Core/`, `Lang/` and
`Lib/`, and the move of the judgment in the tower to `Core/Level/`. A lighter variant keeps the
directories, does only steps 1, 3 and 4, and gives the check the table of §5.1 as a list. It
enforces the same division and does not show it in the paths. The full move is recommended.

## 9. What was checked, and what was not

- **Checked by a script on the import graph of `f1673f4`.** Every file is assigned once. No file
  assigned to the model imports a file assigned to the program logic, `Iris.ProgramLogic` or
  `Iris.HeapLang`. Every file assigned to the program logic reaches
  `Iris.ProgramLogic.Language`, except `GPaco.lean` and `Simulation.lean`. The model halves of
  the divided files were checked with the imports listed in §5.2. The order of §5.3 holds on
  the same graph.
- **Checked by a search of the sources.** The 35 library files of the program logic were scanned
  for declarations that mention no program vocabulary, and the candidates were read. That is
  how §5.2 was found. No declaration of `Knowledge.lean` other than `Lattice.Consistent.sound`
  uses a name declared in `GPaco.lean` or `Simulation.lean`. The search is textual, so a
  declaration that depends on a program only through a section variable could be missed in
  either direction; compiling the divided files settles it.
- **Not done.** Nothing was built, and no file of that branch was edited. The divided files and
  the two examples are not written.

## 10. Open questions for the owner

1. **Where `GPaco.lean` and `Simulation.lean` go.** Proposed: the base of the program logic
   (§4). The alternative puts them in `Model/Order/`. Then the model is exactly the files that
   import no language, R2 has no exception and `Knowledge.lean` is not divided, but the model
   contains the closing theorem, whose subject is a judgment.
2. **The heap.** `Lang/Heap.lean`, `Lang/HeapCam.lean` and `Lang/HeapTower.lean` are ghost
   state and import no language, so the rule puts them in the model. They exist for HeapLang.
   Keeping them with the language would need a second exception to R2.
3. **Names.** `Model/` and `ProgramLogic/` follow the port (`Lantana/BaseLogic/`,
   `Lantana/ProgramLogic/`). `ProgramLogic/Judgment/Judgment.lean` repeats a word, and
   `ProgramLogic/Knowledge/` could be `ProgramLogic/Claims/`.
4. **The examples of contracts.** `Examples/Contracts/Switch/` and three more files define
   their machines themselves and import no language, so they are examples of the model. That
   is the rule applied, and it is also evidence for the view: the antitone regime is worked out
   with no judgment.
5. **The port.** Nothing changes for it now. If consistent knowledge is ported later, the same
   division applies: knowledge to `Lantana/BaseLogic/`, the licence and claims to
   `Lantana/ProgramLogic/`.
