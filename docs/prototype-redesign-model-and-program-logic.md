# Proposal: the prototype in two parts, with one core theory of self-reference

This is a proposal for the prototype of the logic without step-indexing, the package
`no-step-index/` on the branch `agent/no-step-index-theory`. It follows the view of
`docs/core-theory-and-consistent-knowledge-digest.md`: the theory has two parts, a model and a
program logic, and the theory of self-reference belongs to the model. §7 is the plan for that
theory: one core, knowledge at a cut, and the other techniques as libraries derived from it.

**On this branch.** This document was written on the branch `agent/no-step-index-port` and
was brought here from its commit `50da628`. Decision 8 and §12 were added on that branch
afterwards and came with the merge of the two branches. Otherwise the text below this note is
unchanged, so it speaks
from that branch: "that branch" is this one, the paths are those of the package at `f1673f4`,
before the directories were moved (§5.1 gives the new path of every file, and
`git show f1673f4:no-step-index/NoStepIndex/<path>` shows a file as it is described), and the
scripts of §10 are in the worktree of that lane and not in the repository.

The proposal has been carried out, all six steps of §9, on 2026-12-12, in the commits
`f1673f4..a847521` of this branch and the ones that follow them. What is the case now is in
`no-step-index/README.md`, `docs/consistent-knowledge.md` and
`docs/no-step-index-review-guide.md`. The files to read to review the work are listed, bottom-up,
in `docs/prototype-redesign-review-guide.md`. The result differs from the text below in these
points.

- *The two examples of §6 are written*, as `Examples/Model/Knowledge/StoredUpdate.lean` and
  `Examples/Model/Knowledge/MeasuredUpdate.lean`. The first could be written, so the view of
  the digest stands at that point. Its slot holds `□ G c` and not `G c`, because the client
  closes the slot after it takes the claim out. The third candidate, world satisfaction stored
  at its own rank, is not written.
- *`Model/Regimes/` has six files, not five.* `BIMeasure.lean` is the measured validity in the
  logic and in the tower (`measured_intro`, `known_measured_le`, `fits_measured`). The second
  example needed these and they are general; so are `pi_top_eq` (`Model/Order/Lattice.lean`)
  and `known_elim_true` (`Model/Knowledge/BIKnowledge.lean`), which the first example needed.
  The package has 164 files.
- *One name of the appendix changed.* `Lattice.anchored_knownAt_tests` of block 10 is
  `Lattice.Anchored.knownAt_tests`, beside `Anchored.eq_knownAt` and `Anchored.knownAt_eq`, as
  the naming lint of the repository asks.
- *The remark of §6 on the two proofs is acted on.* `fits_storedAt` keeps its statement and is
  proved from `fits_pwp_iface` along `storedAt_eq_pwpAt`: the stored judgment fits because it
  is the judgment. The proof by the fixed point is the one that stays, because the level is
  core and cannot import the stored judgment.
- *Two corrections to the plan.* The list of users in §7.9 misses `Lib/Labels/Knowledge.lean`.
  That file and `Lib/Stored/Judgment.lean` need the import of the monotone regime already in
  the second commit of step 4, not in the fifth.
- *What §10 lists as not done is done.* The package is built, and `scripts/check-all.sh` passes.
  No name of `f1673f4` is gone and no statement of a theorem changed; the only definitions
  whose value changed are `blockLfp` and `blockGfp`, as §7.4 decides.
- *§11 is as it was.* None of its four points was taken up.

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
5. Knowledge at a cut, `knownAt`, is added to the package.
6. The core theory of self-reference is redesigned on it. It is the one unifying theory, and
   the other techniques are libraries derived from it (§7).
7. `blockLfp` and `blockGfp` are redefined at a cut, and their present definitions become
   theorems. The cost is accepted for the cleaner theory (§7.4, §7.8).
8. The theory presents general results about higher-order ghost state, and invariants are one
   application of it. The whole theory is redesigned on this. A general and clean theory comes
   first, and its cost is not a constraint (§12).


## 1. Summary

1. The theory is told in two parts. Part I, the model, is the logic, stratified storage and
   the theory of self-reference at one rank. Part II, the program logic, is the judgment,
   interfaces with the closing theorem, and the use of Part I for stored code.
2. The package gets three top-level directories. `Model/` and `ProgramLogic/` are the theory,
   and it is general in the object language. `HeapLang/` is the instance. The examples are
   divided as the theory is.
3. The rule: the model imports nothing of the program logic or of a language, the theory
   imports nothing of HeapLang, and a core directory imports no library (§4).
4. The core theory of self-reference is knowledge at a cut, `Model/Knowledge/`, four files. It
   has one construction, `knownAt u V`, what is known for a validity `V` in the world closed
   at a cut `u`, and seven rules (§7.1). It contains what holds for every validity and nothing
   else. It is built on the order base and the tower, which are core too, and together they
   give every law of self-reference that a library uses (§7.7).
5. The techniques that were separate are libraries that import it. `Model/Regimes/` says what
   knowledge at a cut is for a monotone, an antitone, a stratified and a measured validity.
   A block of labels is interpreted at a cut, and its least and greatest interpretations are
   the two extreme cuts. An anchored fixed point is knowledge at the cut of what passes its
   tests. The stored judgment and the total judgment are knowledge at a cut (§7.3 to §7.6).
6. Of the 152 files, 135 move as they are, 17 change or dissolve and 11 are new. Two
   definitions change, `blockLfp` and `blockGfp`. There are 61 new declarations in about 500
   lines. No statement of an existing theorem changes, and no name (§7.9, §8).
7. The redesign was applied to `f1673f4` by a script and compiled with the files that depend
   on it (§10). The new Lean is the appendix.
8. Two examples are added, as tests of the model with no program (§6).

## 2. Why

In Iris the later belongs to the base logic. It makes storage sound and it makes
self-referential definitions meaningful, and the program logic is built on top. The prototype
replaces the later, so what replaces it belongs where the later was. The digest argues this in
its §1. Seen this way, the present layout has four defects.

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
- **The exact solutions are built beside the theory.** A block of labels is defined by `lfp`
  and `gfp`, an anchored fixed point by three conditions, and each is related to consistent
  knowledge afterwards, by a file of one or two theorems (`Lib/Labels/Knowledge.lean`,
  `Lib/Contracts/Knowledge.lean`). The least interpretation of a block and the total judgment
  have no stated relation to it at all. So the package has one theory of self-reference and
  several constructions that do not use it.

## 3. The theory in two parts

| | Chapter | Main statements |
|---|---|---|
| I | Propositions, invariants over a registry and a decoder | `inv_alloc`, `inv_acc` |
| I | Stratified storage | `Fits`, `floor_intro`, `floor_elim`, `invP_alloc`, `invP_acc`; the limit `not_fits_invP` |
| I | Self-reference at one rank: names and a decoder | `dec`, `Stratified` |
| I | Knowledge at a cut, the core theory of self-reference | `Lattice.Robust.sSup`, `Lattice.known`, `Lattice.knownAt`; `knownAt_elim`, `knownAt_coind`, `knownAt_self`, `knownAt_exact` |
| I | What is known at a cut can be stored at its own rank | `fits_knownAt`, `fits_known` |
| I | Library: the regimes of a validity | `knownAt_unfold`, `knownAt_top_eq_gfp`, `knownAt_lfp`; `Lattice.knownAt_of_antitone`; `Lattice.knownStratAt_consistent`; `Lattice.le_of_le_measured` |
| I | Libraries: blocks of labels, contracts | `blockAt`, `blockAt_unfold`, `blockLfp_ind`; `Lattice.anchored_iff_knownAt` |
| I | Names at run time | `savedProp_agree`; `invFam_acc`, `invFam_register` |
| II | The judgment; it is a knowledge | `gwp`, `gwp_cofix`; `stored_eq_pwp`, `stored_eq_knownAt`, `twp_eq_knownAt` |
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
- **R5.** A core directory imports only core directories (§5.3 marks them). The libraries of
  self-reference, `Model/Regimes/`, `Model/Labels/` and `Model/Contracts/`, reach
  `Model/Knowledge/` through their imports. No declaration of `Model/Knowledge/` has a
  hypothesis that a validity is monotone or antitone.

**The exception of R2.** `Core/Fixpoint/GPaco.lean` and `Core/Fixpoint/Simulation.lean` are
order theory and import no language. They are placed in the program logic, because their
subject is a judgment with steps, hypotheses and a guard, and the model does not use them once
`Lattice.Consistent.sound` has moved (§5.2). After the move the model contains no notion of a
step.

## 5. The division of the code

### 5.1 Every file

The table assigns each of the 152 files once. A row that does not name its files covers the
whole directory. The files that the redesign adds are in §7.

| Now | Files | Proposed | Files | Lines |
|---|---|---|---|---|
| `Core/Logic/` | `Instance`, `Own`, `Pred` | `Model/Logic/` | 3 | 539 |
| `Core/Algebra/` | `Cell` | `Model/Algebra/` | 1 | 128 |
| `Core/Fixpoint/` | `BIFix`, `Lattice` | `Model/Order/` | 2 | 900 |
| `Core/Inv/` | all 7 files | `Model/Inv/` | 7 | 1513 |
| `Core/Tower/` | all 13 files | `Model/Tower/` | 13 | 3828 |
| `Lib/Knowledge/` | `BIKnowledge`, `Knowledge` | `Model/Knowledge/` | 2 | 697 |
| `Lib/Labels/` | `Block`, `Saved`, `Signature` | `Model/Labels/` | 3 | 721 |
| `Lib/Labels/` | `Knowledge` | dissolves into `Model/Labels/Block.lean` | 1 | 31 |
| `Lib/Contracts/` | `Antitone`, `Descent`, `DescentTower`, `Reflection` | `Model/Contracts/` | 4 | 1173 |
| `Lib/Contracts/` | `Knowledge` | dissolves into `Model/Contracts/Antitone.lean` | 1 | 36 |
| `Lang/` | `Heap`, `HeapCam`, `HeapTower` | `Model/Heap/` | 3 | 890 |
| `Lib/Tokens/` | `InvFam`, `RegCam`, `Tokens`, `TokensTower` | `Model/Tokens/` | 4 | 1059 |
| `Core/Fixpoint/` | `GPaco`, `Simulation` | `ProgramLogic/Coinduction/` | 2 | 413 |
| `Core/Program/` | all 12 files | `ProgramLogic/Judgment/` | 12 | 4235 |
| `Core/Program/Total/` | `Adequacy`, `Judgment` | `ProgramLogic/Judgment/Total/` | 2 | 598 |
| `Core/Level/` | all 4 files | `ProgramLogic/Level/` | 4 | 904 |
| `Lib/Stored/` | `Judgment` | `ProgramLogic/Stored/` | 1 | 167 |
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

The totals, of the present files and after the divisions of §5.2 and the redesign of §7:

| | Files now | Lines now | Files after |
|---|---|---|---|
| `Model/` | 44 | 11,515 | 50 |
| `ProgramLogic/` | 28 | 8,160 | 29 |
| `HeapLang/` | 9 | 1,524 | 10 |
| `Examples/Model/` | 15 | 5,661 | 16 |
| `Examples/ProgramLogic/` | 56 | 26,212 | 56 |

The model loses the two files that dissolve and gains eight: `Knowledge/Cut.lean`,
`Knowledge/Tower.lean`, the five files of `Regimes/`, and `Scoped/Instance.lean`. The program
logic gains `Coinduction/Closing.lean`, HeapLang gains `Scoped.lean`, and the examples of the
model gain `Order/MixedFixpoint.lean`.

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
| `Lib/Knowledge/Knowledge.lean` | 44 of its 69 declarations stay, as the core. 24 go to the libraries of `Model/Regimes/` (§7.3). The file then imports `Core/Fixpoint/Lattice.lean` in place of `Core/Fixpoint/Simulation.lean` | `Lattice.Consistent.sound`, the only user of `gpaco` in the file, goes to `ProgramLogic/Coinduction/Closing.lean` |
| `Examples/Compose/MixedFixpoint.lean` | the lattice statements and `fits_mixedFix_of`, as `Examples/Model/Order/MixedFixpoint.lean` | `fits_mixedFix_wpPre` stays |
| `Core/Level/Compose.lean` | `nspace_union`, a fact about sets of names, to `Core/Tower/Invariants.lean`, where `nspace` is defined | the rest stays |
| `Core/Program/World.lean` | `sep_bigSepL_of_persistent`, a lemma of the logic, to a file of `Core/Inv/` | the rest stays |

`Lattice.measured` and `Lattice.le_of_le_measured` stay in the model, in
`Model/Regimes/Measure.lean`. They are the closing by a measure, which uses no law of the
judgment and no `gpaco`.

### 5.3 The layers

The present layer order is kept. A directory imports only directories above it in this table.
The third column is what each imports directly, after §5.2 and §7.

| Directory | Tier | Imports |
|---|---|---|
| `Model/Order/`, `Model/Logic/`, `Model/Algebra/` | core | nothing of the package |
| `Model/Inv/` | core | `Model/Logic/` |
| `Model/Tower/` | core | `Model/Order/`, `Model/Logic/`, `Model/Algebra/`, `Model/Inv/` |
| `Model/Knowledge/` | core | `Model/Order/`; `Model/Tower/` in `Tower.lean` only |
| `Model/Regimes/` | library | `Model/Knowledge/` |
| `Model/Labels/` | library | `Model/Tower/`, `Model/Knowledge/`, `Model/Regimes/` |
| `Model/Contracts/` | library | `Model/Order/`, `Model/Tower/`, `Model/Regimes/` |
| `Model/Heap/` | library | `Model/Tower/` |
| `Model/Tokens/` | library | `Model/Tower/`, `Model/Heap/` |
| `Model/Scoped/` | library | `Model/Inv/`, `Model/Heap/` |
| `ProgramLogic/Coinduction/` | core | `Model/Order/`; `Model/Knowledge/` in `Closing.lean` only |
| `ProgramLogic/Judgment/` | core | `ProgramLogic/Coinduction/`, `Model/Order/`, `Model/Inv/` |
| `ProgramLogic/Level/` | core | `ProgramLogic/Judgment/`, `Model/Tower/` |
| `ProgramLogic/Stored/` | library | `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `Model/Regimes/` |
| `ProgramLogic/Knowledge/` | library | `ProgramLogic/Coinduction/`, `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `Model/Knowledge/`, `Model/Regimes/` |
| `ProgramLogic/Tokens/` | library | `ProgramLogic/Knowledge/`, `Model/Tokens/` |
| `ProgramLogic/Scoped/` | library | `ProgramLogic/Judgment/`, `Model/Scoped/`, `Model/Inv/` |
| `HeapLang/` | instance | `Model/Heap/`, `Model/Tokens/`, `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `ProgramLogic/Scoped/` |

Two properties of the present layout are kept. The judgment does not know the tower:
`ProgramLogic/Judgment/` imports nothing of `Model/Tower/`. And `Model/Labels/` and
`Model/Contracts/` do not import each other. Two appear. No directory of the program logic
imports the heap: the heap and the judgment meet in `HeapLang/` only. And the judgment does
not know the regimes: the core of the program logic imports `Model/Knowledge/` for the closing
theorem and no library. `Core/` as a directory disappears. What it meant, the files that every
library is built from, is the rows marked core.

## 6. Changes beyond moving

**The judgments are stated as knowledge in one file.** `Lib/Stored/Judgment.lean` defines the
stored judgment as `known (wpStep S d J)` and proves that it is the judgment (`stored_eq_pwp`).
With knowledge below the judgment, this is the statement that connects the two parts. The file
keeps its directory, as `ProgramLogic/Stored/Judgment.lean`, and gets the two statements of
§7.6. One remark: `fits_pwp_bot` and `fits_storedAt` prove the same fact in two ways, by the
fixed point (`fits_gfp_of`) and by induction on the generation (`generated_mem`). One of the
two proofs is enough.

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
libraries" becomes the two parts, the table of §3 and the tiers of §5.3. In
`docs/consistent-knowledge.md`, the theory is presented at a cut from the start (§7.1), the
regimes follow as libraries, and §2.6 ("What is fundamental and what is derived") is
rewritten: stratification and knowledge at a cut are the model, and the judgment relative to
assumptions is the program logic, which is the monotone regime with a guard. In
`docs/no-step-index-review-guide.md`, sections 3 to 6 are regrouped as model, program logic,
HeapLang and examples. The table of devices in §2.4 of the note already supports the reading
and does not change. The module docstrings of `Lib/Labels/Knowledge.lean` and
`Lib/Contracts/Knowledge.lean` say that the block and the anchored fixed point are not built on
the general construction; they go with the files (§7.8).

**The check.** `scripts/check-layers.py` checks R1 to R5 and the table of §5.3. R2 and R4 need
the transitive imports, which the present script does not compute; it is a few lines.

## 7. The core theory of self-reference, and the libraries derived from it

The owner decided that the model has one core theory of self-reference, consistent knowledge
with knowledge at a cut, and that the other techniques are libraries derived from it. This
section is the plan. Its Lean was compiled: the new declarations are the appendix, and §10 says
how the whole was checked. Files are named by their proposed paths.

### 7.1 The theory

A *validity* is any function `V` on a complete lattice of knowledges. No law is asked of it. A
knowledge `x` is *consistent* when `x ≤ V x`, and consistency is all that soundness asks. The
theory has one construction, with one parameter, the *cut* `u`.

    cutAt u V y = V (y ⊓ u) ⊓ u
    knownAt u V = known (Generated (cutAt u V)) (cutAt u V)

`cutAt u V` is the validity in the world closed at `u`: knowledge is read below `u`, and only
what is below `u` is valid. `knownAt u V` is what is known there. `known` and `Generated` are
the present definitions, the greatest robust knowledge among the knowledges that the validity
generates. In the logic a knowledge is a family of propositions `C → PROP`, and the theory is
seven rules.

    knownAt u V c ⊢ u c                                                 knownAt_le
    knownAt u V c ⊢ V (knownAt u V) c                                   knownAt_elim
    X c ⊢ knownAt u V c                                                 knownAt_coind
        if X c ⊢ u c for all c, and X c ⊢ V (G ∧ u) c for all c
        and all G generated by cutAt u V with X c ⊢ G c for all c
    knownAt X V = X             if X c ⊢ V X c for all c                knownAt_self
    knownAt ⊤ V = known V                                               knownAt_top
    knownAt u V c ⊣⊢ V (knownAt u V) c                                  knownAt_exact
        if V (knownAt u V) c ⊢ knownAt u V c for all c
    FitsAll b (knownAt u V)                                             fits_knownAt
        if FitsAll b u, and FitsAll b (V G) for all G with FitsAll b G

| Rule | What it says |
|---|---|
| `knownAt_elim`, `knownAt_le` | **Existence.** For any validity and any cut there is a consistent knowledge inside the cut. Whoever holds a claim of it may unfold the claim. |
| `knownAt_coind` | **Introduction.** A proof of a claim is parametric in the knowledge: it is given at every global knowledge of the closed world. |
| `knownAt_self` | **Completeness.** Every consistent knowledge is knowledge at a cut, the cut at itself. The construction loses nothing. |
| `knownAt_top` | **The open world.** `known` is the cut at `⊤`, the one that needs no choice. |
| `knownAt_exact` | **Exactness.** The criterion for an exact solution of `x = V x`. |
| `fits_knownAt` | **Storage.** What is known at a cut that fits can be stored at the rank that it speaks of. |

Two present theorems complete the theory. At one cut, knowledges justified separately are
justified together (`Lattice.Robust.sSup`, `Lattice.known_eq_sSup`). Across cuts they are not:
two consistent knowledges need not have a consistent upper bound
(`Lattice.exists_consistent_no_upper_bound`). So a cut is a choice, and the theory says where
the choice is made. The open world is the cut that every client can share.

### 7.2 The core

**The test.** A declaration is in the core when it holds for every validity. A declaration
that assumes a variance, a stratification or a measure is in a library.

The core is `Model/Knowledge/`, four files.

| File | Imports | Content | Source |
|---|---|---|---|
| `Knowledge.lean` | `Model/Order/Lattice.lean` | 44 declarations: `Lattice.Consistent`, `Lattice.Robust`, `Lattice.robust`, `Lattice.known`, `Lattice.Global`, `Lattice.Generated` and their theorems, the criterion `Lattice.known_eq_apply`, `Lattice.generated_top`, `Lattice.exists_consistent_no_upper_bound`, `Lattice.guard` | `Lib/Knowledge/Knowledge.lean`, unchanged but for the 25 declarations that leave |
| `Cut.lean` | `Knowledge.lean` | 12 declarations: `Lattice.cutAt`, `Lattice.knownAt`, and the rules of §7.1 on lattices | new: block 1 |
| `BIKnowledge.lean` | `Model/Order/BIFix.lean`, `Cut.lean` | `known` with its 12 rules, `knownAt` with its 6 | `Lib/Knowledge/BIKnowledge.lean` but for `known_eq_gfp`; block 2 |
| `Tower.lean` | `Model/Tower/FitsFix.lean`, `BIKnowledge.lean` | `FitsAll`, `FitsAll.sInf`, `fits_generated`, `fits_known`, `fits_guard`; `FitsAll.inf`, `fits_knownAt` | the first section of `Lib/Knowledge/ClaimsTower.lean`; block 3 |

`Lattice.guard` stays in the core so that `fits_guard` stays with the other storage lemmas. It
is a statement about any element of a lattice.

**It is built on the rest of the core.** `Model/Order/` and `Model/Tower/` are core
directories too (§5.3), and these four files are the part of the core that is about
self-reference. They use each of the other two once. `Lattice.known` is defined as a greatest
fixed point, of the robust form of the validity, which is monotone whatever the validity is
(`Lattice.robust_monotone`): that is the theorem of Knaster and Tarski, from the order base.
`fits_known` is proved from the fact that the propositions that fit are closed under meets:
that is the tower. §7.7 says what each part gives.

### 7.3 The regimes of a validity: `Model/Regimes/`

Each file says what knowledge at a cut is for one kind of validity. The declarations that
move in keep their names and their statements.

| File | Imports | Moved in | New |
|---|---|---|---|
| `Monotone.lean` | `Knowledge/Cut.lean` | from `Knowledge.lean`: `Lattice.known_generated_eq_gfp`, `Lattice.robust_iff_consistent`, `Lattice.known_eq_gfp`, `Lattice.known_const`, `Lattice.gfp_le_known_of_mixed`, `Lattice.exists_gfp_ne_known_of_mixed` | block 4, 8 theorems |
| `BIMonotone.lean` | `Knowledge/BIKnowledge.lean`, `Monotone.lean` | from `BIKnowledge.lean`: `known_eq_gfp` | block 5: `knownAt_unfold`, `knownAt_coind_mono`, `knownAt_top_eq_gfp`, `knownAt_lfp` |
| `Antitone.lean` | `Knowledge/Cut.lean` | from `Knowledge.lean`: `Lattice.robust_of_antitone`, `Lattice.known_of_antitone` | block 6, 6 theorems |
| `Strata.lean` | `Knowledge/Cut.lean`, `Monotone.lean` | from `Knowledge.lean`: its section "Strata", 14 declarations, from `Lattice.tri` to `Lattice.eq_knownStrat_of_const` | block 7: `Lattice.knownStratAt` and 3 theorems |
| `Measure.lean` | `Knowledge/Cut.lean` | from `Knowledge.lean`: `Lattice.measured`, `Lattice.le_of_le_measured` | block 8: `Lattice.knownAt_measured_le` |

The statements, on lattices. The forms in the logic are in `BIMonotone.lean`.

    monotone V, x ≤ V x, x ≤ u      x ≤ knownAt u V                  le_knownAt_of_monotone
    monotone V, V u ≤ u             knownAt u V = V (knownAt u V)    knownAt_eq_apply_of_monotone
    monotone V, u ≤ u'              knownAt u V ≤ knownAt u' V       knownAt_mono_cut
    monotone V                      knownAt ⊤ V = gfp V              knownAt_top_of_monotone
    monotone V                      knownAt (lfp V) V = lfp V        knownAt_lfp
    monotone V                      lfp V = ⨅ of knownAt u V         lfp_eq_sInf_knownAt
                                      over the cuts with V u ≤ u

    antitone V                      knownAt u V = V u ⊓ u            knownAt_of_antitone
    antitone C, C t ≤ C (C t)       knownAt (C t) C = C t            knownAt_tests
      and t ≤ C t                   and it is a fixed point of C     knownAt_tests_eq_apply

    any V r and u r                 knownStratAt at r is knownAt     knownStratAt_eq
                                      (u r below) (V r below)
                                    it is consistent at every r      knownStratAt_consistent

    lt well-founded, any T, u       knownAt u (measured lt T) ≤      knownAt_measured_le
                                      T (knownAt u (measured lt T))

How to read them.

- **Monotone.** A cut is *closed* when `V u ≤ u`. Knowledge at a closed cut is an exact
  solution, the greatest one inside the cut. The two extreme closed cuts are `⊤` and the least
  fixed point, and they give the greatest and the least solution. The least solution is also
  what is known in every closed world.
- **Antitone.** Knowledge at a cut is what passes the cut, within the cut. In the open world
  that is only `V ⊤`, which is why the present package says that the general construction is
  of no use for negative self-reference. At the cut of what passes a set of tests it is that
  set, and it is an exact solution when the tests pass themselves. The cut is what was missing.
- **Stratified.** `Lattice.knownStrat` is knowledge by recursion on a well-founded rank, and
  it moves as it is. `Lattice.knownStratAt` is the same with a cut at every rank.
- **Measured.** `Lattice.measured` is a validity that guards each claim by the claims below
  it. What is known for it, at any cut, entails the judgment. This is the use from inside
  that the model has.

### 7.4 Blocks of labels: `Model/Labels/`

`Block.lean` imports `Knowledge/Tower.lean` and `Regimes/BIMonotone.lean`, and block 9 replaces
its middle part. A block is interpreted at a cut, and the present two interpretations are the
two extreme cuts.

    structure Block.Cut F           cut r, with  F.op r (cut r) u ⊢ cut r u  (closed)
                                    and  Fits (succ r) (cut r u)             (fits)
    blockAt F c r u                 = knownAt (c.cut r) (F.op r) u
    blockGfp F                      = blockAt F (Block.Cut.top F)     the cut ⊤
    blockLfp F                      = blockAt F (Block.Cut.least F)   the cut lfp (F.op r)

| Law | Name | From the core by |
|---|---|---|
| every interpretation at a cut is stratified | `stratified_blockAt` | `fits_knownAt` |
| it unfolds exactly, so it solves the block | `blockAt_unfold`, `isFixedPoint_blockAt` | `knownAt_unfold` |
| it is inside the cut, and it is the greatest solution there | `blockAt_le`, `blockAt_coind` | `knownAt_le`, `knownAt_coind_mono` |
| the present definitions, as theorems | `blockLfp_eq_lfp`, `blockGfp_eq_gfp`, `blockGfp_eq_known` | `knownAt_lfp`, `knownAt_top_eq_gfp`, `knownAt_top` |

Eleven present laws of `blockLfp` and `blockGfp` are proved again in block 9, with their
names and statements, and the other four declarations of the file are untouched.
Stratification, unfolding and coinduction are instances of the laws above. Three things are
the library's own. The two cuts must be closed and must fit, and for the least one that is
`lfp_fold` and `fits_lfp`. Induction (`blockLfp_ind`, `blockLfp_ind_strong`) and strong
coinduction (`blockGfp_coind_strong`) come from the order base through the two equations. The
rest of the directory, the sum of signatures in `Signature.lean` and saved propositions in
`Saved.lean`, is not about self-reference and does not change.

`Labels/Knowledge.lean` dissolves. Its one theorem, `blockGfp_eq_known`, is in `Block.lean`,
and it is now close to the definition.

What is gained is a third kind of interpretation. A block can be solved at any closed cut
that fits, with one proof of storage and one of unfolding for all of them.

### 7.5 Contracts: `Model/Contracts/`

`Antitone.lean` imports `Regimes/Antitone.lean`, and block 10 is appended to it.

    antitone C      Anchored C t d  ↔  t ≤ d  ∧  C t ≤ C (C t)  ∧  d = knownAt (C t) C
                                                                 anchored_iff_knownAt
    antitone C, t ≤ C t, C t ≤ C (C t)      Anchored C t (knownAt (C t) C)
                                                                 anchored_knownAt_tests
    Anchored C t d                          knownAt d C = d      Anchored.knownAt_eq

So an anchored fixed point is knowledge at the cut of what passes its tests, and Theorem 1 of
the library is the antitone regime at that cut. The proof of `Lattice.anchored_iff_knownAt`
uses the three conditions of `Lattice.Anchored` and block 6, and no other theorem of the file.

**What it is for.** A contract of this kind is defined by mutual testing: a member is what
runs safely against every member. That is `d = C d` for an antitone `C`, and such an equation
has no canonical solution. It may have none, and it may have several: in
`Examples/Contracts/Switch/Hart.lean` the pair of every process and no scheduler is a second,
vacuous solution. Theorem 1 takes a candidate `d`, described in any way, and a set of tests
`t`, and from three inequalities concludes that `d` is the solution: `d = C d = C t`, and it
is the only fixed point above `t`. A client gets three things. Any two members run safely
together, which is consistency. Membership is decided by the tests alone: in
`Examples/Contracts/Continuation.lean` a packet is valid exactly when it is safe against one
returning peer. And the vacuous solutions are excluded.

**It is not a second theory.** Theorem 1 constructs nothing. It takes no meet and no join and
uses no fixed-point theorem, which is why it holds on any partial order. It is a criterion
that recognizes a given candidate. The core is the construction, and on a complete lattice
the criterion says that the candidate is the value of the construction at the cut `C t`.
Everything that Theorem 1 concludes is then a fact of block 6 about that cut. The present
package says that the general construction is of no use here. That is about the open world,
where knowledge is only `C ⊤`. The cut is what was missing, and it is in the core now.

**So it is not promoted to the core.** It assumes a variance, so it fails the test of §7.2.
And promoting it would give the core two notions of a solution again, which is what the
redesign removes.

`Lattice.Anchored` stays a structure of three conditions on a partial order, and its theorems
stay as they are. The three conditions are what a client proves, and the partial order is
used. Stating Theorem 1 on complete lattices only, with its proofs through block 6, was
tried. The library compiles with one line of `Descent.lean` changed, and
`Examples/Contracts/RelationalTests.lean` does not: it uses Theorem 1 on a chain of three
elements, to show its limit (`chainRev_limit`), and on an arbitrary partial order
(`Anchored.cross_self`). In the logic a knowledge is a family of propositions, which is a
complete lattice, so there `Lattice.anchored_iff_knownAt` is the definition of an anchored
fixed point in the core's terms. `Contracts/Knowledge.lean` dissolves:
`Lattice.Anchored.consistent` and `Lattice.Anchored.known_le` go to `Antitone.lean`.

The library's own content is everything that chooses the tests and transports them: crossing,
passing and preimages in `Antitone.lean`, descent in `Descent.lean` and `DescentTower.lean`,
reflection in `Reflection.lean`. None of it changes.

### 7.6 In the program logic

| File | Change |
|---|---|
| `ProgramLogic/Coinduction/Closing.lean` | new, with `Lattice.Consistent.sound` from `Knowledge.lean`, unchanged. It imports `Simulation.lean` and `Model/Knowledge/Knowledge.lean`. This is the guard, the one thing that the program logic adds to the core |
| `ProgramLogic/Stored/Judgment.lean` | imports `Regimes/BIMonotone.lean` and `Judgment/Total/Judgment.lean`. Block 11 is appended: `stored_eq_knownAt` and `twp_eq_knownAt` |
| `ProgramLogic/Knowledge/Claims.lean` | imports `Coinduction/Closing.lean` |
| `ProgramLogic/Knowledge/ClaimsTotal.lean` | imports `Regimes/Measure.lean` |
| `ProgramLogic/Knowledge/ClaimsTower.lean` | loses its first section, imports `Model/Knowledge/Tower.lean` |

    stored S d J  =  knownAt ⊤ (wpStep S d J)                          stored_eq_knownAt
    twp S d       =  knownAt (lfp (wpPre S d)) (wpPre S d)             twp_eq_knownAt

The two judgments are the two extreme cuts of one validity each, as the two interpretations
of a block are. Partial correctness is knowledge in the open world, and total correctness is
knowledge at the least closed cut. The definitions of `gwp` and `twp` do not change: they are
in the core of the program logic, which does not import the regimes, and these are theorems
about them. Claims do not change either. `Claims.known` is `known` at the validity of the
claims, and the total form is `known` at a measured validity.

### 7.7 What each part of the core gives, and what is left

§7.2 is about `Model/Knowledge/`. The core of the model is larger (§5.3), and three parts of
it matter for self-reference. Together they give every law of self-reference that a library
uses.

| Part of the core | What it gives |
|---|---|
| The order base, `Model/Order/` | complete lattices, and the greatest and the least fixed point of a monotone operator, with coinduction and induction. `Lattice.known` is defined with it |
| Knowledge at a cut, `Model/Knowledge/` | a consistent knowledge for any validity and any cut, its introduction and its elimination, the criterion of exactness, and storage |
| The tower, `Model/Tower/` | the propositions themselves, by recursion on the rank; that fixed points fit (`fits_gfp`, `fits_lfp`); that a meet of propositions that fit does, from which storage of knowledge is proved |

The three are layers and not three theories. Knowledge is defined with the order base and
stored by the tower, so it cannot contain them. In the other direction, the fixed points of
the order base are instances of knowledge: the greatest is knowledge in the open world, the
least is knowledge at the least closed cut, and induction is the statement that the least
fixed point is inside every closed cut (`Lattice.lfp_le_knownAt` with `Lattice.knownAt_le`).
Recursion on the rank is the one construction that knowledge does not cover, because it
builds the lattice on which knowledge is defined. `Lattice.knownStrat_eq_of_const` relates the
two.

Three things are left, and none of them is a law of self-reference that a library proves on
its own.

- **Choices.** Which cut, with the proof that it is closed or that tests anchor it, and which
  measure. A theory cannot supply them. They are what a library or a client brings.
- **The guard.** A proof of a claim cannot run a claim that it finds stored, except below a
  measure. A step of a program allows more, and that is the closing theorem. It is core too,
  in the program logic (`ProgramLogic/Coinduction/`). It is outside the model by design: the
  model has no step.
- **What is not self-reference.** Names at run time and ghost state: saved propositions,
  tokens, the heap, scopes.

### 7.8 The cost

The present package chose the other design and says so. The module docstring of
`Lib/Labels/Knowledge.lean` says that the block is not built on the general construction,
"which would add a quantifier over knowledges and give nothing", and that of
`Lib/Contracts/Knowledge.lean` that the anchored fixed point is not built on it because for an
antitone validity what is known is only `V ⊤`.

- **For blocks the cost is real and small.** `blockLfp` and `blockGfp` no longer unfold to
  `lfp` and `gfp` by definition. They unfold to a quantifier over generated knowledges, and
  the old definitions are the theorems `blockLfp_eq_lfp` and `blockGfp_eq_gfp`. No client
  unfolds them: `Signature.lean`, `Saved.lean` and the two examples that use them compile
  unchanged. What is gained is §7.4. The owner accepted this cost.
- **For contracts the objection is answered by the cut.** It is about the open world. At the
  cut of what passes the tests, knowledge is the anchored fixed point. The structure is not
  redefined, so there is no cost.
- **A lighter variant exists.** Keep `blockLfp` and `blockGfp` as `lfp` and `gfp`, add
  `blockAt`, and state the two equations in the other direction. It was compiled too. It
  leaves the block defined beside the theory, which is the fourth defect of §2, and it is
  not taken.

### 7.9 The techniques, before and after

| Technique | Now | Proposed |
|---|---|---|
| greatest interpretation of a block | `gfp` of the operator, related by `blockGfp_eq_known` in a file of its own | knowledge in the open world, by definition |
| least interpretation of a block | `lfp` of the operator, no relation stated | knowledge at the least closed cut, by definition |
| a block at another closed cut | not available | `blockAt` |
| anchored fixed point | a structure, related by `Lattice.Anchored.consistent` in a file of its own | the same structure, characterized as knowledge at the cut of what passes the tests |
| stratified knowledge | in the core file | a library; also with a cut at every rank |
| measure | in the core file | a library; at any cut |
| stored judgment | `known` of the step | the same, and equal to knowledge in the open world |
| total judgment | `lfp` of the step, no relation stated | the same, and equal to knowledge at the least closed cut |

**For a client.** No name changes and no statement of a present theorem. A file that uses a
declaration which moved needs the import of its new file: beside the files of §7.6 that is
`Examples/Knowledge/TwoLevels.lean`, which uses `Lattice.tri` and needs `Regimes/Strata.lean`,
and the root module, which lists the two files that dissolve. A search of the sources finds no
other user of a moved declaration.

## 8. What does not change

- No statement of a present theorem. In particular `gwp`, `Iface`, `Lattice.known`, `Claims`
  and the closing theorem are as they are.
- No definition but `blockLfp` and `blockGfp` (§7.4).
- No name of a declaration. The names of the modules change.
- The layer order inside what is now `Core/`, the rule that the judgment does not know the
  tower, and the rule that a library imports only what is below it.
- The scripts other than the layering check, apart from the paths that they list.

## 9. Order of work

Each step leaves the package building, and ends with `lake build`, the layering check and the
check for `sorry` and axioms.

1. **Divide the six files of §5.2 in place**, in the present directories. `Knowledge.lean`
   loses only `Lattice.Consistent.sound` in this step.
2. **Move the directories** and rewrite the imports. This is mechanical: one map from old
   module names to new ones, applied to the sources, the root module and the scripts. It
   touches 439 import lines and 268 paths cited in docstrings.
3. **Replace the rules of `scripts/check-layers.py`** by R1 to R5 and the table of §5.3.
4. **Redesign the core theory.** Five commits, each of which builds.
   1. *The core, added.* `Knowledge/Cut.lean` (block 1), the rules of `knownAt` in
      `BIKnowledge.lean` (block 2), `FitsAll.inf` and `fits_knownAt` in `Tower.lean` (block 3).
      Nothing present changes.
   2. *The regimes.* Create the five files of `Model/Regimes/`: move the 24 declarations of
      `Knowledge.lean` and `known_eq_gfp` of `BIKnowledge.lean` by the table of §7.3, add
      blocks 4 to 8, and add the imports of §7.6 and §7.9. After this commit the core passes
      the test of §7.2.
   3. *Blocks.* Replace the middle of `Labels/Block.lean` by block 9 and delete
      `Labels/Knowledge.lean`.
   4. *Contracts.* Move the two declarations of `Contracts/Knowledge.lean` to `Antitone.lean`,
      append block 10, and delete `Contracts/Knowledge.lean`.
   5. *The judgments.* Append block 11 to `Stored/Judgment.lean`.
5. **Rewrite the documents** (§6), the module docstrings of the files of step 4, and the paths
   that the other documents cite, about 900 in 19 documents (`scripts/check-citations.py` and
   `scripts/check-guide.py` find them).
6. **Write the two examples** of §6.

Steps 2 and 4 are independent, and step 4 can come first. The appendix is written for the
present paths, because that is what it was compiled against: `Model/Knowledge/` is
`Lib/Knowledge/`, `Model/Regimes/` is `Lib/Regimes/`, and `Coinduction/Closing.lean` is
`Lib/Knowledge/Closing.lean`. Only block 1 has an import line.

## 10. What was checked, and what was not

- **Checked in Lean: the redesign, applied.** A script applies step 4 and the two divisions of
  step 1 that it needs to the sources of `f1673f4`, on the present paths. It takes every
  declaration that moves from the snapshot by its name, unchanged, and the new Lean from the
  eleven blocks. It writes 16 files, 8 new and 8 changed. They were compiled with `lean`, in a
  scratch directory, together with 16 unchanged files that depend on them:
  `Lib/Labels/Signature.lean`, `Lib/Labels/Saved.lean`, `Examples/Labels/Lookup.lean`,
  `Examples/Labels/LabelSum.lean`, `Lib/Contracts/Descent.lean`,
  `Lib/Contracts/DescentTower.lean`, `Lib/Contracts/Reflection.lean`,
  `Lib/Knowledge/Licence.lean`, `Lib/Knowledge/LicenceTower.lean`, and the seven examples of
  contracts that import no language (`Continuation`, `PositiveCone`, `RelationalTests` and the
  four files of `Examples/Contracts/Switch/`). All 32 compile with no error and no warning. No
  block contains `sorry` or an axiom.
- **Tried in Lean and not taken.** Theorem 1 of the contracts stated on complete lattices only
  and proved through block 6 (§7.5). The lighter variant for blocks (§7.8).
- **Checked: the appendix is what was compiled.** The blocks were extracted from this document
  as printed and compared with the blocks that the script used.
- **Checked by a script on the import graph**, which is the graph of `f1673f4` with the 16
  compiled files in place of the present ones, and with the imports of §5.2 for the divisions
  that were not written. Every file is assigned once. R1 to R4 hold. The order and the tiers
  of §5.3 hold, and the three libraries of self-reference reach `Model/Knowledge/`. No
  declaration of the four core files has a hypothesis `Monotone`, `Antitone` or `Mono`.
- **Checked by a search of the sources.** The library files of the program logic were scanned
  for declarations that mention no program vocabulary, and the candidates were read. That is
  how §5.2 was found. The users of each declaration that moves were listed (§7.9). The search
  is textual, so a use through a notation or an instance could be missed; building the package
  settles it.
- **Not done.** The package was not built, and no file of that branch was edited. Of the 152
  files, 72 were compiled at some point: files of the library, two examples of labels and
  seven of contracts. The other examples and the files of HeapLang were not compiled at all. The
  import of `Examples/Knowledge/TwoLevels.lean` was not tried. The divisions of
  `Lib/Scoped/Instance.lean` and `Examples/Compose/MixedFixpoint.lean`, the move of the
  directories, the module docstrings and the two examples are not written.

## 11. Still open

1. **Names.** `Model/` and `ProgramLogic/` follow the port (`Lantana/BaseLogic/`,
   `Lantana/ProgramLogic/`). `ProgramLogic/Judgment/Judgment.lean` repeats a word, and
   `ProgramLogic/Knowledge/` could be `ProgramLogic/Claims/`. `Model/Regimes/` holds the
   measure too, which is a kind of validity and not a variance.
2. **An example at a cut that is not extreme.** `blockAt` and `Lattice.knownStratAt` are more
   general than what the package uses. No example needs them yet, and none is proposed.
3. **The examples of contracts.** `Examples/Contracts/Switch/` and three more files define
   their machines themselves and import no language, so they are examples of the model. That
   is the rule applied. It also shows that the antitone regime is worked out with no judgment.
4. **The port.** Nothing changes for it now. If consistent knowledge is ported later, the same
   division applies: knowledge at a cut to `Lantana/BaseLogic/`, the licence and claims to
   `Lantana/ProgramLogic/`.

## Appendix: the new Lean

Eleven blocks, in the order of step 4 of §9. Each is printed as it was compiled. A block
other than the first is a part of a file, and the line before it says where it goes.

**Block 1.** `Model/Knowledge/Cut.lean`, the whole file.

    import NoStepIndex.Lib.Knowledge.Knowledge

    /-! # Knowledge at a cut

    The one construction of the theory of self-reference. For a validity `V` with no law and a
    knowledge `u`, the *cut*, `knownAt u V` is what is known for `V` in the world closed at `u`:
    knowledge is read below `u`, and only what is below `u` is valid. It is consistent for `V`,
    and every consistent knowledge is of this form. -/

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L]

    /-- The validity `V` in the world closed at `u`. -/
    def cutAt (u : L) (V : L → L) (y : L) : L := V (y ⊓ u) ⊓ u

    /-- What is known for `V` in the world closed at `u`. -/
    def knownAt (u : L) (V : L → L) : L := known (Generated (cutAt u V)) (cutAt u V)

    variable {V : L → L} {u x : L}

    theorem inf_eq_left' {a b : L} (h : a ≤ b) : a ⊓ b = a :=
      le_antisymm inf_le_left (le_inf (le_refl a) h)

    theorem inf_eq_right' {a b : L} (h : b ≤ a) : a ⊓ b = b :=
      le_antisymm inf_le_right (le_inf h (le_refl b))

    /-- What is known in the world closed at `u` is below `u`. -/
    theorem knownAt_le : knownAt u V ≤ u := by
      have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_generated_consistent
      exact le_trans h inf_le_right

    /-- **Existence.** For any validity and any cut, what is known in the closed world is
    consistent for the validity itself. -/
    theorem knownAt_consistent : Consistent V (knownAt u V) := by
      have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_generated_consistent
      have h' : knownAt u V ≤ V (knownAt u V ⊓ u) := le_trans h inf_le_left
      rw [inf_eq_left' knownAt_le] at h'
      exact h'

    /-- **Introduction.** A knowledge below the cut is known in the closed world if it is valid
    at every global knowledge of the closed world that contains it. -/
    theorem le_knownAt (hu : x ≤ u)
        (h : ∀ y, Generated (cutAt u V) y → x ≤ y → x ≤ V (y ⊓ u)) : x ≤ knownAt u V :=
      Robust.le_known fun y hy hxy => le_inf (h y hy hxy) hu

    /-- **Completeness.** Every consistent knowledge is what is known in the world closed at
    itself. -/
    theorem knownAt_self (h : Consistent V x) : knownAt x V = x := by
      apply le_antisymm knownAt_le
      refine le_knownAt (le_refl x) fun y _ hxy => ?_
      rw [inf_eq_right' hxy]
      exact h

    /-- The consistent knowledges are exactly the values of `knownAt · V`. -/
    theorem consistent_iff_exists_knownAt : Consistent V x ↔ ∃ u, knownAt u V = x :=
      ⟨fun h => ⟨x, knownAt_self h⟩, fun ⟨_, e⟩ => e ▸ knownAt_consistent⟩

    /-- The open world: the cut at `⊤` changes nothing. -/
    theorem cutAt_top : cutAt (⊤ : L) V = V := by
      funext y
      show V (y ⊓ ⊤) ⊓ ⊤ = V y
      rw [inf_eq_left' (le_top y), inf_eq_left' (le_top (V y))]

    /-- What is known is what is known in the open world. -/
    theorem knownAt_top : knownAt (⊤ : L) V = known (Generated V) V := by
      unfold knownAt; rw [cutAt_top]

    /-- **Exactness.** What is known in a closed world solves `x = V x` as soon as its validity
    is below it. -/
    theorem knownAt_eq_apply (h : V (knownAt u V) ≤ knownAt u V) :
        knownAt u V = V (knownAt u V) :=
      le_antisymm knownAt_consistent h

    end Lattice
    end NoStepIndex

**Block 2.** Appended to `Model/Knowledge/BIKnowledge.lean`.

    namespace NoStepIndex
    open Iris BI

    variable {PROP : Type _} [BI PROP] {C : Type _}

    /-- What is known for the validity `V` in the world closed at the cut `u`
    (`Lattice.knownAt` on the lattice of families of propositions). -/
    def knownAt (u : C → PROP) (V : (C → PROP) → C → PROP) : C → PROP := Lattice.knownAt u V

    variable {u : C → PROP} {V : (C → PROP) → C → PROP}

    /-- What is known in the world closed at `u` is in `u`. -/
    theorem knownAt_le (c : C) : knownAt u V c ⊢ u c :=
      (Lattice.knownAt_le : Lattice.knownAt u V ≤ u) c

    /-- **Elimination.** What is known in a closed world is consistent for `V`: its claims are
    valid at it. -/
    theorem knownAt_elim (c : C) : knownAt u V c ⊢ V (knownAt u V) c :=
      (Lattice.knownAt_consistent : Lattice.knownAt u V ≤ V (Lattice.knownAt u V)) c

    /-- **Coinduction.** A family `X` of claims inside the cut is known in the closed world if
    each of them is valid at every global knowledge of the closed world that contains `X`. -/
    theorem knownAt_coind {X : C → PROP} (hu : ∀ c, X c ⊢ u c)
        (h : ∀ G, Generated (Lattice.cutAt u V) G → (∀ c, X c ⊢ G c) →
          ∀ c, X c ⊢ V (fun c => iprop(G c ∧ u c)) c) (c : C) : X c ⊢ knownAt u V c :=
      Lattice.le_knownAt (x := X) hu
        (fun G hG hX => by rw [Lattice.pi_inf_eq]; exact h G hG hX) c

    /-- **Completeness.** A consistent knowledge is what is known in the world closed at it. -/
    theorem knownAt_self {X : C → PROP} (h : ∀ c, X c ⊢ V X c) : knownAt X V = X :=
      Lattice.knownAt_self h

    /-- What is known is what is known in the open world. -/
    theorem knownAt_top : knownAt (⊤ : C → PROP) V = known V := Lattice.knownAt_top

    /-- **Exactness.** What is known in a closed world unfolds exactly as soon as its validity
    entails it. -/
    theorem knownAt_exact (h : ∀ c, V (knownAt u V) c ⊢ knownAt u V c) (c : C) :
        knownAt u V c ⊣⊢ V (knownAt u V) c :=
      ⟨knownAt_elim c, h c⟩

    end NoStepIndex

**Block 3.** Appended to `Model/Knowledge/Tower.lean`, after the five declarations that come
from `ClaimsTower.lean`.

    namespace NoStepIndex
    open Iris Iris.BI

    universe u v

    variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
    variable {C : Type _} {b : I} {V : (C → IProp I B U) → C → IProp I B U}

    /-- The knowledges that fit at `b` are closed under the binary meet. -/
    theorem FitsAll.inf {G u : C → IProp I B U} (hG : FitsAll b G) (hu : FitsAll b u) :
        FitsAll b (Lattice.inf G u) :=
      FitsAll.sInf fun _ hX => by rcases hX with rfl | rfl <;> assumption

    /-- **What is known at a cut can be stored.** If the cut fits at `b` and the validity
    preserves fitting at `b`, what is known in the world closed at the cut fits at `b`. -/
    theorem fits_knownAt {u : C → IProp I B U} (hu : FitsAll b u)
        (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (knownAt u V) :=
      fits_known (V := Lattice.cutAt u V) fun _ hG => (hV _ (hG.inf hu)).inf hu

    end NoStepIndex

**Block 4.** `Model/Regimes/Monotone.lean`, after the six declarations that move into it.

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L] {V : L → L} {u u' x : L}

    /-- Coinduction below a cut: a consistent knowledge below the cut is known. -/
    theorem le_knownAt_of_monotone (hV : Monotone V) (hx : Consistent V x) (hxu : x ≤ u) :
        x ≤ knownAt u V :=
      le_knownAt hxu fun _ _ hxy => le_trans hx (hV (le_inf hxy hxu))

    /-- What is known grows with the cut. -/
    theorem knownAt_mono_cut (hV : Monotone V) (h : u ≤ u') : knownAt u V ≤ knownAt u' V :=
      le_knownAt_of_monotone hV knownAt_consistent (le_trans knownAt_le h)

    /-- **A closed cut gives an exact solution.** -/
    theorem knownAt_eq_apply_of_monotone (hV : Monotone V) (hu : V u ≤ u) :
        knownAt u V = V (knownAt u V) :=
      knownAt_eq_apply <| le_knownAt_of_monotone hV (hV knownAt_consistent)
        (le_trans (hV knownAt_le) hu)

    /-- It is the greatest solution below the cut. -/
    theorem le_knownAt_of_eq_apply (hV : Monotone V) (hx : x = V x) (hxu : x ≤ u) :
        x ≤ knownAt u V :=
      le_knownAt_of_monotone hV (le_of_eq hx) hxu

    /-- The open world: the greatest fixed point. -/
    theorem knownAt_top_of_monotone (hV : Monotone V) : knownAt (⊤ : L) V = gfp V := by
      rw [knownAt_top, known_generated_eq_gfp hV]

    /-- The least closed cut: the least fixed point. -/
    theorem knownAt_lfp (hV : Monotone V) : knownAt (lfp V) V = lfp V :=
      knownAt_self (le_of_eq (lfp_unfold hV))

    /-- The least fixed point is below what is known in every closed world. -/
    theorem lfp_le_knownAt (hV : Monotone V) (hu : V u ≤ u) : lfp V ≤ knownAt u V :=
      lfp_ind (ge_of_eq (knownAt_eq_apply_of_monotone hV hu))

    /-- **The least solution is what is known in every closed world.** -/
    theorem lfp_eq_sInf_knownAt (hV : Monotone V) :
        lfp V = sInf fun z => ∃ u, V u ≤ u ∧ knownAt u V = z :=
      le_antisymm (le_sInf fun _ ⟨_, hu, e⟩ => e ▸ lfp_le_knownAt hV hu)
        (sInf_le ⟨lfp V, lfp_fold hV, knownAt_lfp hV⟩)

    end Lattice
    end NoStepIndex

**Block 5.** `Model/Regimes/BIMonotone.lean`, after `known_eq_gfp`.

    namespace NoStepIndex
    open Iris BI

    variable {PROP : Type _} [BI PROP] {C : Type _} {u : C → PROP} {V : (C → PROP) → C → PROP}

    /-- A closed cut gives an exact solution. -/
    theorem knownAt_unfold (hV : Mono V) (hu : ∀ c, V u c ⊢ u c) (c : C) :
        knownAt u V c ⊣⊢ V (knownAt u V) c :=
      knownAt_exact (Lattice.ge_of_eq
        (Lattice.knownAt_eq_apply_of_monotone (mono_iff_monotone.1 hV) hu)) c

    /-- Coinduction below a cut, for a monotone validity. -/
    theorem knownAt_coind_mono (hV : Mono V) {X : C → PROP} (hX : ∀ c, X c ⊢ V X c)
        (hXu : ∀ c, X c ⊢ u c) (c : C) : X c ⊢ knownAt u V c :=
      Lattice.le_knownAt_of_monotone (mono_iff_monotone.1 hV) hX hXu c

    /-- The open world: the greatest fixed point. -/
    theorem knownAt_top_eq_gfp (hV : Mono V) : knownAt (⊤ : C → PROP) V = gfp V := by
      rw [knownAt_top, known_eq_gfp hV]

    /-- The least closed cut: the least fixed point. -/
    theorem knownAt_lfp (hV : Mono V) : knownAt (lfp V) V = lfp V := by
      rw [lfp_eq_lattice_lfp]; exact Lattice.knownAt_lfp (mono_iff_monotone.1 hV)

    end NoStepIndex

**Block 6.** `Model/Regimes/Antitone.lean`, after the two declarations that move into it.

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L] {V C : L → L} {u x t : L}

    /-- What is known in the open world, for an antitone validity: what is valid at every
    knowledge. -/
    theorem known_generated_of_antitone (hV : Antitone V) : known (Generated V) V = V ⊤ :=
      le_antisymm (Generated.known_le_apply generated_top)
        (Robust.le_known fun y _ _ => hV (le_top y))

    theorem cutAt_antitone (hV : Antitone V) : Antitone (cutAt u V) := fun _ _ h =>
      le_inf (le_trans inf_le_left (hV (le_inf (le_trans inf_le_left h) inf_le_right)))
        inf_le_right

    /-- What is known in the world closed at `u` is what passes `u`, within `u`. -/
    theorem knownAt_of_antitone (hV : Antitone V) : knownAt u V = V u ⊓ u := by
      unfold knownAt
      rw [known_generated_of_antitone (cutAt_antitone hV)]
      show V (⊤ ⊓ u) ⊓ u = V u ⊓ u
      rw [inf_eq_right' (le_top u)]

    /-- A consistent knowledge that contains the tests passes the tests. -/
    theorem Consistent.le_apply_of_antitone (hV : Antitone V) (hx : Consistent V x) (ht : t ≤ x) :
        x ≤ V t :=
      le_trans hx (hV ht)

    /-- The cut at what passes the tests: if that is consistent, it is what is known there. -/
    theorem knownAt_tests (hC : Antitone C) (hc : Consistent C (C t)) : knownAt (C t) C = C t := by
      rw [knownAt_of_antitone hC]
      exact inf_eq_right' hc

    /-- **Tests that pass themselves give an exact solution.** -/
    theorem knownAt_tests_eq_apply (hC : Antitone C) (ht : t ≤ C t) (hc : Consistent C (C t)) :
        knownAt (C t) C = C (knownAt (C t) C) :=
      knownAt_eq_apply (by rw [knownAt_tests hC hc]; exact hC ht)

    end Lattice
    end NoStepIndex

**Block 7.** `Model/Regimes/Strata.lean`, after the section "Strata".

    namespace NoStepIndex
    namespace Lattice

    section Strata
    variable {I : Type _} {lt : I → I → Prop} {C : I → Type _} [∀ r, CompleteLattice (C r)]

    /-- The stratified knowledge with a cut at every rank: at each rank `r`, what is known for the
    validity of rank `r` in the world closed at the cut of rank `r`, both taken at the stratified
    knowledge of the ranks below `r`. -/
    noncomputable def knownStratAt (hwf : WellFounded lt) (u : ∀ r, (∀ s, lt s r → C s) → C r)
        (V : ∀ r, (∀ s, lt s r → C s) → C r → C r) : ∀ r, C r :=
      knownStrat hwf (fun r below => Generated (cutAt (u r below) (V r below)))
        (fun r below => cutAt (u r below) (V r below))

    variable {hwf : WellFounded lt} {u : ∀ r, (∀ s, lt s r → C s) → C r}
      {V : ∀ r, (∀ s, lt s r → C s) → C r → C r}

    theorem knownStratAt_eq (r : I) :
        knownStratAt hwf u V r =
          knownAt (u r fun s _ => knownStratAt hwf u V s) (V r fun s _ => knownStratAt hwf u V s) :=
      knownStrat_eq r

    /-- The stratified knowledge is consistent at every rank, for any validities and any cuts. -/
    theorem knownStratAt_consistent (r : I) :
        knownStratAt hwf u V r ≤
          V r (fun s _ => knownStratAt hwf u V s) (knownStratAt hwf u V r) := by
      have e := knownStratAt_eq (hwf := hwf) (u := u) (V := V) r
      have h : Consistent (V r fun s _ => knownStratAt hwf u V s)
          (knownAt (u r fun s _ => knownStratAt hwf u V s) (V r fun s _ => knownStratAt hwf u V s)) :=
        knownAt_consistent
      rw [← e] at h
      exact h

    /-- It is below its cut at every rank. -/
    theorem knownStratAt_le (r : I) :
        knownStratAt hwf u V r ≤ u r fun s _ => knownStratAt hwf u V s := by
      rw [knownStratAt_eq]; exact knownAt_le

    end Strata

    end Lattice
    end NoStepIndex

**Block 8.** `Model/Regimes/Measure.lean`, after the two declarations that move into it.

    namespace NoStepIndex
    namespace Lattice

    section Measure
    variable {C M : Type _} [CompleteLattice M] {lt : C → C → Prop} {T : (C → M) → C → M}
      {u : C → M}

    /-- What is known for the measured validity, at any cut, entails the judgment itself: a claim
    may use the claims below it. -/
    theorem knownAt_measured_le (hwf : WellFounded lt) :
        knownAt u (measured lt T) ≤ T (knownAt u (measured lt T)) :=
      le_of_le_measured hwf knownAt_consistent

    end Measure

    end Lattice
    end NoStepIndex

**Block 9.** In `Model/Labels/Block.lean`, inside the section of the file and after the line
`variable (F : Block I B U) {r : I}`. It replaces the definitions of `blockLfp` and `blockGfp`
and the sections "Stratification", "Unfolding" and "Induction and coinduction" up to
`blockLfp_le_blockGfp`. The class `SubBlock.IsFixedPoint` comes before it, and
`SubBlock.IsFixedPoint.dec_unfold` and the last three theorems of the file come after it,
unchanged.

    /-! ## The interpretation at a cut -/

    /-- A cut of a block: at every rank a candidate interpretation that the operator maps into
    itself and that fits at the successor of the rank. -/
    structure Block.Cut (F : Block I B U) where
      /-- The cut of rank `r`. -/
      cut : (r : I) → U (Carrier B U r) → IProp I B U
      /-- The cut is closed under the operator. -/
      closed : ∀ r u, F.op r (cut r) u ⊢ cut r u
      /-- The cut fits. -/
      fits : ∀ r u, Fits (Rank.succ r) (cut r u)

    /-- The interpretation of a block at a cut: at each rank, what is known for the operator in
    the world closed at the cut. -/
    def blockAt (c : F.Cut) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
      knownAt (c.cut r) (F.op r) u

    /-- It is stratified, by the storage theorem of knowledge. -/
    instance stratified_blockAt (c : F.Cut) : Stratified (blockAt F c) :=
      ⟨fun r u => fits_knownAt (c.fits r) (F.fits r) u⟩

    /-- It unfolds exactly, because the cut is closed. -/
    theorem blockAt_unfold (c : F.Cut) (r : I) (u : U (Carrier B U r)) :
        blockAt F c r u ⊣⊢ F.op r (blockAt F c r) u :=
      knownAt_unfold (F.mono r) (c.closed r) u

    /-- It solves the block. -/
    instance isFixedPoint_blockAt (c : F.Cut) : F.IsFixedPoint (blockAt F c) :=
      ⟨blockAt_unfold F c⟩

    /-- It is inside the cut. -/
    theorem blockAt_le (c : F.Cut) (r : I) (u : U (Carrier B U r)) : blockAt F c r u ⊢ c.cut r u :=
      knownAt_le u

    /-- Coinduction below the cut: it is the greatest solution inside the cut. -/
    theorem blockAt_coind (c : F.Cut) {X : U (Carrier B U r) → IProp I B U}
        (h : ∀ u, X u ⊢ F.op r X u) (hc : ∀ u, X u ⊢ c.cut r u) (u : U (Carrier B U r)) :
        X u ⊢ blockAt F c r u :=
      knownAt_coind_mono (F.mono r) h hc u

    /-! ## The two extreme cuts -/

    /-- The open world. -/
    def Block.Cut.top : F.Cut where
      cut _ := ⊤
      closed r u :=
        (Lattice.le_top _ : F.op r ⊤ ≤ (⊤ : U (Carrier B U r) → IProp I B U)) u
      fits _ := FitsAll.sInf (s := fun _ => False) fun _ h => h.elim

    /-- The least closed cut, which is the least fixed point of the operator. -/
    def Block.Cut.least : F.Cut where
      cut r := lfp (F.op r)
      closed r u := lfp_fold (F.mono r) u
      fits r u := fits_lfp (F.mono r) (F.fits r) u

    /-- The least interpretation of a block: its interpretation at the least closed cut. -/
    def blockLfp (F : Block I B U) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
      blockAt F (Block.Cut.least F) r u

    /-- The greatest interpretation of a block: its interpretation in the open world. -/
    def blockGfp (F : Block I B U) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
      blockAt F (Block.Cut.top F) r u

    /-- The least interpretation is, at each rank, the least fixed point of the operator. -/
    theorem blockLfp_eq_lfp (r : I) : blockLfp F r = lfp (F.op r) :=
      knownAt_lfp (F.mono r)

    /-- The greatest interpretation is, at each rank, the greatest fixed point of the operator. -/
    theorem blockGfp_eq_gfp (r : I) : blockGfp F r = gfp (F.op r) :=
      knownAt_top_eq_gfp (F.mono r)

    /-- The greatest interpretation is, at each rank, what is known for the operator. -/
    theorem blockGfp_eq_known (r : I) : blockGfp F r = known (F.op r) :=
      knownAt_top

    /-! ## Stratification -/

    /-- The least interpretation is stratified. -/
    instance stratified_blockLfp : Stratified (blockLfp F) :=
      stratified_blockAt F (Block.Cut.least F)

    /-- The greatest interpretation is stratified. -/
    instance stratified_blockGfp : Stratified (blockGfp F) :=
      stratified_blockAt F (Block.Cut.top F)

    /-! ## Unfolding -/

    /-- The least interpretation unfolds exactly. -/
    theorem blockLfp_unfold (r : I) (u : U (Carrier B U r)) :
        blockLfp F r u ⊣⊢ F.op r (blockLfp F r) u :=
      blockAt_unfold F (Block.Cut.least F) r u

    /-- The greatest interpretation unfolds exactly. -/
    theorem blockGfp_unfold (r : I) (u : U (Carrier B U r)) :
        blockGfp F r u ⊣⊢ F.op r (blockGfp F r) u :=
      blockAt_unfold F (Block.Cut.top F) r u

    /-- The least interpretation solves the block. -/
    instance isFixedPoint_blockLfp : F.IsFixedPoint (blockLfp F) := ⟨blockLfp_unfold F⟩

    /-- The greatest interpretation solves the block. -/
    instance isFixedPoint_blockGfp : F.IsFixedPoint (blockGfp F) := ⟨blockGfp_unfold F⟩

    /-! ## Induction and coinduction -/

    /-- Induction: the least interpretation of rank `r` is below every pre-fixed point of the
    operator of rank `r`. -/
    theorem blockLfp_ind {X : U (Carrier B U r) → IProp I B U} (h : ∀ u, F.op r X u ⊢ X u)
        (u : U (Carrier B U r)) : blockLfp F r u ⊢ X u := by
      rw [blockLfp_eq_lfp]; exact lfp_ind h u

    /-- Strong induction: the induction hypothesis comes with the least interpretation itself. -/
    theorem blockLfp_ind_strong {X : U (Carrier B U r) → IProp I B U}
        (h : ∀ u, F.op r (fun u => iprop(X u ∧ blockLfp F r u)) u ⊢ X u) (u : U (Carrier B U r)) :
        blockLfp F r u ⊢ X u := by
      rw [blockLfp_eq_lfp] at h ⊢; exact lfp_ind_strong (F.mono r) h u

    /-- Coinduction: every post-fixed point of the operator of rank `r` is below the greatest
    interpretation of rank `r`. It is coinduction below the cut of the open world. -/
    theorem blockGfp_coind {X : U (Carrier B U r) → IProp I B U} (h : ∀ u, X u ⊢ F.op r X u)
        (u : U (Carrier B U r)) : X u ⊢ blockGfp F r u :=
      blockAt_coind F (Block.Cut.top F) h (Lattice.le_top X) u

    /-- Strong coinduction: the candidate may fall back on the greatest interpretation itself. -/
    theorem blockGfp_coind_strong {X : U (Carrier B U r) → IProp I B U}
        (h : ∀ u, X u ⊢ F.op r (fun u => iprop(X u ∨ blockGfp F r u)) u) (u : U (Carrier B U r)) :
        X u ⊢ blockGfp F r u := by
      rw [blockGfp_eq_gfp] at h ⊢; exact gfp_coind_strong (F.mono r) h u

    /-- The least interpretation is below the greatest. -/
    theorem blockLfp_le_blockGfp (r : I) (u : U (Carrier B U r)) :
        blockLfp F r u ⊢ blockGfp F r u :=
      blockGfp_coind F (fun u => (blockLfp_unfold F r u).1) u

**Block 10.** Appended to `Model/Contracts/Antitone.lean`, after the two declarations that
come from `Contracts/Knowledge.lean`.

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L] {C : L → L} {t d : L}

    /-- **Theorem 1 as knowledge at a cut.** For an antitone `C`, `d` is anchored by the tests `t`
    exactly when it contains the tests, what passes the tests is consistent, and `d` is what is
    known in the world closed at what passes the tests. The proof uses the three hypotheses of
    `Anchored` and the antitone regime of knowledge, and no other theorem about `Anchored`. -/
    theorem anchored_iff_knownAt (hC : Antitone C) :
        Anchored C t d ↔ t ≤ d ∧ Consistent C (C t) ∧ d = knownAt (C t) C := by
      constructor
      · intro h
        have e : d = C t :=
          le_antisymm (Consistent.le_apply_of_antitone hC h.compatible h.admissible) h.sufficient
        have hc : Consistent C (C t) := e ▸ h.compatible
        exact ⟨h.admissible, hc, by rw [knownAt_tests hC hc]; exact e⟩
      · rintro ⟨ht, hc, e⟩
        rw [knownAt_tests hC hc] at e
        subst e
        exact ⟨ht, hc, le_refl _⟩

    /-- An anchored fixed point is what is known at the cut of what passes its tests. -/
    theorem Anchored.eq_knownAt (hC : Antitone C) (h : Anchored C t d) : d = knownAt (C t) C :=
      ((anchored_iff_knownAt hC).1 h).2.2

    /-- It is also what is known in the world closed at itself. -/
    theorem Anchored.knownAt_eq (h : Anchored C t d) : knownAt d C = d :=
      knownAt_self h.compatible

    /-- Starting with the tests: tests that pass themselves, with what passes them consistent,
    have an anchored fixed point, and it is what is known at the cut of what passes them. -/
    theorem anchored_knownAt_tests (hC : Antitone C) (ht : t ≤ C t) (hc : Consistent C (C t)) :
        Anchored C t (knownAt (C t) C) :=
      (anchored_iff_knownAt hC).2 ⟨by rw [knownAt_tests hC hc]; exact ht, hc, rfl⟩

    end Lattice
    end NoStepIndex

**Block 11.** Appended to `ProgramLogic/Stored/Judgment.lean`.

    namespace NoStepIndex
    open Iris Iris.BI
    open Iris.ProgramLogic Iris.ProgramLogic.Language

    variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _} [Registry PROP Nm K]
    variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
    variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

    /-- The stored judgment is what is known for the step in the open world. -/
    theorem stored_eq_knownAt : stored (Expr := Expr) S d J = knownAt ⊤ (wpStep S d J) :=
      knownAt_top.symm

    /-- The total judgment is what is known for the step at the least closed cut. -/
    theorem twp_eq_knownAt :
        (fun a : NSet Nm × Expr × (Val → PROP) => twp S d a.1 a.2.1 a.2.2) =
          knownAt (lfp (wpPre (Expr := Expr) S d)) (wpPre S d) :=
      (knownAt_lfp wpPre_mono).symm

    end NoStepIndex

## 12. A further step: higher-order ghost state, with invariants as an application

**Raised and decided by the owner on 2026-12-12.** In Iris an invariant is a library built
from higher-order ghost state. The prototype is structured in the same way: the theory
presents general results about higher-order ghost state, and invariants are one application.
The whole theory is redesigned on this, and the cost is not a constraint. The design is
`docs/stratified-higher-order-ghost-state.md`. It replaces what this section said before,
which put the step as optional and in two stages. This section keeps the summary.

**The general form.** For ranks `I`, a base `B` and a constructor `GF` of resource algebras,
with no law:

    Hlt r     = B × ((s : {s // s < r}) → GF (Carrier s))     the world below r
    Carrier r = Hlt r → Prop                                   the predicates on it
    World     = B × ((r : I) → GF (Carrier r))

The world of the package is the case of the registry of invariants,
`GF X = Name → Cell (X ⊕ U X)`.

**The layers of the model.** The tower for any `GF`; the discipline of ranks and exact
reflection (`Fits`, `lift`, `repr`); ghost state (ownership at a rank with the rules of `own`
in Iris, its rank, components of a world, names with allocation); labels and decoders;
knowledge at a cut. These are the core, and none of them mentions an invariant. Saved
propositions, invariants, blocks of labels and the rest are libraries.

**Labels and decoders.** This section asked before whether they are "a library of their own
or part of the library of invariants". That was put wrongly. They are the general technique
by which ghost state holds a proposition of its own rank, by a name whose meaning is given
after the world is built, and they are a layer of the core. Every library of ghost state
holds labels, and one decoder reads them all. The design says why they looked specific to
invariants (its §6.2).

**What stays with invariants.** The program logic. The weakest precondition is defined with
the masked update, so `ProgramLogic/Judgment/` imports `Model/Inv/`, as the program logic of
Iris is built on its invariants. `Model/Inv/` becomes a library of the model, and rule R5
gets this one exception.

**What was checked.** 36 modules compile against the package: the tower, ranks and reflection
for any `GF`; ownership, components and names; labels and decoders, and blocks, with no import
of invariants; saved propositions built on ownership, with exact agreement; the registry of
invariants as an instance in any world that contains it, with adequacy and what fits at a
cut. The files are in `docs/ghost-state-check/`. What was not checked is in the design (its
§13).

## Appendix: the new Lean

Eleven blocks, in the order of step 4 of §9. Each is printed as it was compiled. A block
other than the first is a part of a file, and the line before it says where it goes.

**Block 1.** `Model/Knowledge/Cut.lean`, the whole file.

    import NoStepIndex.Lib.Knowledge.Knowledge

    /-! # Knowledge at a cut

    The one construction of the theory of self-reference. For a validity `V` with no law and a
    knowledge `u`, the *cut*, `knownAt u V` is what is known for `V` in the world closed at `u`:
    knowledge is read below `u`, and only what is below `u` is valid. It is consistent for `V`,
    and every consistent knowledge is of this form. -/

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L]

    /-- The validity `V` in the world closed at `u`. -/
    def cutAt (u : L) (V : L → L) (y : L) : L := V (y ⊓ u) ⊓ u

    /-- What is known for `V` in the world closed at `u`. -/
    def knownAt (u : L) (V : L → L) : L := known (Generated (cutAt u V)) (cutAt u V)

    variable {V : L → L} {u x : L}

    theorem inf_eq_left' {a b : L} (h : a ≤ b) : a ⊓ b = a :=
      le_antisymm inf_le_left (le_inf (le_refl a) h)

    theorem inf_eq_right' {a b : L} (h : b ≤ a) : a ⊓ b = b :=
      le_antisymm inf_le_right (le_inf h (le_refl b))

    /-- What is known in the world closed at `u` is below `u`. -/
    theorem knownAt_le : knownAt u V ≤ u := by
      have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_generated_consistent
      exact le_trans h inf_le_right

    /-- **Existence.** For any validity and any cut, what is known in the closed world is
    consistent for the validity itself. -/
    theorem knownAt_consistent : Consistent V (knownAt u V) := by
      have h : knownAt u V ≤ V (knownAt u V ⊓ u) ⊓ u := known_generated_consistent
      have h' : knownAt u V ≤ V (knownAt u V ⊓ u) := le_trans h inf_le_left
      rw [inf_eq_left' knownAt_le] at h'
      exact h'

    /-- **Introduction.** A knowledge below the cut is known in the closed world if it is valid
    at every global knowledge of the closed world that contains it. -/
    theorem le_knownAt (hu : x ≤ u)
        (h : ∀ y, Generated (cutAt u V) y → x ≤ y → x ≤ V (y ⊓ u)) : x ≤ knownAt u V :=
      Robust.le_known fun y hy hxy => le_inf (h y hy hxy) hu

    /-- **Completeness.** Every consistent knowledge is what is known in the world closed at
    itself. -/
    theorem knownAt_self (h : Consistent V x) : knownAt x V = x := by
      apply le_antisymm knownAt_le
      refine le_knownAt (le_refl x) fun y _ hxy => ?_
      rw [inf_eq_right' hxy]
      exact h

    /-- The consistent knowledges are exactly the values of `knownAt · V`. -/
    theorem consistent_iff_exists_knownAt : Consistent V x ↔ ∃ u, knownAt u V = x :=
      ⟨fun h => ⟨x, knownAt_self h⟩, fun ⟨_, e⟩ => e ▸ knownAt_consistent⟩

    /-- The open world: the cut at `⊤` changes nothing. -/
    theorem cutAt_top : cutAt (⊤ : L) V = V := by
      funext y
      show V (y ⊓ ⊤) ⊓ ⊤ = V y
      rw [inf_eq_left' (le_top y), inf_eq_left' (le_top (V y))]

    /-- What is known is what is known in the open world. -/
    theorem knownAt_top : knownAt (⊤ : L) V = known (Generated V) V := by
      unfold knownAt; rw [cutAt_top]

    /-- **Exactness.** What is known in a closed world solves `x = V x` as soon as its validity
    is below it. -/
    theorem knownAt_eq_apply (h : V (knownAt u V) ≤ knownAt u V) :
        knownAt u V = V (knownAt u V) :=
      le_antisymm knownAt_consistent h

    end Lattice
    end NoStepIndex

**Block 2.** Appended to `Model/Knowledge/BIKnowledge.lean`.

    namespace NoStepIndex
    open Iris BI

    variable {PROP : Type _} [BI PROP] {C : Type _}

    /-- What is known for the validity `V` in the world closed at the cut `u`
    (`Lattice.knownAt` on the lattice of families of propositions). -/
    def knownAt (u : C → PROP) (V : (C → PROP) → C → PROP) : C → PROP := Lattice.knownAt u V

    variable {u : C → PROP} {V : (C → PROP) → C → PROP}

    /-- What is known in the world closed at `u` is in `u`. -/
    theorem knownAt_le (c : C) : knownAt u V c ⊢ u c :=
      (Lattice.knownAt_le : Lattice.knownAt u V ≤ u) c

    /-- **Elimination.** What is known in a closed world is consistent for `V`: its claims are
    valid at it. -/
    theorem knownAt_elim (c : C) : knownAt u V c ⊢ V (knownAt u V) c :=
      (Lattice.knownAt_consistent : Lattice.knownAt u V ≤ V (Lattice.knownAt u V)) c

    /-- **Coinduction.** A family `X` of claims inside the cut is known in the closed world if
    each of them is valid at every global knowledge of the closed world that contains `X`. -/
    theorem knownAt_coind {X : C → PROP} (hu : ∀ c, X c ⊢ u c)
        (h : ∀ G, Generated (Lattice.cutAt u V) G → (∀ c, X c ⊢ G c) →
          ∀ c, X c ⊢ V (fun c => iprop(G c ∧ u c)) c) (c : C) : X c ⊢ knownAt u V c :=
      Lattice.le_knownAt (x := X) hu
        (fun G hG hX => by rw [Lattice.pi_inf_eq]; exact h G hG hX) c

    /-- **Completeness.** A consistent knowledge is what is known in the world closed at it. -/
    theorem knownAt_self {X : C → PROP} (h : ∀ c, X c ⊢ V X c) : knownAt X V = X :=
      Lattice.knownAt_self h

    /-- What is known is what is known in the open world. -/
    theorem knownAt_top : knownAt (⊤ : C → PROP) V = known V := Lattice.knownAt_top

    /-- **Exactness.** What is known in a closed world unfolds exactly as soon as its validity
    entails it. -/
    theorem knownAt_exact (h : ∀ c, V (knownAt u V) c ⊢ knownAt u V c) (c : C) :
        knownAt u V c ⊣⊢ V (knownAt u V) c :=
      ⟨knownAt_elim c, h c⟩

    end NoStepIndex

**Block 3.** Appended to `Model/Knowledge/Tower.lean`, after the five declarations that come
from `ClaimsTower.lean`.

    namespace NoStepIndex
    open Iris Iris.BI

    universe u v

    variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
    variable {C : Type _} {b : I} {V : (C → IProp I B U) → C → IProp I B U}

    /-- The knowledges that fit at `b` are closed under the binary meet. -/
    theorem FitsAll.inf {G u : C → IProp I B U} (hG : FitsAll b G) (hu : FitsAll b u) :
        FitsAll b (Lattice.inf G u) :=
      FitsAll.sInf fun _ hX => by rcases hX with rfl | rfl <;> assumption

    /-- **What is known at a cut can be stored.** If the cut fits at `b` and the validity
    preserves fitting at `b`, what is known in the world closed at the cut fits at `b`. -/
    theorem fits_knownAt {u : C → IProp I B U} (hu : FitsAll b u)
        (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (knownAt u V) :=
      fits_known (V := Lattice.cutAt u V) fun _ hG => (hV _ (hG.inf hu)).inf hu

    end NoStepIndex

**Block 4.** `Model/Regimes/Monotone.lean`, after the six declarations that move into it.

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L] {V : L → L} {u u' x : L}

    /-- Coinduction below a cut: a consistent knowledge below the cut is known. -/
    theorem le_knownAt_of_monotone (hV : Monotone V) (hx : Consistent V x) (hxu : x ≤ u) :
        x ≤ knownAt u V :=
      le_knownAt hxu fun _ _ hxy => le_trans hx (hV (le_inf hxy hxu))

    /-- What is known grows with the cut. -/
    theorem knownAt_mono_cut (hV : Monotone V) (h : u ≤ u') : knownAt u V ≤ knownAt u' V :=
      le_knownAt_of_monotone hV knownAt_consistent (le_trans knownAt_le h)

    /-- **A closed cut gives an exact solution.** -/
    theorem knownAt_eq_apply_of_monotone (hV : Monotone V) (hu : V u ≤ u) :
        knownAt u V = V (knownAt u V) :=
      knownAt_eq_apply <| le_knownAt_of_monotone hV (hV knownAt_consistent)
        (le_trans (hV knownAt_le) hu)

    /-- It is the greatest solution below the cut. -/
    theorem le_knownAt_of_eq_apply (hV : Monotone V) (hx : x = V x) (hxu : x ≤ u) :
        x ≤ knownAt u V :=
      le_knownAt_of_monotone hV (le_of_eq hx) hxu

    /-- The open world: the greatest fixed point. -/
    theorem knownAt_top_of_monotone (hV : Monotone V) : knownAt (⊤ : L) V = gfp V := by
      rw [knownAt_top, known_generated_eq_gfp hV]

    /-- The least closed cut: the least fixed point. -/
    theorem knownAt_lfp (hV : Monotone V) : knownAt (lfp V) V = lfp V :=
      knownAt_self (le_of_eq (lfp_unfold hV))

    /-- The least fixed point is below what is known in every closed world. -/
    theorem lfp_le_knownAt (hV : Monotone V) (hu : V u ≤ u) : lfp V ≤ knownAt u V :=
      lfp_ind (ge_of_eq (knownAt_eq_apply_of_monotone hV hu))

    /-- **The least solution is what is known in every closed world.** -/
    theorem lfp_eq_sInf_knownAt (hV : Monotone V) :
        lfp V = sInf fun z => ∃ u, V u ≤ u ∧ knownAt u V = z :=
      le_antisymm (le_sInf fun _ ⟨_, hu, e⟩ => e ▸ lfp_le_knownAt hV hu)
        (sInf_le ⟨lfp V, lfp_fold hV, knownAt_lfp hV⟩)

    end Lattice
    end NoStepIndex

**Block 5.** `Model/Regimes/BIMonotone.lean`, after `known_eq_gfp`.

    namespace NoStepIndex
    open Iris BI

    variable {PROP : Type _} [BI PROP] {C : Type _} {u : C → PROP} {V : (C → PROP) → C → PROP}

    /-- A closed cut gives an exact solution. -/
    theorem knownAt_unfold (hV : Mono V) (hu : ∀ c, V u c ⊢ u c) (c : C) :
        knownAt u V c ⊣⊢ V (knownAt u V) c :=
      knownAt_exact (Lattice.ge_of_eq
        (Lattice.knownAt_eq_apply_of_monotone (mono_iff_monotone.1 hV) hu)) c

    /-- Coinduction below a cut, for a monotone validity. -/
    theorem knownAt_coind_mono (hV : Mono V) {X : C → PROP} (hX : ∀ c, X c ⊢ V X c)
        (hXu : ∀ c, X c ⊢ u c) (c : C) : X c ⊢ knownAt u V c :=
      Lattice.le_knownAt_of_monotone (mono_iff_monotone.1 hV) hX hXu c

    /-- The open world: the greatest fixed point. -/
    theorem knownAt_top_eq_gfp (hV : Mono V) : knownAt (⊤ : C → PROP) V = gfp V := by
      rw [knownAt_top, known_eq_gfp hV]

    /-- The least closed cut: the least fixed point. -/
    theorem knownAt_lfp (hV : Mono V) : knownAt (lfp V) V = lfp V := by
      rw [lfp_eq_lattice_lfp]; exact Lattice.knownAt_lfp (mono_iff_monotone.1 hV)

    end NoStepIndex

**Block 6.** `Model/Regimes/Antitone.lean`, after the two declarations that move into it.

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L] {V C : L → L} {u x t : L}

    /-- What is known in the open world, for an antitone validity: what is valid at every
    knowledge. -/
    theorem known_generated_of_antitone (hV : Antitone V) : known (Generated V) V = V ⊤ :=
      le_antisymm (Generated.known_le_apply generated_top)
        (Robust.le_known fun y _ _ => hV (le_top y))

    theorem cutAt_antitone (hV : Antitone V) : Antitone (cutAt u V) := fun _ _ h =>
      le_inf (le_trans inf_le_left (hV (le_inf (le_trans inf_le_left h) inf_le_right)))
        inf_le_right

    /-- What is known in the world closed at `u` is what passes `u`, within `u`. -/
    theorem knownAt_of_antitone (hV : Antitone V) : knownAt u V = V u ⊓ u := by
      unfold knownAt
      rw [known_generated_of_antitone (cutAt_antitone hV)]
      show V (⊤ ⊓ u) ⊓ u = V u ⊓ u
      rw [inf_eq_right' (le_top u)]

    /-- A consistent knowledge that contains the tests passes the tests. -/
    theorem Consistent.le_apply_of_antitone (hV : Antitone V) (hx : Consistent V x) (ht : t ≤ x) :
        x ≤ V t :=
      le_trans hx (hV ht)

    /-- The cut at what passes the tests: if that is consistent, it is what is known there. -/
    theorem knownAt_tests (hC : Antitone C) (hc : Consistent C (C t)) : knownAt (C t) C = C t := by
      rw [knownAt_of_antitone hC]
      exact inf_eq_right' hc

    /-- **Tests that pass themselves give an exact solution.** -/
    theorem knownAt_tests_eq_apply (hC : Antitone C) (ht : t ≤ C t) (hc : Consistent C (C t)) :
        knownAt (C t) C = C (knownAt (C t) C) :=
      knownAt_eq_apply (by rw [knownAt_tests hC hc]; exact hC ht)

    end Lattice
    end NoStepIndex

**Block 7.** `Model/Regimes/Strata.lean`, after the section "Strata".

    namespace NoStepIndex
    namespace Lattice

    section Strata
    variable {I : Type _} {lt : I → I → Prop} {C : I → Type _} [∀ r, CompleteLattice (C r)]

    /-- The stratified knowledge with a cut at every rank: at each rank `r`, what is known for the
    validity of rank `r` in the world closed at the cut of rank `r`, both taken at the stratified
    knowledge of the ranks below `r`. -/
    noncomputable def knownStratAt (hwf : WellFounded lt) (u : ∀ r, (∀ s, lt s r → C s) → C r)
        (V : ∀ r, (∀ s, lt s r → C s) → C r → C r) : ∀ r, C r :=
      knownStrat hwf (fun r below => Generated (cutAt (u r below) (V r below)))
        (fun r below => cutAt (u r below) (V r below))

    variable {hwf : WellFounded lt} {u : ∀ r, (∀ s, lt s r → C s) → C r}
      {V : ∀ r, (∀ s, lt s r → C s) → C r → C r}

    theorem knownStratAt_eq (r : I) :
        knownStratAt hwf u V r =
          knownAt (u r fun s _ => knownStratAt hwf u V s) (V r fun s _ => knownStratAt hwf u V s) :=
      knownStrat_eq r

    /-- The stratified knowledge is consistent at every rank, for any validities and any cuts. -/
    theorem knownStratAt_consistent (r : I) :
        knownStratAt hwf u V r ≤
          V r (fun s _ => knownStratAt hwf u V s) (knownStratAt hwf u V r) := by
      have e := knownStratAt_eq (hwf := hwf) (u := u) (V := V) r
      have h : Consistent (V r fun s _ => knownStratAt hwf u V s)
          (knownAt (u r fun s _ => knownStratAt hwf u V s) (V r fun s _ => knownStratAt hwf u V s)) :=
        knownAt_consistent
      rw [← e] at h
      exact h

    /-- It is below its cut at every rank. -/
    theorem knownStratAt_le (r : I) :
        knownStratAt hwf u V r ≤ u r fun s _ => knownStratAt hwf u V s := by
      rw [knownStratAt_eq]; exact knownAt_le

    end Strata

    end Lattice
    end NoStepIndex

**Block 8.** `Model/Regimes/Measure.lean`, after the two declarations that move into it.

    namespace NoStepIndex
    namespace Lattice

    section Measure
    variable {C M : Type _} [CompleteLattice M] {lt : C → C → Prop} {T : (C → M) → C → M}
      {u : C → M}

    /-- What is known for the measured validity, at any cut, entails the judgment itself: a claim
    may use the claims below it. -/
    theorem knownAt_measured_le (hwf : WellFounded lt) :
        knownAt u (measured lt T) ≤ T (knownAt u (measured lt T)) :=
      le_of_le_measured hwf knownAt_consistent

    end Measure

    end Lattice
    end NoStepIndex

**Block 9.** In `Model/Labels/Block.lean`, inside the section of the file and after the line
`variable (F : Block I B U) {r : I}`. It replaces the definitions of `blockLfp` and `blockGfp`
and the sections "Stratification", "Unfolding" and "Induction and coinduction" up to
`blockLfp_le_blockGfp`. The class `SubBlock.IsFixedPoint` comes before it, and
`SubBlock.IsFixedPoint.dec_unfold` and the last three theorems of the file come after it,
unchanged.

    /-! ## The interpretation at a cut -/

    /-- A cut of a block: at every rank a candidate interpretation that the operator maps into
    itself and that fits at the successor of the rank. -/
    structure Block.Cut (F : Block I B U) where
      /-- The cut of rank `r`. -/
      cut : (r : I) → U (Carrier B U r) → IProp I B U
      /-- The cut is closed under the operator. -/
      closed : ∀ r u, F.op r (cut r) u ⊢ cut r u
      /-- The cut fits. -/
      fits : ∀ r u, Fits (Rank.succ r) (cut r u)

    /-- The interpretation of a block at a cut: at each rank, what is known for the operator in
    the world closed at the cut. -/
    def blockAt (c : F.Cut) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
      knownAt (c.cut r) (F.op r) u

    /-- It is stratified, by the storage theorem of knowledge. -/
    instance stratified_blockAt (c : F.Cut) : Stratified (blockAt F c) :=
      ⟨fun r u => fits_knownAt (c.fits r) (F.fits r) u⟩

    /-- It unfolds exactly, because the cut is closed. -/
    theorem blockAt_unfold (c : F.Cut) (r : I) (u : U (Carrier B U r)) :
        blockAt F c r u ⊣⊢ F.op r (blockAt F c r) u :=
      knownAt_unfold (F.mono r) (c.closed r) u

    /-- It solves the block. -/
    instance isFixedPoint_blockAt (c : F.Cut) : F.IsFixedPoint (blockAt F c) :=
      ⟨blockAt_unfold F c⟩

    /-- It is inside the cut. -/
    theorem blockAt_le (c : F.Cut) (r : I) (u : U (Carrier B U r)) : blockAt F c r u ⊢ c.cut r u :=
      knownAt_le u

    /-- Coinduction below the cut: it is the greatest solution inside the cut. -/
    theorem blockAt_coind (c : F.Cut) {X : U (Carrier B U r) → IProp I B U}
        (h : ∀ u, X u ⊢ F.op r X u) (hc : ∀ u, X u ⊢ c.cut r u) (u : U (Carrier B U r)) :
        X u ⊢ blockAt F c r u :=
      knownAt_coind_mono (F.mono r) h hc u

    /-! ## The two extreme cuts -/

    /-- The open world. -/
    def Block.Cut.top : F.Cut where
      cut _ := ⊤
      closed r u :=
        (Lattice.le_top _ : F.op r ⊤ ≤ (⊤ : U (Carrier B U r) → IProp I B U)) u
      fits _ := FitsAll.sInf (s := fun _ => False) fun _ h => h.elim

    /-- The least closed cut, which is the least fixed point of the operator. -/
    def Block.Cut.least : F.Cut where
      cut r := lfp (F.op r)
      closed r u := lfp_fold (F.mono r) u
      fits r u := fits_lfp (F.mono r) (F.fits r) u

    /-- The least interpretation of a block: its interpretation at the least closed cut. -/
    def blockLfp (F : Block I B U) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
      blockAt F (Block.Cut.least F) r u

    /-- The greatest interpretation of a block: its interpretation in the open world. -/
    def blockGfp (F : Block I B U) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
      blockAt F (Block.Cut.top F) r u

    /-- The least interpretation is, at each rank, the least fixed point of the operator. -/
    theorem blockLfp_eq_lfp (r : I) : blockLfp F r = lfp (F.op r) :=
      knownAt_lfp (F.mono r)

    /-- The greatest interpretation is, at each rank, the greatest fixed point of the operator. -/
    theorem blockGfp_eq_gfp (r : I) : blockGfp F r = gfp (F.op r) :=
      knownAt_top_eq_gfp (F.mono r)

    /-- The greatest interpretation is, at each rank, what is known for the operator. -/
    theorem blockGfp_eq_known (r : I) : blockGfp F r = known (F.op r) :=
      knownAt_top

    /-! ## Stratification -/

    /-- The least interpretation is stratified. -/
    instance stratified_blockLfp : Stratified (blockLfp F) :=
      stratified_blockAt F (Block.Cut.least F)

    /-- The greatest interpretation is stratified. -/
    instance stratified_blockGfp : Stratified (blockGfp F) :=
      stratified_blockAt F (Block.Cut.top F)

    /-! ## Unfolding -/

    /-- The least interpretation unfolds exactly. -/
    theorem blockLfp_unfold (r : I) (u : U (Carrier B U r)) :
        blockLfp F r u ⊣⊢ F.op r (blockLfp F r) u :=
      blockAt_unfold F (Block.Cut.least F) r u

    /-- The greatest interpretation unfolds exactly. -/
    theorem blockGfp_unfold (r : I) (u : U (Carrier B U r)) :
        blockGfp F r u ⊣⊢ F.op r (blockGfp F r) u :=
      blockAt_unfold F (Block.Cut.top F) r u

    /-- The least interpretation solves the block. -/
    instance isFixedPoint_blockLfp : F.IsFixedPoint (blockLfp F) := ⟨blockLfp_unfold F⟩

    /-- The greatest interpretation solves the block. -/
    instance isFixedPoint_blockGfp : F.IsFixedPoint (blockGfp F) := ⟨blockGfp_unfold F⟩

    /-! ## Induction and coinduction -/

    /-- Induction: the least interpretation of rank `r` is below every pre-fixed point of the
    operator of rank `r`. -/
    theorem blockLfp_ind {X : U (Carrier B U r) → IProp I B U} (h : ∀ u, F.op r X u ⊢ X u)
        (u : U (Carrier B U r)) : blockLfp F r u ⊢ X u := by
      rw [blockLfp_eq_lfp]; exact lfp_ind h u

    /-- Strong induction: the induction hypothesis comes with the least interpretation itself. -/
    theorem blockLfp_ind_strong {X : U (Carrier B U r) → IProp I B U}
        (h : ∀ u, F.op r (fun u => iprop(X u ∧ blockLfp F r u)) u ⊢ X u) (u : U (Carrier B U r)) :
        blockLfp F r u ⊢ X u := by
      rw [blockLfp_eq_lfp] at h ⊢; exact lfp_ind_strong (F.mono r) h u

    /-- Coinduction: every post-fixed point of the operator of rank `r` is below the greatest
    interpretation of rank `r`. It is coinduction below the cut of the open world. -/
    theorem blockGfp_coind {X : U (Carrier B U r) → IProp I B U} (h : ∀ u, X u ⊢ F.op r X u)
        (u : U (Carrier B U r)) : X u ⊢ blockGfp F r u :=
      blockAt_coind F (Block.Cut.top F) h (Lattice.le_top X) u

    /-- Strong coinduction: the candidate may fall back on the greatest interpretation itself. -/
    theorem blockGfp_coind_strong {X : U (Carrier B U r) → IProp I B U}
        (h : ∀ u, X u ⊢ F.op r (fun u => iprop(X u ∨ blockGfp F r u)) u) (u : U (Carrier B U r)) :
        X u ⊢ blockGfp F r u := by
      rw [blockGfp_eq_gfp] at h ⊢; exact gfp_coind_strong (F.mono r) h u

    /-- The least interpretation is below the greatest. -/
    theorem blockLfp_le_blockGfp (r : I) (u : U (Carrier B U r)) :
        blockLfp F r u ⊢ blockGfp F r u :=
      blockGfp_coind F (fun u => (blockLfp_unfold F r u).1) u

**Block 10.** Appended to `Model/Contracts/Antitone.lean`, after the two declarations that
come from `Contracts/Knowledge.lean`.

    namespace NoStepIndex
    namespace Lattice

    variable {L : Type _} [CompleteLattice L] {C : L → L} {t d : L}

    /-- **Theorem 1 as knowledge at a cut.** For an antitone `C`, `d` is anchored by the tests `t`
    exactly when it contains the tests, what passes the tests is consistent, and `d` is what is
    known in the world closed at what passes the tests. The proof uses the three hypotheses of
    `Anchored` and the antitone regime of knowledge, and no other theorem about `Anchored`. -/
    theorem anchored_iff_knownAt (hC : Antitone C) :
        Anchored C t d ↔ t ≤ d ∧ Consistent C (C t) ∧ d = knownAt (C t) C := by
      constructor
      · intro h
        have e : d = C t :=
          le_antisymm (Consistent.le_apply_of_antitone hC h.compatible h.admissible) h.sufficient
        have hc : Consistent C (C t) := e ▸ h.compatible
        exact ⟨h.admissible, hc, by rw [knownAt_tests hC hc]; exact e⟩
      · rintro ⟨ht, hc, e⟩
        rw [knownAt_tests hC hc] at e
        subst e
        exact ⟨ht, hc, le_refl _⟩

    /-- An anchored fixed point is what is known at the cut of what passes its tests. -/
    theorem Anchored.eq_knownAt (hC : Antitone C) (h : Anchored C t d) : d = knownAt (C t) C :=
      ((anchored_iff_knownAt hC).1 h).2.2

    /-- It is also what is known in the world closed at itself. -/
    theorem Anchored.knownAt_eq (h : Anchored C t d) : knownAt d C = d :=
      knownAt_self h.compatible

    /-- Starting with the tests: tests that pass themselves, with what passes them consistent,
    have an anchored fixed point, and it is what is known at the cut of what passes them. -/
    theorem anchored_knownAt_tests (hC : Antitone C) (ht : t ≤ C t) (hc : Consistent C (C t)) :
        Anchored C t (knownAt (C t) C) :=
      (anchored_iff_knownAt hC).2 ⟨by rw [knownAt_tests hC hc]; exact ht, hc, rfl⟩

    end Lattice
    end NoStepIndex

**Block 11.** Appended to `ProgramLogic/Stored/Judgment.lean`.

    namespace NoStepIndex
    open Iris Iris.BI
    open Iris.ProgramLogic Iris.ProgramLogic.Language

    variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _} [Registry PROP Nm K]
    variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
    variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

    /-- The stored judgment is what is known for the step in the open world. -/
    theorem stored_eq_knownAt : stored (Expr := Expr) S d J = knownAt ⊤ (wpStep S d J) :=
      knownAt_top.symm

    /-- The total judgment is what is known for the step at the least closed cut. -/
    theorem twp_eq_knownAt :
        (fun a : NSet Nm × Expr × (Val → PROP) => twp S d a.1 a.2.1 a.2.2) =
          knownAt (lfp (wpPre (Expr := Expr) S d)) (wpPre S d) :=
      (knownAt_lfp wpPre_mono).symm

    end NoStepIndex
