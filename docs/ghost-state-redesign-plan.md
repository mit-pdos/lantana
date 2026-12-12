# Plan: the redesign of the prototype on general higher-order ghost state

## Status

This is the plan for the redesign proposed in `docs/ghost-state-redesign-proposal.md` ("the
proposal"), of the package `no-step-index/NoStepIndex/` on the branch
`agent/no-step-index-theory`. The theory is in `docs/stratified-higher-order-ghost-state.md`
("the theory"). `docs/ghost-state-redesign-handoff.md` says how to start and what to report.

The plan was written against the commit `374ca94` of that branch: 164 Lean files. The line
count of a present file is of that commit, and the line count of a new file is of the check.

Most of the work exists already as files that compile. `docs/ghost-state-check/` holds an
overlay over the package: the new files, and the present files ported. This plan calls it "the
check". For every file the plan says where its text comes from:

| Mark | Meaning |
|---|---|
| unchanged | the file does not mention the world; nothing to do |
| check | the file is in the check and compiles there; start from it |
| script | the port script of the check (`tools/port.py`) produces it from the present file, and the result compiles |
| hand | the port script produces it and the result does not compile yet; finish it by hand (§5.2) |
| rewrite | the file is written again on the new library |
| new | a new file that is not in the check |
| moved | the file moves; its text is in the check under the new path |
| deleted | the file is deleted; the row says what replaces it |

A file from the check is a starting point. Phase 7 says what is still owed on those files.

## 1. The phases

The type of propositions changes in Phase 1, so the package does not build as a whole from
Phase 1 until Phase 4 is done. Each phase before that ends with a build of the modules it
names, which must finish with no error and no warning. The gate of the package
(`scripts/check-all.sh`) is run from Phase 5 on.

| Phase | Content | Ends with |
|---|---|---|
| 0 | baseline | the gate passes on the unchanged tree |
| 1 | the core of the model | build of its modules |
| 2 | the libraries of the model | build of its modules |
| 3 | the program logic and HeapLang | build of its modules |
| 4 | the examples | `lake build`: no error, no warning |
| 5 | the scripts of the gate | checks 1, 2, 5, 6 of the gate pass |
| 6 | the documents | the gate passes |
| 7 | the text of the files, and the report | the gate passes |

Commit at the end of every phase, and more often inside Phase 4.

## 2. Phase 0: baseline

1. Create the worktree for the work (the handoff says how). Do not work in
   `/work/wt/lantana-no-step-index-theory`.
2. Check that the tip of `agent/no-step-index-theory` is `374ca94`. If it has moved, list the
   files changed since (`git diff --stat 374ca94 HEAD -- no-step-index`). For each changed
   file that is also in the check, carry the change over to the check's copy before using it.
3. Run the gate (`cd no-step-index && scripts/check-all.sh`). It must print
   `all checks passed`. Record the output of checks 5 and 6: the four intended findings of the
   linters and the axioms are the reference for Phase 5.

## 3. Phase 1: the core of the model

### `Model/Tower/` (13 files → 8)

| File | Lines | Mark | Note |
|---|---|---|---|
| `Rank.lean` | 204 | unchanged | |
| `World.lean` | 625 | check | the world over `GF`; `World.point`, `World.ghost` replace `World.cell`, `World.ofRegs`; no import of the cell algebra |
| `IProp.lean` | 53 | check | |
| `Fits.lean` | 408 | check | `Fits.iff_exists_lift`; `livesBelow_point` for `livesBelow_cell` |
| `FitsFix.lean` | 107 | check | |
| `Floor.lean` | 487 | check | its test section was cut in the check; restore it (Phase 7) |
| `HasRank.lean` | 396 | check | as `Floor.lean` |
| `RankLe.lean` | 165 | check | as `Floor.lean` |
| `Decoder.lean` | 124 | deleted | becomes `Model/Ghost/Labels.lean` |
| `Registry.lean` | 497 | deleted | becomes `Model/InvTower/Registry.lean` (Phase 2) |
| `Cut.lean` | 240 | deleted | becomes `Model/InvTower/Cut.lean` |
| `Invariants.lean` | 435 | deleted | becomes `Model/InvTower/Invariants.lean`; `InvGS` becomes `LabelGS` in `Model/Ghost/Labels.lean` |
| `WorldOrder.lean` | 95 | deleted | becomes `Model/InvTower/WorldOrder.lean` |

Use `git mv` for the five files that move, then replace their text, so that the history
follows them.

### `Model/Ghost/` (new, 6 files)

| File | Lines | Mark | Content |
|---|---|---|---|
| `Own.lean` | 228 | check | `UpdV`; `ownBase`, `ownAt`, `ownGhost` and their rules; `fits_ownAt`, `not_fits_ownAt` |
| `In.lean` | 241 | check | `GProd`, `GhostIn` and its three instances; `ownIn`, `ownGhostIn` |
| `Names.lean` | 101 | check | `GName`; the lemmas on finite maps that both kinds of names use |
| `Named.lean` | 75 | check | `GNamed`, `own`, `own_alloc`, `own_update` |
| `Base.lean` | 225 | check | `BaseIn` and its three instances; `ownBaseIn`; `ownBase_pair`; `BNamed`, `ownBaseNamed`, `ownBaseNamed_alloc` |
| `Labels.lean` | 168 | check | `Over`, `LabelAt`, `Label`, `dec`, `Stratified`, `Storable`, `decAt`, `NoLabels`, `noLabelDec`, `LabelGS` |

### `Model/Knowledge/` (4 files)

| File | Lines | Mark | Note |
|---|---|---|---|
| `Tower.lean` | 78 | check | `GF` for `U`; it no longer reaches `Model/Inv/` |
| the other 3 | | unchanged | |

### `Model/Order/`, `Model/Logic/` (5 files): unchanged.

### The end of Phase 1

    lake build NoStepIndex.Model.Tower.Floor NoStepIndex.Model.Tower.RankLe \
      NoStepIndex.Model.Tower.FitsFix NoStepIndex.Model.Ghost.Base NoStepIndex.Model.Ghost.Named \
      NoStepIndex.Model.Ghost.Labels NoStepIndex.Model.Knowledge.Tower

## 4. Phase 2: the libraries of the model

### `Model/InvTower/` (new directory, 5 files)

| File | Lines | Mark | Content |
|---|---|---|---|
| `Cell.lean` | 128 | moved | from `Model/Algebra/Cell.lean`, text unchanged; `Model/Algebra/` is removed. The check does not move it: do it here and change the import in `Registry.lean` |
| `Registry.lean` | 468 | check | `RegF`, `InvIn` and its three instances, `tagAt`, `disAt`, `World.tagPoint`, `instRegistry`, `tag_mk`, `tag_agree_mk`, `fits_tagAt`, `initW`, `fupd_soundness` |
| `Cut.lean` | 231 | check | `fits_tag`, `fits_inv`, `fits_wsat`, `fits_fupd`, `MaskBelow`, `HasRank.fupd` |
| `Invariants.lean` | 425 | check | `nspace`, `invP`, `invU` and their rules; the level section under `[LabelGS I B GF U]` |
| `WorldOrder.lean` | 97 | check | |

The check also has `Model/InvTower/Test.lean`. It is not a file of the library: it becomes the
example `Examples/Model/Ghost/Worlds.lean` (Phase 4).

### `Model/Saved/` (new directory, 1 file)

| File | Lines | Mark | Content |
|---|---|---|---|
| `Saved.lean` | 230 | check | `SavedF`, `saved`, `savedProp`, `SavedPredF`, `savedFam`, `savedPred`, with allocation, agreement, `fits_`, `HasRank` |

The last section of the check's file (`SelfU`, `selfD`, `exists_savedProp_self`,
`not_fits_selfD`) is an example. Move it to `Examples/Model/Ghost/SavedSelf.lean` (Phase 4).
Add the corollary of allocation for a proposition with a rank found by instance search,
`savedProp_alloc_native [HasRank P r] : ⊢ |==> ∃ γ, savedProp D r γ P`, from
`storable_of_fits HasRank.fits`.

### `Model/Labels/` (3 files → 2)

| File | Lines | Mark | Note |
|---|---|---|---|
| `Block.lean` | 272 | check | `SubBlock I B GF U V`, `Block I B GF U` |
| `Signature.lean` | 293 | check | |
| `Saved.lean` | 245 | deleted | replaced by `Model/Saved/Saved.lean` |

### `Model/Heap/` (3 files)

| File | Lines | Mark | Note |
|---|---|---|---|
| `HeapTower.lean` | 307 | check | rewritten: `HeapIn Loc Val B` and its three instances; `instHeapG` for any such `B` and any `GF`; `ownG` is gone (`ownBaseIn`); the initial resources `ownBaseIn_heapInit` for any base, and `heapInit`, `ownBase_heapInit`, `exists_heap_init`, `exists_heap_init_one` at a product |
| `Heap.lean`, `HeapCam.lean` | | unchanged | |

### `Model/Tokens/` (4 files)

| File | Lines | Mark | Note |
|---|---|---|---|
| `TokensTower.lean` | 257 | check | rewritten: `TokenIn H B` for `RegCamIn H G`; `instTokenG`, `instTicketG` for any such `B` |
| `InvFam.lean` | 340 | script | |
| `RegCam.lean`, `Tokens.lean` | | unchanged | |

### The other directories of the model

| File | Lines | Mark |
|---|---|---|
| `Model/Contracts/DescentTower.lean` | 256 | script |
| `Model/Regimes/BIMeasure.lean` | 63 | script |
| the other files of `Model/Contracts/` (3), `Model/Regimes/` (5), `Model/Inv/` (7), `Model/Scoped/` (1) | | unchanged |

### The end of Phase 2

    lake build NoStepIndex.Model.InvTower.WorldOrder NoStepIndex.Model.Saved.Saved \
      NoStepIndex.Model.Labels.Signature NoStepIndex.Model.Tokens.InvFam \
      NoStepIndex.Model.Contracts.DescentTower NoStepIndex.Model.Regimes.BIMeasure \
      NoStepIndex.Model.Scoped.Instance

## 5. Phase 3: the program logic and HeapLang

| File | Lines | Mark | Note |
|---|---|---|---|
| `ProgramLogic/Level/WeakestPre.lean` | 310 | script | the class is `ProgramRank I B GF State Val s` |
| `ProgramLogic/Level/Compose.lean` | 145 | script | |
| `ProgramLogic/Level/Adequacy.lean` | 216 | script | `ownBase b` for `ownM (World.base b)` |
| `ProgramLogic/Level/Level.lean` | 215 | script | `[LabelGS I B GF U]` for `[InvGS I B U]` |
| `ProgramLogic/Knowledge/ClaimsTower.lean` | 130 | script | |
| `ProgramLogic/Knowledge/LicenceTower.lean` | 61 | script | |
| `ProgramLogic/Stored/Judgment.lean` | 193 | script | |
| `ProgramLogic/Tokens/Table.lean` | 62 | script | |
| `HeapLang/Adequacy.lean` | 98 | check | script, then by hand: the theorems with no labels are in a section of their own under `[InvIn GF NoLabels]` |
| `HeapLang/TokensAdequacy.lean` | 95 | check | as above; `[TokenIn H G]`, `BaseIn.inj`, `ownBase_heapInit_tokFree` |
| `ProgramLogic/Coinduction/` (3), `ProgramLogic/Judgment/` (14), `ProgramLogic/Scoped/` (1), the other 3 files of `ProgramLogic/Knowledge/`, the other 8 files of `HeapLang/` | | unchanged | |

The end of Phase 3:

    lake build NoStepIndex.ProgramLogic.Level.Level NoStepIndex.ProgramLogic.Stored.Judgment \
      NoStepIndex.ProgramLogic.Knowledge.ClaimsTower \
      NoStepIndex.ProgramLogic.Knowledge.LicenceTower NoStepIndex.ProgramLogic.Tokens.Table \
      NoStepIndex.ProgramLogic.Scoped.Instance NoStepIndex.HeapLang.TokensAdequacy

and every other module of `ProgramLogic/` and `HeapLang/`. At this point every file outside
`Examples/` compiles. This was checked: the overlay compiles all of them (the proposal, §8).

### 5.1 The rules of the port script

`docs/ghost-state-check/tools/port.py` applies the rules below to a file. They are the whole of
the mechanical port, and they are what to do by hand in a file the script does not know.

| Present text | Becomes |
|---|---|
| `{U : Type … → Type …}` in a `variable` or a binder, in a file that uses invariants | `{GF : Type … → Type …} [∀ X, UCMRA (GF X)] {U : Type … → Type …} [InvIn GF U]` |
| the same, in a file that uses labels and no invariant | `{GF : …} [∀ X, UCMRA (GF X)] {U : …}` |
| the same, in a file that uses the tower only | `{GF : …} [∀ X, UCMRA (GF X)]` |
| `(U : Type → Type)` in an abbreviation of an example | `(GF : Type → Type) [∀ X, UCMRA (GF X)]`, and `GF` where the abbreviation is applied |
| `IProp I B U`, `World I B U`, `ProgramRank I B U` | `IProp I B GF`, `World I B GF`, `ProgramRank I B GF` |
| `Carrier B U`, `Hlt B U` | `Carrier B GF`, `Hlt B GF` |
| `LabelAt B U`, `Label I B U` | `LabelAt B GF U`, `Label I B GF U` |
| `SubBlock I B U V`, `Block I B U` | `SubBlock I B GF U V`, `Block I B GF U` |
| `InvGS I B U`, `InvGS.interp` | `LabelGS I B GF U`, `LabelGS.interp` |
| a concrete signature `X` in the place of `U` above | `Over X RegF` in the place of `GF`, and `X` where `U` stays |
| `(U := U)` | `(GF := GF)` |
| `(U := X)` for a concrete `X` | `(GF := Over X RegF) (U := X)`; only `(GF := Over X RegF)` when the function has no `U` |
| `ownM (World.base b)` | `ownBase b` |
| `ownG g`, `RegCamIn`, `RegCamIn.inj` | `ownBaseIn g`, `TokenIn`, `BaseIn.inj` |
| `ownM_heapInit`, `ownM_heapInit_tokFree` | `ownBase_heapInit`, `ownBase_heapInit_tokFree` |
| `World.cell r i (Cell.tag c)` | `World.tagPoint r i c` |
| `tagAt_holds_cell`, `eq_of_tagAt_holds_cell` | `tagAt_holds_point`, `eq_of_tagAt_holds_point` |
| `noLabelDec` where a closed development applies adequacy | `noLabelDec (GF := Over NoLabels RegF)` |
| the imports of the five files that left `Model/Tower/` | their new paths |

### 5.2 What the script does not do

These are the edits by hand that the check met. Each is small.

1. **A closed theorem must choose its world.** A theorem that applies adequacy does not
   mention `GF`, so Lean reports a stuck instance (`InvIn ?GF U`). Give the world where the
   decoder or the adequacy theorem is named: `(GF := Over NoLabels RegF)`, or
   `(GF := Over X RegF) (U := X)` for a signature `X`.
2. **Give `U` with `GF` at a constant signature.** For `X := fun _ => K`, Lean cannot find `U`
   from `U (Carrier …) = K`, and the search ends in a timeout of `isDefEq`. Writing
   `(GF := Over X RegF) (U := X)` fixes it (`Examples/ProgramLogic/Knowledge/StoredTask.lean`
   was the case met).
3. **Two signatures in one section.** A section with `[InvIn GF U]` cannot also state a theorem
   at `NoLabels`: `U` is an out-parameter, and the first instance wins. Put the theorems at a
   concrete signature in a section of their own (`HeapLang/Adequacy.lean` in the check).
4. **A cell used directly.** `World.cell r i x` for an `x` that is not a tag has no counterpart
   by name. Write `World.point r (GhostIn.inj (F := Over U RegF) (RegF.single i x))`, and
   `ownIn (F := Over U RegF) r (RegF.single i x)` for its ownership. `World.cell_valid_iff`
   becomes `World.point_valid_iff` with `GhostIn.valid_inj_iff` and `RegF.single_valid_iff`.
5. **`•` between elements whose types have metavariables** is ambiguous with scalar
   multiplication of core Lean. Ascribe both operands, or rewrite with `World.op_snd`.
6. **`iexact` does not unfold `tagAt`, `disAt`, `savedFam`.** Use `unfold` first.

### 5.3 The names that go away

`docs/ghost-state-check/removed.txt` lists the 86 declarations of the replaced files that the
check does not declare under their name, with the files that use them. 24 have a user outside
the replaced files. The ones a port meets:

| Present name | Replaced by |
|---|---|
| `World.cell r i x`, `World.ofRegs` | `World.point r a`, `World.ghost f`; for a cell of the registry, `World.point r (GhostIn.inj (RegF.single i x))`, and `World.tagPoint r i c` for a tag |
| `World.cell_valid_iff`, `World.cell_inc_iff`, `World.cell_op` | `World.point_valid_iff`, `World.ord_iff` with `World.point_snd_self`, `World.point_op`; then `GhostIn.valid_inj_iff`, `GhostIn.ord_of_inj_ord`, `RegF.single_valid_iff`, `RegF.single_op` |
| `livesBelow_cell`, `not_fits_ownM_cell`, `HasRank.ownM_cell` | `livesBelow_point`, `not_fits_ownAt`, `HasRank.ownAt` |
| `enW`, `pendW` and their lemmas | the families `enF`, `pendF` under `World.ghostIn` |
| `tagAt_holds_cell`, `eq_of_tagAt_holds_cell` | `tagAt_holds_point`, `eq_of_tagAt_holds_point` |
| `tag_def`, `ownE_def`, `ownD_def`, `pend_def` | `tag_mk`, and `rfl` for the others; add them back if a proof wants the name |
| `InvGS`, `InvGS.interp` | `LabelGS`, `LabelGS.interp` |
| `ownG`, `ownG_op`, `ownG_valid`, `ownG_update`, `ownG_unit`, `fits_ownG` | `ownBaseIn` and its rules |
| `RegCamIn`, `RegCamIn.inj`, `ownG_inj_op`, `ownG_inj_valid`, `ownG_inj_update` | `TokenIn`, `BaseIn.inj`, the rules of `ownBaseIn` |
| `ownM_frags`, `ownM_heapInit`, `ownM_heapInit_tokFree` | `ownBaseIn_frags`, `ownBase_heapInit`, `ownBase_heapInit_tokFree` |
| `SavedPropU`, `SavedPredU`, `SavedDec`, `SavedPredDec`, `SavedU`, `savedPropBlock`, `savedPredBlock`, `savedProp_rank`, `savedPred_rank` | nothing: saved propositions have no signature and no invariant name (the proposal, §5) |

## 6. Phase 4: the examples

74 files. 15 do not mention the world and are unchanged. The port script changes the other 59:
38 compile after it, 6 do not, and 15 import one of the 6 and were not compiled.
`docs/ghost-state-check/status.txt` has the state of every file.

| Directory | Files | Unchanged | Script | Hand or rewrite | Not compiled yet |
|---|---|---|---|---|---|
| `Examples/Model/Basics/` | 2 | 2 | | | |
| `Examples/Model/Contracts/` | 7 | 7 | | | |
| `Examples/Model/Knowledge/` | 2 | | 1 | `MeasuredUpdate` | |
| `Examples/Model/Labels/` | 5 | 2 | | `Lookup`; `Saved` (rewrite) | `LabelSum` (rewrite) |
| `Examples/Model/Order/` | 1 | | 1 | | |
| `Examples/Model/Tokens/` | 1 | | 1 | | |
| `Examples/ProgramLogic/Basics/` | 4 | 1 | 2 | `Nested` | |
| `Examples/ProgramLogic/Compose/` | 4 | | 1 | | `TaskQueueLock`, `TaskQueueWithLock`, `TaskQueueWorlds` |
| `Examples/ProgramLogic/Contracts/` | 2 | | 1 | `ContinuationInvariant` | |
| `Examples/ProgramLogic/Kernel/` | 13 | 3 | 10 | | |
| `Examples/ProgramLogic/Knowledge/` | 5 | | 5 | | |
| `Examples/ProgramLogic/Labels/` | 2 | | 2 | | |
| `Examples/ProgramLogic/Library/` | 7 | | 7 | | |
| `Examples/ProgramLogic/Scoped/` | 1 | | 1 | | |
| `Examples/ProgramLogic/Static/` | 6 | | 4 | | `LockHandle`, `TaskQueueLockStatic` |
| `Examples/ProgramLogic/Stored/` | 2 | | 2 | | |
| `Examples/ProgramLogic/Tokens/` | 10 | | | `ClosuresSpec` (rewrite of its saved part) | the other 9 |

What stops each of the six:

| File | First error | What to do |
|---|---|---|
| `Examples/Model/Labels/Lookup.lean` | `World.cell_valid_iff` | §5.2, point 4; six files wait for it, so do it first |
| `Examples/ProgramLogic/Tokens/ClosuresSpec.lean` | `[LabelIn (SavedPredU Val) U]` | §6.2; nine files wait for it |
| `Examples/Model/Labels/Saved.lean` | the present saved library | §6.2 |
| `Examples/ProgramLogic/Basics/Nested.lean` | `World.cell (ofNat n) 0 Cell.en` | §5.2, point 4 |
| `Examples/Model/Knowledge/MeasuredUpdate.lean` | a `rw` that names the present shape of the base | read the proof; the statement is unchanged |
| `Examples/ProgramLogic/Contracts/ContinuationInvariant.lean` | an instance not found where adequacy is applied | §5.2, point 1 |

### 6.1 The order

1. Run the port script on `Examples/` (`tools/port.py <package> <out> --examples`) and take
   its output for the 59 files.
2. Finish the files marked hand, from the roots: a file that others import first. The check
   lists the first error of each (`docs/ghost-state-check/status.txt`).
3. Rewrite the examples of saved propositions (§6.2).
4. Add the new examples (§6.3).
5. `lake build`: no error, no warning.
6. Generalize the base of the examples that are libraries (§6.4), and build again.

### 6.2 The examples of saved propositions

The library changed its interface (the proposal, §5), so these are written again and not
ported.

| File | Lines | What to do |
|---|---|---|
| `Examples/Model/Labels/Saved.lean` | 412 | Rewrite as `Examples/Model/Ghost/Saved.lean` on `savedProp D r γ P` and `savedPred D r γ Φ`. Keep what it shows: allocation, exact agreement, a saved proposition stored in ghost state of a higher rank, a saved proposition that cannot be stored at its own rank. Its uses of `ownG` become `ownBaseIn`. |
| `Examples/Model/Labels/LabelSum.lean` | 228 | It shows two libraries stated against one ambient signature, at one decoder. Saved propositions no longer have a signature, so replace that half by a small signature with an open block defined in the file. Keep the lookup half. Add the statement that a saved proposition can hold a lookup name (`storable_name`). |
| `Examples/ProgramLogic/Tokens/ClosuresSpec.lean`, `SavedFn.lean`, `Submit.lean`, `TokenQueueSaved.lean` | | They use saved predicates named by an invariant name `k`. The name becomes a rank and a ghost name. The hypotheses `[LabelIn (SavedPredU Val) U]` and `[SavedPredDec …]` become `[GhostIn (GNamed (Over U (SavedPredF Val))) GF]`. Allocation is a basic update: lift it with `bupd_fupd`. |
| `Examples/ProgramLogic/Compose/TaskQueueLock.lean`, `TaskQueueWorlds.lean`, `Examples/ProgramLogic/Static/LockStatic.lean` | | They mention the saved library (`SavedDec`, `SavedU`). Follow the change above. |

### 6.3 New examples

| File | Content |
|---|---|
| `Examples/Model/Ghost/Worlds.lean` | From the check's `Model/InvTower/Test.lean`: a world with two components; both are found by instance search; an invariant allocated, opened and closed in it; a saved proposition of rank 0 held by ghost state of rank 1; the present world is `Over U RegF` by `rfl`. Add a world with three components. |
| `Examples/Model/Ghost/SavedSelf.lean` | From the last section of the check's `Model/Saved/Saved.lean`: a saved proposition whose name means a proposition about the cell that saves it, and that this proposition does not fit at its rank. |
| `Examples/Model/Ghost/BaseNames.lean` | First-order named ghost state: a base with two components; `ownBaseNamed_alloc`, an update, and the rank `Rank.zero`. A token-like algebra (an exclusive element) is enough. |

### 6.4 The examples that are libraries ask for their components of the base

The examples that other examples use as libraries fix their base today, for instance
`QBase := HeapCam Loc (Option Val) × RegCam Val` in
`Examples/ProgramLogic/Library/TaskQueueCode.lean`. After step 5 of §6.1 they ask for their
ghost state by a class (`[InvIn GF U]`) and still fix their base. Make the base a variable in
them as well:

    variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]

and let the closed developments that end in adequacy fix the base. The abbreviations of
propositions (`QProp`, `FProp`, `KProp`, …) take the base as an argument. This step was not
checked in Lean. If a file resists (instance search, or the time of elaboration), leave that
file at a fixed base, say so in the report, and go on.

## 7. Phase 5: the scripts of the gate

| File | Change |
|---|---|
| `scripts/check-layers.py` | The table of the proposal (§2) replaces `TABLE` and the table in the header. `Model/Algebra` leaves; `Model/Ghost`, `Model/Saved`, `Model/InvTower` enter. `Model/Inv` is a library. Rule R5: a core directory of `Model/` imports only core directories; a core directory of `ProgramLogic/` may also import `Model/Inv` and `Model/InvTower`. `ONLY_IN` keeps its two edges, and `SELF_REFERENCE` its three directories: `Model/Saved` is not a library of self-reference. |
| `scripts/Axioms.lean` | Add the new main theorems: `own_alloc`, `ownIn_updV`, `not_fits_ownIn`, `ownBaseNamed_alloc`, `savedProp_alloc`, `savedProp_agree`, `savedPred_agree`, `dec_native`, `instRegistry`, `fupd_soundness`, `fits_fupd`, `instHeapG`, `instTokenG`. Rename the ones that moved. |
| `scripts/LintAll.lean` | Its list of intended findings names declarations; check each still exists, and that no new finding appears. |
| `scripts/check-citations.py`, `scripts/AllNames.lean`, `scripts/check-guide.py`, `scripts/check-all.sh` | No change expected. The header of `check-all.sh` describes the checks; keep it true. |

The end of Phase 5: checks 1, 2, 5 and 6 of the gate pass. Checks 3 and 4 wait for the
documents.

## 8. Phase 6: the documents

The gate reads three documents: `no-step-index/README.md` (1741 lines),
`docs/consistent-knowledge.md` (411) and `docs/no-step-index-review-guide.md` (711). Every name
they cite must exist, and the guide must list every file once with its number of lines.

| Document | What changes |
|---|---|
| `no-step-index/README.md` | "The theory in two parts" and "The core and the libraries": the core of the model is the tower and the ghost state; invariants are a library. "The tower": the world over `GF`. "Labels and decoders": a layer of the core, with `Storable`. A new section after it, "Ghost state": ownership, components, names, and the two halves of the world (the proposal, §3 and §4). "Saved propositions": the new library. "Names at run time: tokens, the heap, scopes": components of the base. "The parameters of `pwp`, and the layer that fixes two of them": `LabelGS`. "Layout": the new table. "For the port revision": what the redesign means for the port. Take the text from the theory (§3 to §8) and the proposal. |
| `docs/consistent-knowledge.md` | The note is about knowledge at a cut, which does not change. Update the names it cites, and the place where it says what a cut ranges over: the names of any ghost state, not only invariants. |
| `docs/no-step-index-review-guide.md` | The tables of `Model/Tower/`, `Model/Labels/`, `Model/Heap/`, `Model/Tokens/`, `Model/Algebra/` (removed); new tables for `Model/Ghost/`, `Model/Saved/`, `Model/InvTower/`, `Examples/Model/Ghost/`; "What is claimed" gets the claim that invariants are an application of higher-order ghost state, with `instRegistry` and `savedProp_agree`; "A reading order" and "The main theorems" follow. Run `scripts/check-guide.py --fix` for the numbers. |
| `docs/prototype-redesign-review-guide.md` | It describes the first redesign. Add one paragraph that points to this one. |

The theory, the proposal, this plan and the check are on the branch `agent/no-step-index-port`.
The handoff says how to take them into the branch of the work (§3 there).

The end of Phase 6: `scripts/check-all.sh` prints `all checks passed`.

## 9. Phase 7: the text of the files, and the report

The files of the check were written to settle the design. Before the work is done:

1. **Module comments.** Every ported file has a module comment that describes the present
   design in places: "the cell", "the registry of the world", "application labels" where the
   theory says "names", `Model/Tower/Decoder.lean`. Read each and make it true. The citations
   check finds dead names, and not wrong prose.
2. **Test sections.** The check cut the test sections at the end of `Model/Tower/Floor.lean`,
   `HasRank.lean` and `RankLe.lean`, which used cells. Restore them from the present files. A
   test on a cell becomes a test on `ownAt` or, if it needs the registry, moves to
   `Model/InvTower/Cut.lean`.
3. **Names in the text.** The theory calls an element of a signature a name, and a label is a
   proposition of lower rank or a name. The present comments say "application label" for a
   name. Use the terms of the theory in every comment that is touched.
4. **Unused hypotheses.** A `variable` line with `[InvIn GF U]` in a file where some theorems
   do not use it gives the warning for unused section variables. Narrow the `variable` lines or
   use `omit … in`. The gate has no warning.
5. **`sorry` and axioms.** There must be none. Report any `declaration uses 'sorry'` warning
   and any new `axiom` to the owner.
6. Run the gate. Write the report (the handoff says what it contains).

## 10. What is not in this plan

- The port of Lantana itself. This redesign is of the prototype.
- A registry of invariants built from named ghost state (`GNamed`), so that invariant names
  are allocated like ghost names. The theory lists it as possible and does not recommend it now
  (§14.3 there): world satisfaction needs the authority over the names that `pend` gives.
- A functor law for `GF`. The world needs none, and no library uses one.
