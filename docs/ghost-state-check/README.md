# The Lean check of the redesign on general ghost state

These are the Lean files behind `docs/stratified-higher-order-ghost-state.md` (the theory) and
`docs/ghost-state-redesign-proposal.md` (the redesign of the package on it). They are a check
of a design, not a part of any package: no lake target builds them.

They are written against the package `no-step-index/` of the branch
`agent/no-step-index-theory` at commit `374ca94`. A file of `NoStepIndex/` here replaces the
file of the same path in that package, or is new.

    git archive -o <dir>/p.tar 374ca94 no-step-index
    tar -xf <dir>/p.tar -C <dir>
    docs/ghost-state-check/check.sh <dir>/no-step-index <output directory>

Run `check.sh` from the root of this repository, so that `lake env` gives the Iris package. It
ends with `check: ok`. It was run from scratch on 2026-12-12: 149 modules compile, with no
error, no warning and no `sorry`.

## What is here

| Path | What it is |
|---|---|
| `NoStepIndex/` | the overlay: 26 files written or finished by hand |
| `tools/port.py` | the mechanical port of a file of the package (`docs/ghost-state-redesign-plan.md`, §5.1); it produces 11 library files and 59 examples |
| `tools/build.py` | compiles modules from an overlay over a package, with what they import, and only what changed |
| `check.sh` | makes the whole overlay (the output of `port.py`, then `NoStepIndex/` on top) and compiles `modules.txt` |
| `drop.txt` | the 6 modules of the package that the redesign removes |
| `modules.txt` | the 149 modules that compile |
| `status.txt` | every module of the redesigned package (170): where its text comes from (`overlay`, `script`, `package`) and its state (compiled, failed with its first error, blocked behind a failed one) |
| `removed.txt` | the declarations of the replaced files that the check does not declare under their name, with their users |

## The overlay

| File | Origin |
|---|---|
| `Model/Tower/World.lean`, `IProp.lean`, `Fits.lean`, `FitsFix.lean`, `Floor.lean`, `HasRank.lean`, `RankLe.lean` | ported from the package to any constructor `GF` |
| `Model/Ghost/Own.lean`, `In.lean`, `Names.lean`, `Named.lean`, `Base.lean` | new |
| `Model/Ghost/Labels.lean` | new; it takes over `Model/Tower/Decoder.lean` and the class `InvGS` of `Model/Tower/Invariants.lean`, as `LabelGS` |
| `Model/Knowledge/Tower.lean`, `Model/Labels/Block.lean`, `Model/Labels/Signature.lean` | ported by renaming |
| `Model/Saved/Saved.lean` | new; it replaces `Model/Labels/Saved.lean` |
| `Model/InvTower/Registry.lean` | rewritten from `Model/Tower/Registry.lean` |
| `Model/InvTower/Cut.lean`, `Invariants.lean`, `WorldOrder.lean` | ported from `Model/Tower/` |
| `Model/InvTower/Test.lean` | new: a world with two components; it becomes an example |
| `Model/Heap/HeapTower.lean`, `Model/Tokens/TokensTower.lean` | rewritten on components of the base |
| `HeapLang/Adequacy.lean`, `HeapLang/TokensAdequacy.lean` | ported by the script, then edited by hand |

## What compiles

| Part | Modules | Compile |
|---|---|---|
| Outside the examples | 96 | 96 |
| Examples that do not mention the world | 15 | 15 |
| Examples ported by the script | 59 | 38 |

Six examples do not compile after the script, and fifteen import one of those. `status.txt`
names them, and the plan says what each needs (§6 there).

## What is not finished in these files

The comments of the ported files were not all revised: they still speak of the cell and of the
registry of the world in places. The sections of tests of `Model/Tower/HasRank.lean`,
`RankLe.lean` and `Floor.lean` were cut, since they used a cell. `Model/Algebra/Cell.lean` is
not moved: `Model/InvTower/Registry.lean` imports it where it is. The plan lists these (Phase 2
and Phase 7 there).

## The fast loop for one file

    python3 docs/ghost-state-check/tools/build.py <overlay> <package> <output> -j 3 \
      --drop docs/ghost-state-check/drop.txt Model/Saved/Saved

compiles one module and what it imports, taking a file from `<overlay>` when it is there and
from `<package>` otherwise. `<overlay>` and `<package>` are directories that contain
`NoStepIndex/`. With `--all` it compiles every module.
