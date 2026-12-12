# The Lean check of the general theory of ghost state

These are the Lean files behind `docs/stratified-higher-order-ghost-state.md`. They are a
check of a design, not a part of any package: no lake target builds them.

They are written against the package `no-step-index/` of the branch
`agent/no-step-index-theory` at commit `a847521`. A file here replaces the file of the same
path in that package, or is new. `order.txt` lists the 36 modules of the check in an order of
compilation: `new` is a file of this directory, `unchanged` a file of the package.

    git archive a847521 no-step-index | tar -x -C <dir>
    docs/ghost-state-check/check.sh <dir>/no-step-index <output directory>

Run `check.sh` from the root of this repository, so that `lake env` gives the Iris package.
It ends with `check: ok`. It was run against `a847521` and against `374ca94`, the tip of the
branch on 2026-12-12.

| File | Origin |
|---|---|
| `Model/Tower/World.lean`, `IProp.lean`, `Fits.lean`, `FitsFix.lean`, `Floor.lean`, `HasRank.lean`, `RankLe.lean` | ported from the package to any constructor `GF` |
| `Model/Ghost/Own.lean`, `In.lean`, `Named.lean`, `Labels.lean` | new; `Labels.lean` takes over `Model/Tower/Decoder.lean` |
| `Model/Knowledge/Tower.lean`, `Model/Labels/Block.lean`, `Model/Labels/Signature.lean` | ported by renaming |
| `Model/Saved/Saved.lean` | new |
| `Model/Inv/Tower/Registry.lean` | rewritten from `Model/Tower/Registry.lean` |
| `Model/Inv/Tower/Cut.lean` | ported from `Model/Tower/Cut.lean` |
| `Model/Inv/Tower/Test.lean` | new |

The comments of the ported files were not all revised, and the sections of tests of
`HasRank.lean`, `RankLe.lean` and `Floor.lean` were cut.
