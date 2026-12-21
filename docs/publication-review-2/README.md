# Publication review of `no-step-index/` (second, independent review) — IN PROGRESS

**Status: not finished.** The work stopped at a usage limit. This page says what exists, what is
checked, and what is still owed. `docs/publication-review/` (the other agent's review) was not
read, nor commit `69133aaa`.

Reviewed tree: `agent/no-step-index-theory` at `db320d1b` (package at `5936b9ca`): 206 files,
37,107 lines.

## What exists

| File | State |
|---|---|
| [`01-theory.md`](01-theory.md) | written: the mathematical theory, findings T1–T11 |
| [`02-model.md`](02-model.md) | written: `Prelude/`, `Model/`, `IProp.lean`, file by file, findings M1–M12 |
| [`declarations/`](declarations/) | generated: one table per source file, one row per declaration (3,460 rows) with users, reach and a verdict; `gen.py`, `rules.py`, `declarations.tsv` |
| [`census/`](census/) | the reference census (scripts and outputs); `census/run.sh <repo> <scratch> <out>` reproduces it |
| [`checks/`](checks/) | Lean files that elaborate against the package: `Check1.lean`, `Check2.lean`, `Base.lean`, `Chain.lean` |
| [`wip/`](wip/) | raw notes: `lead-notes.md` (every file I read), `delegated/` (notes of the readers), the gate's output |

## What is still owed

- Chapters 3–7: `ProgramLogic/`; `Extensions/`, `Lib/`, `ProofMode/`; `HeapLang/`; `Examples/`,
  `Tests/`, `Limits/`; the codebase (structure, naming, packaging, licence, gate, documents). The
  material for chapters 3, 4 (except `ProofMode/`), 5 (core and `Sig/`), `Limits/` and 7 is in
  `wip/lead-notes.md`; the verdict rules for them are already in `declarations/rules.py`.
- The delegated reading is partial: `Examples/` is complete (`wip/delegated/examples.md`);
  `ProofMode/` and the HeapLang tactics, notation and printing, and `Tests/Model/`, were stopped
  part-way; `HeapLang/Lib/`, `Tests/Interface/`, `Tests/ProgramLogic/` and the gate's Python
  scripts are not done. In `declarations/` the rows of those areas carry default verdicts only.
- The front page: verdict, ranked findings, roadmap.

## The findings so far, in one paragraph each

- **No licence header (blocker).** None of the 206 Lean files has a copyright or licence header,
  although many are adapted from Iris-Lean and the repository's `NOTICE` says each such file
  carries one; `NOTICE` has no entry for paco and a stale path for the formula library.
- **T1.** The class of knowledges (`Lattice.Generated`) is not the extreme it is presented as: the
  deflationary chain gives the same rules, knows at least as much and, at a validity on three
  claims, strictly more (`checks/Chain.lean`).
- **T2.** The combination of the two foundations (`fits_known`) has no consumer on the user's
  side; `Sig` demands `PreservesFitsAll` of every signature and nothing uses it; 65 declarations of
  the critical path are reached only through that obligation.
- **T3.** Soundness does not rest on knowledge or the formula language: `pwp_adequacy_heap` is
  stated with 118 definitions, `Sig.triple_adequacy` with 291.
- **T4.** Total correctness is half in the library and half in a Lean file under `docs/`.
- **T6.** Two knowledge interfaces for programs; the coinduction rule is stated 17 times.
- **Use.** Of the 1,389 declarations of the critical path, the case studies and libraries rest on
  786 (57%); 166 are used by nothing and 197 by tests only (`census/out/`).
- **M1–M3.** Proof-mode instances, negative results and a 420-line file with no client
  (`Model/Ghost/Saved.lean`) are on the critical path.

## Checks run

- `scripts/check-all.sh`: exit 0, all nine steps pass (`wip/gate-output.txt`).
- **No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`, no disabled check.**
- The Lean files of `checks/` elaborate with no error.

## One thing changed outside this directory (in this worktree only)

The 16 files of `docs/publication-review/` are marked `skip-worktree` and removed from the working
copy, so that nobody working here reads them. Undo:
`git ls-files -z docs/publication-review | xargs -0 git update-index --no-skip-worktree && git checkout -- docs/publication-review`.
