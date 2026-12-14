# Cleaning the prototype for review: handoff

You are taking over the cleanup of the prototype package `no-step-index/` (Lean 4, library
`NoStepIndex`). The investigation and the plan are done and the owner has decided; no part of
the cleanup is carried out. This page is where you start.

Paths of Lean files are relative to `no-step-index/NoStepIndex/`, and `scripts/` is
`no-step-index/scripts/`.

## The task

The owner wants the prototype ready for a review. In their words: keep "only the theory (the two
foundations, their combination, and the syntax layer) and minimal examples, in clear and clean
state"; "get rid of any legacy code that's no more relevant to our current design"; keep the
usability developments, "such as proof-carrying smart constructors".

The plan takes the package from 226 files and 65,368 lines to about 126 files and 25,200 lines,
and the README from 2,498 lines to about 200.

## The state

- **Branch** `agent/no-step-index-theory`, worktree `/work/wt/lantana-no-step-index-theory`. The
  code is that of `8a4f3bca`; the commits after it touch only `docs/cleanup/`. Nothing is pushed.
- **The owner's decisions (2026-12-14): all seventeen of the plan's §9 as recommended.** The
  recommendations are your instructions. The column "If you decide otherwise" is not to be done.
- **The gate is green** at the head, run on 2026-12-14 with `no-step-index/scripts/check-all.sh`:

  | Step | Output at the baseline |
  |---|---|
  | 1. build | `Build completed successfully (481 jobs).`, no warning |
  | 2. layering | `layering: ok` |
  | 3. citations | 93 not found in comments (intended), 0 in the four documents |
  | 4. review guide | `226 files, 65368 lines; ok` |
  | 5. lint | 5 findings of `unusedArguments`, the ones listed in `scripts/LintAll.lean` |
  | 6. axioms | none declared; 97 closed theorems and 54 main theorems on `propext`, `Classical.choice`, `Quot.sound` only |

  Steps 5 and 6 only print and cannot fail the gate: read their output.

If the owner gives you another worktree, branch from this branch and not from `main`:
`/work/bin/wt-new lantana <name> agent/no-step-index-theory`. The first build there is a full
build of the package.

## What to read, in this order

1. `/work/AGENT-ENV.md`: the rules of the container (building, git, resources).
2. `docs/two-foundations.md` §1 to §6: what the theory is. Every verdict of the plan is against
   this document.
3. [`no-step-index-cleanup-plan.md`](no-step-index-cleanup-plan.md): §2 the criterion, §5 what
   stays beyond the bare theory, §6 the target layout, §8 the order of work, §10 the checks,
   §11 the risks.
4. [`no-step-index-cleanup-inventory.md`](no-step-index-cleanup-inventory.md): every file with
   its verdict and the declarations to drop or move. You work from it file by file.
5. [`readings/`](readings/README.md): the ten readings behind the inventory, for the detail of
   an entry. The plan holds where a reading differs.

## Where to start

Follow the phases of the plan's §8. The first steps:

1. **Phase 0.** Give `8a4f3bca` a local name. Save the output of the gate and of
   `docs/cleanup/tools/survey.sh <dir>` outside the repository; they are the "before" of the
   final report.
2. **Phase 1, the examples.** Cut the two imports that hold dropped examples
   (`Examples/ProgramLogic/Library/TaskQueueKnown.lean` imports `TaskQueueClient`;
   `Examples/ProgramLogic/Modules/QueueLink.lean` imports `BatchProvider` and `RelayPair`),
   then delete the 67 files of `tools/drop-examples.txt`.
3. **Phase 2, the legacy theory.** Nine kept modules import a module that goes (the inventory's
   §6). Cut these in the order (a) to (f) of the plan's §8, then delete the 31 files of
   `tools/drop-theory.txt`. `tools/kept-set.py` prints the imports still to cut.

Phases 1 and 2 remove 98 files and about 36,000 lines with few proof changes. Phases 3 and 4
(trimming the kept files, merging and renaming) are where care is needed.

## What a deletion touches

Four things list the files or the declarations of the package, and the gate checks each:

- `no-step-index/NoStepIndex.lean` imports every file (226 imports). The build fails on a
  missing module.
- `scripts/check-layers.py` has the table of the directories (`TABLE`) and the listed examples
  (`LISTED`, `FOUNDATIONS`).
- `docs/no-step-index-review-guide.md` has one row per file with its number of lines. Delete the
  rows of deleted files; `scripts/check-guide.py --fix` rewrites the numbers.
- `no-step-index/README.md`, `docs/consistent-knowledge.md`, `docs/two-foundations.md` and the
  review guide cite declarations by name (`scripts/check-all.sh:41`). The README cites many that
  go, and it is rewritten only in phase 6. The plan (§11) relaxes this one step during phases 1
  to 5 and restores it in phase 6; say so in the commit that relaxes it.

## Rules that are easy to break

- **A removal is confirmed by a search of the sources and by the build, never by the survey
  alone.** The survey does not see anonymous `example` blocks (198), `rfl` lemmas that `simp`
  uses, or instances reached only by instance search. If a removal breaks a proof, the
  declaration stays.
- **Families stay whole** (the plan's §2): the `HasRank` instances, the `_pred` and `moves_`
  lemmas, the `Reshape` instances, the heap laws, the proof-mode instances.
- **Go by name, not by line.** The line numbers of the inventory are those of `8a4f3bca` and
  drift with the first edit of a file.
- **Rerun the survey after phases 2, 3 and 5.** A declaration whose last user went is dropped in
  the same pass.
- **The 53 main theorems keep their statements** (`scripts/Axioms.lean:43`, without
  `instTokenG`), and no stated limit loses its test.
- **The restatements of phase 2 have fallbacks** (the plan's §11). Take the fallback when a
  restatement is not short.
- **Merge before you drop.** The reasons for the proof-carrying codes and the statements of
  ghost state are written only in records that phase 6 drops; they move into
  `docs/two-foundations.md` first (the plan's §5 and §7).
- **Text is in the present tense.** No "now", "new", "no longer", "previously", "was added",
  "replaces", "redesign" in docstrings and documents. Comments cite `docs/two-foundations.md`
  or `docs/consistent-knowledge.md`, not the notes.
- **No `sorry` and no `axiom`** at any commit. Report any to the owner.
- **The rules of the container hold** (`/work/AGENT-ENV.md`): commit on the branch freely, never
  push and never merge into `main`; one lake build per tree at a time, `LEAN_NUM_THREADS=8`; no
  change to `lakefile.toml`, `lean-toolchain` or `lake-manifest.json`. Leave alone the main
  library (`Lantana/`) with its 19 documents, the branch `agent/no-step-index-port` and other
  worktrees.
- **Splitting the work.** The plan's §8 names what can run in parallel. Claude Code uses its
  prover lanes (commit first, a different lane per task, merge one at a time); Codex works the
  phases in sequence, alone.

## Tools

In `docs/cleanup/tools/`, all on a built tree:

| Tool | What it does | At the baseline |
|---|---|---|
| `survey.sh <dir>` | runs the three surveys below into `<dir>` and prints their summaries | — |
| `graph.py` | the import graph, per module | 226 modules, 65,368 lines |
| `Usage.lean` | which declaration is used by how many others | 5,340 declarations; 2,534 of the theory, 594 of them with no user |
| `mentions.py` | the declarations with no user, searched in the sources | 434 of the theory with no mention |
| `kept-set.py` | the kept set against the graph: sizes, imports to cut | 11 kept modules import a module that goes |
| `drop-examples.txt`, `drop-theory.txt` | the files that go, as paths from the repository root | 67 and 31 files |
| `naming-lint.sh` | the repository's naming lint (`docs/naming.md`) on the package | 83 findings, about 12 in the kept theory |

## At the end

The plan's §10 says what the final report holds: the gate with all six steps able to fail, the
closed theorems before and after, and every theory declaration that nothing uses with its reason
for staying. The last commit removes `docs/cleanup/`.

The four gaps at the end of the plan's §5 are not part of the cleanup. Leave them, and name them
in the final report.
