# Review job — plan and progress (lead's own file; re-read after any context summary)

Task: fresh publication review of no-step-index/ on agent/no-step-index-theory (pinned db320d1b).
Worktree: /work/wt/lantana-publication-review-2 (branch agent/publication-review-2). Report goes to docs/publication-review-2/.
NEVER read docs/publication-review/ (removed from this worktree via skip-worktree; do not restore, do not git show it).
Do not push. Commit report at the end (commit only docs/publication-review-2/**; check `git status` shows nothing else).
Subagents (7, read-only, notes in tmp/review/*.md): heaplang-lib, examples, tests-interface, tests-model, tests-programlogic,
  metaprogramming, gate. Brief: tmp/review/BRIEF.md. Verify their findings against code before using.
Tools: census at tmp/census/census.tsv (+ mod.sh <Module.Suffix>); caveat: `example`s invisible to census.
Lean env works: from no-step-index/: `lake env lean <file>` (build cache valid; 464 jobs up to date).
My notes: tmp/review/core-notes.md (append per file).

## Reading order (lead) — mark done
[x] Model/Logic: Pred, BI, Own; Prelude/Iris
[x] Model/Order: Lattice, GPaco
[x] Model/Tower: Rank, World, Fits, HasRank, FitsFix
[x] Model/Ghost: Labels, In, Base, Named, Saved
[ ] Model/Inv: Bound, Cells, WSat (read) | FUpd, Fits, Invariants, Soundness, Limits, FUpdLe, Ordinals
[ ] Model/Knowledge: Knowledge, Cut, Measure, BIKnowledge; Model/Combined/KnownFits
[ ] Model/Formula: Syntax, Theory, Single, Sum, Code, Connectives, Binders, Invariants, Meaning, Updates
[ ] IProp; ProgramLogic/WeakestPre: Core, CallSpec, Step, WeakestPre, Call, TotalWeakestPre, Simulation, Fits, Adequacy, TotalAdequacy
[ ] ProgramLogic/Knowledge: Claims, TotalClaims, AtRank, Positions
[ ] ProgramLogic/Formula: WeakestPre, Calls, CallsAlone, TotalCalls
[ ] Extensions (11 files)
[ ] Lib (5), HeapLang core (Basic, Array, Laws, Total, Adequacy, HeapLang)
[ ] HeapLang/Sig: Basic, Invariants, Standard, Adequacy, Claims, Triple
[ ] Limits (11), Core.lean
[ ] Docs: two-foundations.md, consistent-knowledge.md, usage, review-guide, interface; README claims check
[ ] Lean checks of my own findings; run gate (scripts/check-all.sh) once
[ ] Integrate subagent notes (verify), write report files, commit

## 2026-12-21 15:55 UTC — after the 5-hour limit cut all 7 readers (user: run few subagents at a time, sequentially)
WIP committed: 8f1124c2 (docs/publication-review-2/{README.md,wip/,census/}); recopy notes into wip/ and commit after each area.
Reader queue (resume by SendMessage to the agent id; AT MOST 2 running; each appends to its notes file after every source file):
  round 1 (running since 15:55): examples a39efcb15364079bd ; metaprogramming a18964995089a81b8
  round 2: tests-model a2d7fb14bfa204945 ; heaplang-lib a95aa0340e2fec129 (no file yet)
  round 3: tests-interface a925b8bcf31150217 (no file yet) ; tests-programlogic ad1739600fc079125 (no file yet; scratch in tmp/review/scratch-tests-pl)
  round 4: gate a9bb1f8de1f4fc654 (no file yet)
Lead read so far additionally: Model/Inv (10), Model/Knowledge (4), Combined, Formula/{Syntax,Theory,Single,Sum,Code}. Census now has edges.tsv + who.sh <Name>.
