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
