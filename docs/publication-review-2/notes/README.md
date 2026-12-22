# Notes of the delegated readers

Six parts of the package (19,833 of its 37,107 lines) were read line by line by delegated readers,
one part each, under the brief in [`BRIEF.md`](BRIEF.md). These are their notes as they wrote
them. The report is the seven chapters one directory up, and the notes are the material behind
chapters 4 (`ProofMode/`), 5 (tactics, notation, printing, `HeapLang/Lib/`) and 6 (`Examples/`,
`Tests/`).

| Note | What was read | Files | Lines | Used in |
|---|---|---:|---:|---|
| [`examples.md`](examples.md) | `Examples/` | 19 | 2,728 | chapter 6, §6.1 |
| [`metaprogramming.md`](metaprogramming.md) | `ProofMode/`; `HeapLang/TacticLemmas.lean`, `Tactics.lean`, `Sig/Notation.lean`, `Sig/Printing.lean` | 9 | 3,736 | chapter 4, §4.3; chapter 5, §5.3 |
| [`heaplang-lib.md`](heaplang-lib.md) | `HeapLang/Lib/` | 19 | 2,964 | chapter 5, §5.4 |
| [`tests-model.md`](tests-model.md) | `Tests/Model/` | 19 | 2,533 | chapter 6, §6.3 (E3, E13 to E16) |
| [`tests-interface.md`](tests-interface.md) | `Tests/Interface/`, `Tests/HeapLang/` | 14 | 4,446 | chapter 6, §6.3 (E17 to E19) |
| [`tests-programlogic.md`](tests-programlogic.md) | `Tests/ProgramLogic/` | 26 | 3,426 | chapter 6, §6.3 (E20 to E23) |

Each note has one section per source file (an inventory of the declarations with a verdict, then
findings), findings that span files, answers to the questions of the brief, a judgment of the
part, and a list of predictions to check with Lean.

How to read them:

- **The readers ran no Lean, no build and no git command** (the brief forbids it). What a note
  says about Lean's behaviour is a prediction. The predictions that a finding of a chapter rests
  on were run, and the chapter says so at the finding ("checked", "check C…"; the files are in
  [`../checks/`](../checks/)). The other items of the lists "To verify with Lean" are proposed
  edits; they were not run.
- **Where a note and a chapter differ, the chapter is right.** Every finding that a chapter takes
  from a note was read again at the cited lines, and the numbers a chapter gives were counted
  again or are marked "the reader's count".
- **The numbering inside a note is the note's own** (X1, C1, V1, F3 and so on). It is not the
  numbering of the report.
- **The verdict words of a note are the reader's.** The verdict on a declaration in
  [`../declarations/`](../declarations/) is the report's.
- No reader read `docs/publication-review/` or commit `69133aaa`. The reader of
  `Tests/ProgramLogic/` consulted `docs/no-step-index-interface.md`, a design record of the
  package, for the history of that directory (three citations in its note). No chapter rests on
  that document.
