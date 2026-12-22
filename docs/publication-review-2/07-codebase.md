# 7. The codebase: packaging, structure, names, gate, documents

This chapter is about the package as an artifact: what a person who clones it, builds it, imports
it and reads its documents meets. The findings of chapters 1 to 6 are cited where they are the
evidence.

## 7.1 What is strong

- **The gate.** One script, nine steps, each of which can fail: the build with no warning; the
  layering by directory; every name, module and path cited in a comment or a document exists; the
  review guide lists every file with its length; Batteries' linters report exactly an expected
  list; no axiom beyond `propext`, `Classical.choice`, `Quot.sound` in 5,941 declarations, and the
  list of main theorems is the README's; a naming lint with an allow-list that gives a reason per
  entry; the statement base of the closing theorems. I ran it: exit 0. Few developments of this
  size check their own documents against the code.
- **No `sorry`, no axiom, no `native_decide`, no disabled check.**
- **One form for every file**: a module, public imports, a module docstring that names the main
  statements, one section; no line over 100 characters; checked.
- **The directories are the theory**: `Model/{Logic, Order, Tower, Ghost, Inv, Knowledge, Combined,
  Formula}` and `ProgramLogic/{WeakestPre, Knowledge, Formula}` are the parts of
  `docs/two-foundations.md`, and the separation of the two foundations is a checked rule.
- **The documents are accurate** against the code wherever I compared them, state the limits of
  the logic, and `docs/two-foundations.md` §6 lists what a reader will not find.
- **Provenance in the code**: a port names its upstream file and each declaration its upstream
  name; a copy is marked as a copy.

## 7.2 Findings

### B1 (blocker for publication). No file carries a licence header, and `NOTICE` says they do

0 of the 206 Lean files of the package contain a copyright or licence notice (the main development
`Lantana/` has one in 196 of 196). The repository's `NOTICE` says of the files derived from
Iris-Lean: "The header of each such file names the Iris-Lean file, reproduces its copyright notice
and authors, and states that it was modified." In this package that is false. The files concerned
say themselves what they follow: the five libraries of `Lib/`, the ports in `HeapLang/Lib/`, and
the copied blocks of `HeapLang/Tactics.lean`, `HeapLang/TacticLemmas.lean`,
`ProofMode/Cofix.lean`, `HeapLang/Sig/Notation.lean`. Iris-Lean is under Apache 2.0, whose
section 4 asks a derivative work to retain the notices and to state changes. Before any public
release: a header on every file, and on the derived files the upstream notice, authors and a
statement of modification.

### B2 (medium). `NOTICE` is stale in two places

- Its paragraph on CRIS locates the formula library at `NoStepIndex/ProgramLogic/Formula/`; the
  fragments, signatures and algebras are in `NoStepIndex/Model/Formula/`.
- `Model/Order/GPaco.lean` follows `gpacoN.v` of the Coq library paco (its docstring says so; the
  names `gpaco`, `gupaco`, `rclo`, `wcompatible` are paco's). `NOTICE` has an entry in that style
  for CRIS ("follows the pattern, no file copied") and none for paco.

### C1 (major). One library holds the theory, the tests, the limits and the case studies

`lakefile.toml` declares one `lean_lib`, `NoStepIndex`, and `NoStepIndex.lean` imports every
module. The usage guide tells a user to `import NoStepIndex`. That import brings 89 files of tests,
limits and examples (14,219 of 37,107 lines), with their global instances (E6: one of them chooses
an implementation of `TaskQueue` at the standard signature) and every test's fixtures. The library
proper has an umbrella, `Core.lean`; its name suggests the critical path, which it is not (it is
everything but tests, limits and examples), and it is the second file named `Core.lean`.

Separate lake libraries: the library (root `NoStepIndex`), the case studies, the limits, and the
tests under a test driver (`lake test`), so that a user's import is the library and nothing else.

`packagesDir = "../.lake/packages"` and the gate's steps 3, 4 and 8 read `../docs/`: the package
cannot be cloned, built or checked without the repository around it, and its four documents sit in
a directory with those of another development. For a publication the package and its documents
should stand alone.

### C2 (major). The critical path is larger than what the user's results rest on

The README defines the critical path as `Model/`, `ProgramLogic/` and `IProp.lean` — 59 files,
11,377 lines — and says "the interface rests on each of them". That holds of files. Of the 1,389
declarations of the path:

| Reached from | Declarations |
|---|---:|
| a case study or a verified library | 786 |
| the interface, the HeapLang instance or the proof mode only | 91 |
| `Lib/` or `Extensions/` only | 87 |
| `Limits/` only | 62 |
| tests only | 206 |
| nothing | 157 |

So 512 declarations of the path (37 %) are not reached from the user's side at all. Four files of
the path hold no declaration that a case study or a library reaches (chapter 3); 65 more
declarations are reached only through an obligation that nothing consumes (T2); the path holds a
library of saved propositions with no client (M3), negative results (M2), proof-mode instances
(M1), monotonicity lemmas for an extension (M5, P1). The review guide tells a reviewer that the
path is what must be read; a third of it is not what the results rest on.

Decide per item with the tables of `declarations/`, then make the claim checkable: the census of
this review (`census/`, 12 seconds on a built tree) can be a step of the gate — every declaration
of the path is reached from the interface, or is in a list of results stated for their own sake.

### C3 (medium). The directories depend on each other in ways the layout does not show

- `Limits/` imports three files of `Tests/`, and `Tests/` imports two files of `Limits/` (E12).
- `Tests/` imports five files of `Examples/` and pins their statements (E1).
- 27 of the 59 test files import another test file as a fixture; the most used,
  `Tests/ProgramLogic/Formula/World.lean`, has nine importers (E3).
- A Lean file lives in `docs/` (`docs/total-correctness-calls/TotalCalls.lean`, 721 lines),
  declares into `NoStepIndex.*`, and is a step of the gate (T4).

A directory of fixtures, no import between `Tests/` and `Limits/`, and no Lean source under
`docs/`.

### C4 (medium). Names

- **The rule the package cites is not its own.** The README says names follow `docs/naming.md`.
  That file is the naming note of the main development (its examples are that development's), and
  the package breaks two of its rules in the large: "One fact has one name: a lemma is not restated
  under another name, in another layer or with other implicit arguments" (the restatements of
  `Sig`, H5; the rule families of the two knowledge interfaces, T6, P2, X2, H6; the laws stated
  three times, H2; the ownership predicates, T9), and "types are UpperCamelCase" (`iProp`,
  `Sig.iProp` and others: 45 findings in the allow-list of the naming lint). Either the package
  gets its own short note with the rules it keeps, or the restatements go.
- **Generic names at the root of the namespace**: `proj`, `glue`, `sect`, `repr`, `lift`, `dec`,
  `own`, `below`, `fupd`, `wsat`, `pend`, `array` (M7, H3). `open NoStepIndex` in a user's file
  takes all of them.
- **Letters.** `S` is a set of cells, a signature of nodes, and a user's signature; `A` a
  signature of asks, a family of claims, an algebra; `L` a level and a lattice; `G` the knowledge
  and, in nine statements `…_alloc_cofinite`, a list of ghost names; `r` a rank and a hypothesis of the weakest
  precondition. The glossary of `docs/two-foundations.md` concedes the overloads; a publication
  should remove the ones that meet in one file (`S` in `Examples/RecursiveMailbox.lean`).
- **One word at four layers**: `known`, `Generated`, `tripleClaim`, the type of propositions (H4).
  Layering by namespace is a sound convention; say it once, in the README.
- **Two things under one name**: `Limits/` and `Model/Inv/Limits.lean`; `Core.lean` twice;
  `Robust`/`robust`; `IProp`/`iProp`.

### C5 (minor). Claims of the README to correct

- "so that every declaration is public": 27 declarations in 16 files are `private`.
- "Main theorems" lists 118 statements in 275 of the README's 525 lines. A list of that length is
  an index. A reader needs the six or eight that carry the development: soundness of the update,
  adequacy and termination at the model, consistency and coinduction of what is known, the
  combination, adequacy of a triple at a signature, and `ne_valid` (E11). Some named headline
  statements are not what the user's side uses: `Lattice.known_consistent` and
  `Lattice.Generated.mem` are first reached from `Lib/` and `Extensions/`;
  `known_eq_sInf`, `known_comp`, `same_known`, `Theory.known_cofix` from tests;
  `fupd_soundness`, `Claims.known_intro`, `Claims.known_cofix` from limits. That is not a defect
  of the theorems; it shows that the interface reaches the same facts by other statements (T6).
- The layout table calls `Extensions/` "theory the interface does not use"; by declarations, the
  path holds as much again (C2).
- "Provenance" points to design notes kept as records under `docs/history/`: internal history,
  not for a reader of the publication.

### C6 (minor). The build's settings and the lint

- `linter.missingDocs = false` in the lakefile, and the README says of docstrings "the linter asks
  for it". The linter meant is Batteries' `docBlame`, run by `scripts/LintAll.lean`; say so.
- `weak.linter.iris.style.longLine = false` while the gate checks the length itself.
- The 13 expected findings of Batteries' lint are all `unusedArguments` at instance arguments that
  only gate instance search (`invP [HasRank P r]`, `Theory.wpAt [Calls T J]`, `heapSig`, …). That
  is a use of an argument the linter cannot see; an attribute or a comment at each place would say
  it where it is read.

### C7 (medium). The documents

- **`docs/two-foundations.md`** (1,933 lines). Accurate; long because it is also the reference
  manual: §5, the formula language — "one layer above" in the owner's framing — is 940 lines,
  half the document. A stray `>>>` at l. 1600. "World" has two meanings (the resource of the
  tower; a choice of parameters), which the glossary says. The theory document for a publication
  should be the argument (the two foundations, why each is forced, the combination, the limits);
  the reference tables belong to the usage guide.
- **`docs/consistent-knowledge.md`**. §1.4 says the choice of the class of knowledges "loses
  nothing against any class in between"; that holds among classes closed under the validity, and
  the deflationary chain is a class outside them that knows more (T1, checked in Lean). §3 is the
  only place where Nola, relation transition systems, parametric bisimulation and paco are
  credited; no Lean file and no other document names Nola, although `Lattice.Generated` is, by this
  document's own account, Nola's class.
- **Related work for the first foundation is missing everywhere** (T11): stratified and
  predicative higher-order separation logics, the later-free and transfinite alternatives.
- **`docs/no-step-index-usage.md`**: the table of tactics (H15); it tells the user to
  `import NoStepIndex` (C1); what it promises a user needs (three lines of header) no example
  achieves (E8).
- **`docs/no-step-index-interface.md`** is a record of a design process, stale against the code;
  with `docs/no-step-index-review*.md`, `docs/no-step-index-response.md`, `docs/review-guide.md`
  and `docs/history/` it is working material of the project, not documentation of the package. I
  did not read the reviews among them (the owner asked for an independent review); they should
  not ship.
- **`docs/no-step-index-review-guide.md`** states that a reviewer of the theory reads the critical
  path and nothing else. See C2.

### C8 (minor). One list of contributions to Iris-Lean

The pinned Iris-Lean is the owner's fork. Across the chapters the same remedy recurs: fix it
upstream and delete it here. Collected:

| What | Where it is now | Finding |
|---|---|---|
| A BI interface that does not bundle the later (or `BIFUpdate` without `except0`), so that `fupd` is an instance and Iris-Lean's proof-mode instances and `AbstractWP` apply | 13 instances restated in `Model/Inv/FUpd.lean`, the tactic lemmas | T7 |
| Ghost-state libraries over an interface of ownership | `Lib/`, about 1,000 lines of ports | X3 |
| Scoped instances on `Nat`; general lemmas on Iris-Lean's types | `Prelude/Iris.lean` | M10 |
| Lemmas about languages and thread pools (`step_append_inv` is private upstream) | `ProgramLogic/WeakestPre/{Core, TotalAdequacy}.lean` | P3 |
| Parameterized coinduction on a complete lattice | `Model/Order/` | M6 |
| A calculus of positions in a BI | `Extensions/…/Polarity.lean` | X1 |
| No negative fixed point in a consistent affine BI | `Limits/Model/NegativeFixpoint.lean` | E12 |
| `iLoebCore`, `transformTexanBinders` public; `iHave` with postponed side conditions | copies in `ProofMode/Cofix.lean`, `HeapLang/Sig/Notation.lean`, `HeapLang/Tactics.lean` | X8, H8, H13 |
| The `subst_*` simp lemmas out of the module that loads the step-indexed weakest precondition | `HeapLang/TacticLemmas.lean` ll. 39–94 | H8 |
| Delaborators that do not match short names | `export Iris.HeapLang (BinOp.plus …)` in `HeapLang/Basic.lean` | H17 |
| A side-condition solver that reports the conjunct that failed | the leftover goal of `iinv` | X10 |
| `asEmpValid_emp_entails`, `entails_wand_sep_of_split` | `HeapLang/Sig/Claims.lean`, `HeapLang/TacticLemmas.lean` | H7 |

Each item removed is text a reviewer of this package no longer reads, and the first is the root
cause of most of the restated material.

<!-- GATE -->
