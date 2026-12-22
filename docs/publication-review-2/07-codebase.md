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

### A1 (major). One library holds the theory, the tests, the limits and the case studies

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

### A2 (major). The critical path is larger than what the user's results rest on

The README defines the critical path as `Model/`, `ProgramLogic/` and `IProp.lean` — 59 files,
11,377 lines — and says "the interface rests on each of them". That holds of files. Of the 1,389
declarations of the path:

| Reached from | Declarations |
|---|---:|
| a case study or a verified library | 786 |
| the interface, the HeapLang instance or the proof mode only | 91 |
| `Lib/` or `Extensions/` only | 89 |
| `Limits/` only | 62 |
| tests only | 207 |
| nothing | 154 |

So 512 declarations of the path (37 %) are not reached from the user's side at all. Eight files of
the path hold no declaration that a case study or a library reaches (`Model/Inv/FUpdLe`,
`Model/Inv/Limits`, `Model/Knowledge/Cut`, `Model/Tower/FitsFix`, `ProgramLogic/Knowledge/AtRank`,
`ProgramLogic/Knowledge/Positions`, `ProgramLogic/WeakestPre/Fits`,
`ProgramLogic/WeakestPre/Simulation`), and five of them none that the interface, the instance
or the proof mode reaches either (G1); 65 more
declarations are reached only through an obligation that nothing consumes (T2); the path holds a
library of saved propositions with no client (M3), negative results (M2), proof-mode instances
(M1), monotonicity lemmas for an extension (M5, P1). The review guide tells a reviewer that the
path is what must be read; a third of it is not what the results rest on.

Decide per item with the tables of `declarations/`, then make the claim checkable: the census of
this review (`census/`, 12 seconds on a built tree) can be a step of the gate — every declaration
of the path is reached from the interface, or is in a list of results stated for their own sake.

### A3 (medium). The directories depend on each other in ways the layout does not show

- `Limits/` imports three files of `Tests/`, and `Tests/` imports two files of `Limits/` (E12).
- `Tests/` imports five files of `Examples/` and pins their statements (E1).
- 27 of the 59 test files import another test file as a fixture; the most used,
  `Tests/ProgramLogic/Formula/World.lean`, has nine importers (E3).
- A Lean file lives in `docs/` (`docs/total-correctness-calls/TotalCalls.lean`, 721 lines),
  declares into `NoStepIndex.*`, and is a step of the gate (T4).

A directory of fixtures, no import between `Tests/` and `Limits/`, and no Lean source under
`docs/`.

### A4 (medium). Names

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

### A5 (minor). Claims of the README to correct

- "so that every declaration is public": 27 declarations in 16 files are `private`.
- "Main theorems" lists 118 statements in 275 of the README's 525 lines. A list of that length is
  an index. A reader needs the six or eight that carry the development: soundness of the update,
  adequacy and termination at the model, consistency and coinduction of what is known, the
  combination, adequacy of a triple at a signature, and `ne_valid` (E11). By the census, the list
  is also not a list of what the development rests on. 33 of the 118 are end results (the 17
  closing theorems of the case studies and of the quicksort library, the 16 statements of
  `Limits/`). The other 85:

  | Reached by | Main theorems | |
  |---|---:|---|
  | a case study or a library | 30 | |
  | the interface, the instance or the proof mode only | 6 | `ReadsNative.read_repr`, `savedProp_alloc`, `invAt_alloc_open`, `fits_fupd`, `Level.fits_eval`, `Theory.storedUpdate_elim` |
  | `Lib/` or `Extensions/` only | 16 | among them `Lattice.known_consistent`, `Lattice.knownAt_consistent`, `Theory.fits_known`, `Theory.known_plain`, `Claims.valid_of_fupdLe`, the four `withdraw`/`deposit` |
  | limits only | 3 | `fupd_soundness`, `Claims.known_of_plain`, `Theory.known_wp` |
  | tests only | 19 | `fits_known`, `fits_knownAt`, `same_known_of_fitsAll`, `storable_and_fits_known`, `Lattice.same_known`, `CallSpec.pwp_close_union`, `CallSpec.pwp_link`, `Claims.known_consequence`, `Claims.known_cofix_map`, `Moves.wand`, `Level.Above.import_plain`, `Level.Above.import_known`, `Theory.restrictLocal_known`, `Sig.storedUpdate_elim`, `Sig.known_cofix_map_pure_step_triple`, `savedProp_agree`, `savedPred_agree`, `storable_nativeOnlyInterp_iff`, `not_fits_ownIn` |
  | nothing | 11 | `fupd_pure_keep`, `WithNative.storable_extend_iff`, `not_fits_fupd_top`, `Code.native_handle`, `gwp_mono_callSpec_persistent`, `Claims.known_of_fupdLe`, `Claims.plain_known_of_fupdLe`, `Claims.mixed_intro`, `Claims.Generated.positive`, `Moves.comp`, `Sig.inv_acc` |

  That a headline statement is not what the user's side uses is not a defect of the statement:
  the interface reaches the same facts by other statements (`Lattice.known_consistent` through
  `Generated.known_le_apply`, T6). But 30 of the 85 have no user outside tests, and for
  `CallSpec.pwp_close_union`, `CallSpec.pwp_link`, `Theory.withdraw` and `Theory.deposit` the one
  test applies the rule where its distinguishing hypothesis does no work (E20). The 30 are a list
  to cut from the README, and the list of what to decide in the theory (T2, T6, X5, M3, P5).
- The layout table calls `Extensions/` "theory the interface does not use"; by declarations, the
  path holds as much again (A2).
- "Provenance" points to design notes kept as records under `docs/history/`: internal history,
  not for a reader of the publication.

### A6 (minor). The build's settings and the lint

- `linter.missingDocs = false` in the lakefile, and the README says of docstrings "the linter asks
  for it". The linter meant is Batteries' `docBlame`, run by `scripts/LintAll.lean`; say so.
- `weak.linter.iris.style.longLine = false` while the gate checks the length itself.
- The linter settings of `lakefile.toml` are Iris-Lean's, line for line (checked by `diff`); seven
  linters are off in both (`missingDocs`, `omit`, `loopingSimpArgs`, `unusedDecidableInType`,
  `docPrime`, `style.setOption`, `style.longLine`). Say in the README which of them the gate
  replaces (docstrings, line length) and which are off.
- `set_option synthInstance.checkSynthOrder false in` precedes eight proof-mode instances: four
  in `Model/Logic/Own.lean` (ll. 307–325), one in `Model/Inv/FUpd.lean` (l. 252), two in
  `ProofMode/Invariants.lean` (ll. 40, 56), one in `ProofMode/Codes.lean` (l. 31). It is the only
  check of Lean that a file of the package switches off, and it is Iris-Lean's practice for
  such instances (59 uses there). Three of the eight give the reason in a comment, the four of
  `Own.lean` name the upstream instance they follow, and `intoAcc_handle` (`Codes.lean`) says
  nothing. Five of the eight are on the critical path (M1). The only other option set in a file
  is `pp.mvars false`, four times in two tests.
- The 13 expected findings of Batteries' lint are all `unusedArguments` at instance arguments that
  only gate instance search (`invP [HasRank P r]`, `Theory.wpAt [Calls T J]`, `heapSig`, …). That
  is a use of an argument the linter cannot see; an attribute or a comment at each place would say
  it where it is read.

### A7 (medium). The documents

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
  `import NoStepIndex` (A1); what it promises a user needs (three lines of header) no example
  achieves (E8).
- **`docs/no-step-index-interface.md`** is, by its own first paragraph, the record of a design
  process, and it cites files at paths they no longer have (ll. 754 and 756:
  `ProgramLogic/WeakestPre/Link.lean` and `ProgramLogic/Formula/Import.lean`, both now under
  `Extensions/`). With `docs/no-step-index-review*.md`, `docs/no-step-index-response.md`,
  `docs/review-guide.md` and `docs/history/` it is working material of the project, not
  documentation of the package, and should not ship. I did not read these documents (the owner
  asked for an independent review); of this one I read the first paragraph, and one delegated
  reader consulted it for the history of `Tests/ProgramLogic/` (see the README of this report).
- **`docs/no-step-index-review-guide.md`** states that a reviewer of the theory reads the critical
  path and nothing else. See A2.

### A8 (minor). One list of contributions to Iris-Lean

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

## 7.3 The gate's scripts

`scripts/`: nine programs and two lists, 1,625 lines. I read every line, ran the gate (exit 0,
[`checks/gate-output.txt`](checks/gate-output.txt)) and ran three of the scripts again on inputs of my
own (below).

What is strong, beyond §7.1: each script's header says what it checks and where it approximates
(text against kernel); the table of layers is exact in both directions (it fails on a permission
that no module uses); the two allow-lists ask a reason for every entry and fail on an entry that
no longer matches a finding; `check-guide.py --fix` rewrites the numbers it can; the citation
check reads 2,952 citations in the comments of the package and its six documents.

### G1 (medium). Five rules conclude more than they check

| Rule | What the script says it shows | What it checks | What escapes |
|---|---|---|---|
| R9 (`check-layers.py` ll. 76–79) | "the critical path holds nothing that the interface does not rest on … no file that only a test or an extension uses" | every module of the path is in the import closure of a module of `HeapLang/Sig/` | by declarations, five modules of the path hold nothing that an example, a library, the interface, the instance or the proof mode uses: `Model/Inv/FUpdLe` (10 declarations: `Extensions/` 8, tests 1, limits 1), `Model/Inv/Limits` (10: limits 4, tests 3, nothing 3), `Model/Knowledge/Cut` (10: `Extensions/` 7, nothing 3), `ProgramLogic/Knowledge/Positions` (7: limits 2, nothing 5), `ProgramLogic/WeakestPre/Simulation` (11: `Extensions/` 3, tests 3, nothing 5). A2 |
| R8 (ll. 69–74) | "So every declaration is public, and every definition unfolds for an importer" | the form of the file: `module`, `public import`, one `@[expose] public section` | 27 `private` declarations in 16 files (A5) |
| R4 (ll. 36–41) | "a case study and a test of the interface are stated at a signature" | the file imports `HeapLang/Sig/Basic` | `Tests/Interface/Linking.lean` and `Var.lean` are written in the words of the model (E18) |
| step 6, "closed theorems" (`Axioms.lean` ll. 32–36) | "statements about executions" | the name contains `safe`, `adequacy` or `soundness` | none of the 32 closing theorems of `Examples/`, which are named `…_adequate` and `…_terminates` (E7); the 22 printed are 13 rules of soundness and adequacy and 9 theorems of `Tests/ProgramLogic/` named `…_safe` |
| step 3 (`check-citations.py`) | "every declaration … cited … exists" | the components of the citation end the name of some constant of the package or of a dependency | 108 of the 2,952 citations match more than one declaration of the package (44 names: `fits_known` three, `acquire_spec` three, `twp_total` two, `client_closed` a test of the interface and a test of the program logic). A name without `_` or `.` is not looked at |

None of these is wrong about what it checks. The README repeats four of them in the stronger
wording (ll. 98, 174, 466, 496).

**Recommendation.** Word the conclusions as what is checked, or strengthen the check: R9 by
declarations (the census of this review, A2); R8 with a search for `private`; step 3 by asking
for the namespace when the short name is ambiguous in the package.

### G2 (minor). What no step checks

- **The axioms of the `example`s.** An `example` is not a constant of the environment, so step 6
  does not see the 371 examples of the package. A `sorry` in one is a warning and fails step 1;
  an axiom (the one behind `native_decide`, say) would pass every step. I ran `scripts/Axioms.lean`
  on the copy of the package in which the census names the examples (6,340 declarations instead
  of 5,941): the only dependency it adds is `sorryAx`, in 19 examples, and those are the 19 whose
  error a `#guard_msgs` pins (15 in `Tests/HeapLang/ProofModeErrors.lean`, 3 in
  `Tests/Interface/Printing.lean`, 1 in `Codes.lean`). So nothing is hidden today. (14 examples of
  `Codes.lean` stay unnamed in that copy, see the README.)
- **The code in the documents.** The citation check skips fenced blocks, and no step elaborates
  them. They are accurate today: of the 126 lines of the 21 Lean blocks of the usage guide, 108
  are lines of the package and 18 are lines of the pinned Iris-Lean, quoted for comparison; the
  README's 20 lines are in the package; the 10 lines of `docs/two-foundations.md` and
  `docs/total-correctness-calls.md` that are in neither are displays with `..` or a comment
  ([`checks/doc-code.py`](checks/doc-code.py), 40 lines, could be a step).
- **The tables of the usage guide.** Step 4 checks every number of the review guide. In the usage
  guide's table of libraries every line count of the package is stale (16 rows and the three
  libraries named below the table; H24), and its table of tactics does not match the tactics
  (H15).
- **Nothing runs the gate.** The repository has no workflow, and the package's `lakefile.toml`
  names no test driver and no lint driver, so `lake test` and `lake lint` do nothing here. The
  gate is run by hand.

### G3 (minor). The gate is tied to the repository around the package

Steps 3, 4, 8 and 9 read `../docs/` (step 9 searches the review guide for the counts that
`StatementBase.lean` prints), steps 2 and 3 read `../.lake/packages`, and step 7 runs the
repository's naming lint, written for the root `Lantana`, through a copy of `Dump.lean` that
`sed` patches to accept the root `NoStepIndex` (`naming-lint.sh` ll. 23–26; the script exits
with 2 when the patch no longer applies). With A1: for a publication the package carries its
documents and its lint, and the lint takes the root as an argument.

### G4 (minor). `naming-dropped.txt` puts the history of the project into the gate

37 parts of names that the package used to have, each with its replacement; a declaration whose
name contains one fails step 7. Several are ordinary words at the start of a component: `key`,
`logic`, `global`, `support`, `supported`, `execute`, `disj`, `judgment`, and `_fix` anywhere. A
contributor who names a lemma after the support of a finite map is told to write `fitsAll`. The
list served the renaming; in a published package it is a record of old names, and
`docs/naming.md` is the rule. Remove it, or keep full old names only.

### G5 (nit)

- `check-all.sh` step 1 fails when the output of the build contains `warning` or `sorry`
  anywhere, the name of a module and the text of an info message included.
- `StatementBase.lean` allows four modules "beside the path" by name (`beside`, l. 30); T3 is
  what that list shows: the closing theorems are stated with the signature, the heap and the
  state of HeapLang, and with 291 definitions.
- The 13 expected findings of `LintAll.lean` are in A6.
- Every script has the licence header that no Lean file of the package has (B1).
