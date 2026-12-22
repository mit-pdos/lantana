# Publication review of `no-step-index/` (second, independent review)

A review of the Lean 4 package `no-step-index/` (lake package `nostepindex`) for publication: the
mathematical theory, for generality and clarity, and the development, for structure, clarity and
usability. It covers every file and every named declaration.

**Reviewed tree.** Branch `agent/no-step-index-theory` at `db320d1b` (the package last changed in
`5936b9ca`, 2026-12-19): the 206 Lean files under `NoStepIndex/` (37,107 lines) and the root
module, with 3,460 named declarations and 374 `example`s; the gate's scripts (`scripts/`, 1,625
lines); the package README (525 lines); the documents of the theory and of its use
(`docs/two-foundations.md`, `docs/consistent-knowledge.md`, `docs/no-step-index-usage.md`,
`docs/total-correctness-calls.md` with its Lean file) and the review guide
(`docs/no-step-index-review-guide.md`).

**Independence.** As asked, I did not read `docs/publication-review/`, the other agent's review,
nor the commit that added it (`69133aaa`), nor the earlier review and process documents of the
package (see [Method](#method-and-what-the-report-does-not-cover)).

## Where things are

| | |
|---|---|
| [`findings.md`](findings.md) | the index of the 105 findings, generated from the chapters |
| [`01-theory.md`](01-theory.md) | 1. The mathematical theory (T1–T11) |
| [`02-model.md`](02-model.md) | 2. `Prelude/`, `Model/`, `IProp.lean`, file by file (M1–M12) |
| [`03-program-logic.md`](03-program-logic.md) | 3. `ProgramLogic/`, file by file (P1–P9) |
| [`04-extensions-lib-proofmode.md`](04-extensions-lib-proofmode.md) | 4. `Extensions/`, `Lib/`, `ProofMode/`, `Prelude/` (X1–X11) |
| [`05-heaplang.md`](05-heaplang.md) | 5. `HeapLang/`: the instance, the interface `Sig/`, the tactics, notation and printing, the libraries (H1–H24) |
| [`06-examples-tests-limits.md`](06-examples-tests-limits.md) | 6. `Examples/`, `Limits/`, `Tests/`, the tests file by file (E1–E23) |
| [`07-codebase.md`](07-codebase.md) | 7. The codebase: licence, packaging, structure, names, the gate, the documents (B1–B2, A1–A8, G1–G5) |
| [`declarations/`](declarations/) | one table per area and one row per named declaration (3,460 rows): its users, what reaches it, whether a document cites it, a verdict and its reason; `declarations.tsv` holds all rows |
| [`census/`](census/) | the reference census that the numbers come from: scripts and outputs |
| [`checks/`](checks/) | the Lean files and scripts behind every "checked" of the report (C1–C28 and three more), and the gate's output |
| [`notes/`](notes/) | the notes of the six delegated readers, as they wrote them, with a page on how to read them |

Finding letters: T the theory, M the model, P the program logic, X the extensions, libraries and
proof mode, H HeapLang, E the examples, tests and limits, B, A and G the codebase (licence,
architecture, gate). C1–C28 are checks, not findings. Severities: blocker, major, medium, minor,
nit, question. Each chapter can be read alone; chapter 1 is the one to read first.

## Verdict

**The package is sound and unusually well checked, and it is not ready to be published.**

Sound: the gate passes, there is no `sorry` and no axiom beyond the standard three, every side
condition of the theory has a machine-checked counterexample, and the central constructions are
small and stated at full generality. Not ready, for three kinds of reason.

1. **The theory is not yet decided, declaration by declaration.** Five questions that change what
   the theory is are open in the code: which class of knowledges is the canonical one ([T1]: the
   deflationary chain gives the same rules and, at a validity on three claims, knows strictly
   more); whether the combination of the two foundations is part of what a user gets ([T2]:
   `fits_known` has no consumer on the user's side, and `Sig` asks of every signature an
   obligation that nothing uses); whether programs have one knowledge interface or two ([T6]: the
   coinduction rule is stated 17 times); which extensions are theory ([X5]); and whether total
   correctness is in the library or under `docs/` ([T4]). Until these are decided, a reader cannot
   tell from the code what the theory is.
2. **What a user gets is less than what is claimed.** The interface is about any language and
   exists for HeapLang only ([H1]). The one example of a user's node is written against the model
   ([E4]), and three features are documented only by tests written below the interface ([E18]).
   The library rules that take a computation of the user lose recursion through them ([H18]), the
   lock's delayed initialization fixes the resource before the call ([H19]), and a step at an
   equality test off the integers leaves an unevaluated term ([H9]). The first rule a user applies
   answers a common mistake with the worst message of the package ([E17]).
3. **It is not yet an artifact.** No file carries a licence header, although `NOTICE` says the
   derived ones do ([B1]). One library holds the theory, the tests, the limits and the case studies
   ([A1]). A third of the critical path is not what the results rest on ([A2]). `Tests/` is four
   things under one name ([E3]), and eight tests do not test what their titles say ([E13], [E20]).

None of this needs a new idea. Most of it is deciding, cutting and moving, and the tables of
[`declarations/`](declarations/) say for each declaration what the cut is.

## State of the build (checked on 2026-12-22)

- **The gate** (`scripts/check-all.sh`) exits 0 with "all checks passed"
  ([`checks/gate-output.txt`](checks/gate-output.txt)): the build (464 jobs) with no warning, the
  layering, the citations, the review guide, Batteries' lint (13 findings, all expected), the
  axioms, the main theorems (118, the README's list), the naming lint (45 findings, all
  allow-listed), the total-correctness file, the statement base.
- **No `sorry`** in any source file: the word occurs once, in a comment of
  `ProofMode/CodeNotation.lean`.
- **No axiom** beyond `propext`, `Classical.choice` and `Quot.sound` in the 5,941 declarations that
  the gate checks; no `native_decide`, `implemented_by` or `extern`.
- **No disabled check.** Two near cases, recorded in [A6] and [G2]: `set_option
  synthInstance.checkSynthOrder false` precedes eight proof-mode instances, which is Iris-Lean's
  practice for such instances; and the gate does not see the axioms of `example`s. I ran its axiom
  step on a copy in which the examples are named: the only addition is `sorryAx`, in the 19
  examples whose error a `#guard_msgs` pins, where the error is the content of the test.
- Every file of [`checks/`](checks/) elaborates against the package with the three standard axioms
  at most.

## The main findings

The blocker and the 26 major findings, by subject. The 33 medium, 41 minor, 3 nit and 1 question
are in [`findings.md`](findings.md).

**Before any release**
- [B1] (blocker) No Lean file carries a copyright or licence header, and `NOTICE` says that every
  file derived from Iris-Lean reproduces its notice and states the modification (Apache 2.0, §4).

**The theory**
- [T1] The class of knowledges is not the canonical extreme it is presented as: the deflationary
  chain gives the same rules, knows at least as much, and strictly more at a validity on three
  claims (`checks/Chain.lean`). Inflationary and deflationary fixed points are not discussed.
- [T2] The combination of the two foundations has no consumer on the user's side: `fits_known` is
  used by tests; the obligation `PreservesFitsAll` of `Sig` by two examples of a test; 65
  declarations of the critical path are reached only through it; and its demonstration compiles
  without it (check C18).
- [T3] Soundness does not rest on knowledge or on the formula language: `pwp_adequacy_heap` is
  stated with 118 definitions, `Sig.triple_adequacy` with 291. Present the first as the trusted
  base.
- [T4] Total correctness is half a theory in the library and half in a Lean file under `docs/`.
- [T6] Two knowledge interfaces for programs, and one rule stated up to seventeen times
  (introduction 13 times, elimination 46).
- [X5] The status of the extensions is undecided: four kinds, each wanting its own decision, and
  part of each on the critical path.

**The critical path**
- [A2] 512 of its 1,389 declarations (37 %) are not reached from the user's side; eight of its
  files hold nothing that a case study or a library reaches.
- [M2] Negative results are on it (`Model/Inv/Limits.lean`, imported and not used).
- [M3] `Model/Ghost/Saved.lean` (420 lines) has no client and states its laws three times.

**The interface and the libraries**
- [H1] The interface is HeapLang's, though little of it is about HeapLang; so are the generic
  tactics.
- [H9] (defect) A step at an equality test off the integers leaves an unevaluated term (C6).
- [H18] A rule that takes a computation of the user takes it at no hypothesis of coinduction, so
  recursion through `par`, `spawn`, `assert` and `arrayInit` is lost (C13).
- [H19] The lock's delayed initialization fixes the resource before the call (C14).
- [H20] Landin's knot does not need the claims (C15); what the claims buy is that the functional
  may store the function, and that is worth one statement.
- [E4] The one example of a user's node is written against the model.
- [E5] What the examples show the interface lacks: eight gaps, each repeated.
- [E17] 19 of the 54 refusal messages are pinned, and giving a proposition where the rule that
  allocates an invariant asks for a code gets the worst message.

**Examples, tests, limits, packaging**
- [E1] `Examples/` is not minimal: ten files, about 1,400 lines, show every capability, against
  19 files and 2,728 lines.
- [E2] Definitions and proof text are repeated (about 275 lines).
- [E3] `Tests/` is four things under one name: tests, fixtures, worked cases that the documents
  cite, and library content.
- [E13] Three tests of the model do not test what they say; the test of strata is vacuous (C16).
- [E14] The model's own user interface (`invP` with rank inference, the numerals) is specified by
  tests only.
- [E18] Six files of `Tests/Interface/` are the only examples of features, and three are written
  below the interface.
- [E20] Five tests of the program logic do not need the rule they test (C21, C22, C26).
- [E21] The tests below the interface are the last users of a layer (`Claims.known`), and repeat
  the case studies.
- [A1] One lake library holds the theory, the tests, the limits and the case studies, and the
  package cannot be built or checked without the repository around it.

## The three questions, part by part

The question for every object was: does it belong where it is, is it general enough to be presented
as theory, and is it specific enough to be used. Each of the 3,460 declarations has its answer in
[`declarations/`](declarations/), each file in its chapter. By part:

| Part | Size | Belongs where it is? | General enough? | Specific enough to use? |
|---|---|---|---|---|
| `Model/Logic`, `Tower`, `Inv`: the tower, `Fits`, invariants with no later, the masked update | 18 files, 3,510 lines | Yes, but for proof-mode instances in theory files [M1], negative results [M2], a comparison of updates that only extensions use [M5], the ordinals' instance in `Inv/` [M8] | Yes: any well-founded linear rank order, any ghost family with no functor or positivity. The later modality is `True` [T7] | The model's own interface has no user above the model, and tests are its only specification [E14]; generic names at the root of the namespace [M7] |
| `Model/Ghost` | 5 files, 929 lines | Not `Saved.lean`, which has no client [M3], nor the toy label types, which are fixtures [M4] | Nine ownership predicates for one notion [T9] | One declaration in five is used by a library or a case study; `ownBaseNamed` is what every library uses |
| `Model/Order`, `Model/Knowledge`: consistent knowledge | 6 files, 944 lines | Yes; `Lattice.lean` imports Iris for one instance, and the port of paco would be better as a library [M6]; `Cut.lean` serves extensions [T10] | Yes, the strongest part: any map on any complete lattice, no hypothesis. The choice of the class of knowledges is not justified [T1]; related work is missing [T11] | Small; some duals and paco lemmas have no user [M6] |
| `Model/Combined` | 1 file, 98 lines | On the path through an obligation that nothing consumes [T2] | Yes, as a theorem | The user's side reaches one definition and one lemma; five of the nine declarations are used by tests only [T2] |
| `Model/Formula`: the formula language | 10 files, 1,677 lines | Yes, one layer above the combination; `Single.lean` is used by tests only [T8] | Missing nodes (`∧`, `→`, `emp`, …), and generality that no client exercises [T8] | A user's node cannot be declared in the interface's words [E4] |
| `ProgramLogic/WeakestPre` | 10 files, 2,487 lines | `Simulation.lean` [P1] and `Fits.lean` [T2] hold nothing that the user's side reaches; facts about languages belong upstream [P3] | The factoring through pre-fixed points is right; fixed at one rank type and universe [T5]; no call specification for the total weakest precondition [T4] | Adequacy is stated in the forms a user needs; `CallSpec` has an order with no order structure [P7] |
| `ProgramLogic/Knowledge` | 4 files, 641 lines | Its second half (`Claims.known` and its rules) is used by tests, limits and extensions only [E21]; `AtRank.lean` [T2]; `Positions.lean` [P5] | Yes, but it is the second of two knowledge interfaces [T6] | Rules in pairs `X_triple` / `X` [P2] |
| `ProgramLogic/Formula` | 4 files, 1,065 lines | Yes; `CallsAlone.lean` is a fixture | `TotalCalls.lean` mirrors `Calls.lean` [P6]; the measure of a total call is `Nat` [T4] | The route the interface takes; case studies and libraries use 28 of the 73 declarations of `Calls.lean` |
| `Extensions/` | 11 files, 1,296 lines | Undecided [X5]: four kinds, each with part of itself on the path | `Polarity.lean` is about any BI [X1] | No case study; the replacement rules are stated twice [X2]; advertised statements with no user [X6] |
| `Lib/` | 5 files, 1,065 lines | Ports of Iris-Lean's libraries kept in step by hand [X3]; `GhostMap` and `GhostVar` have no client [X4] | Stated for one logic; the ghost map and the heap are one algebra (C3); the remedy is upstream [A8] | The notations are upstream's: a file that imports both has every notation overloaded [X3] |
| `ProofMode/` | 5 files, 1,012 lines | Yes; part of the proof-mode support of the general layer sits in theory files [M1] | `wp_cofix` is stated for every language; copies of private code of Iris-Lean [X8] | `code(…)` decides some cases by failure [X9]; what a user of the tactics is not told [X10] |
| `HeapLang/` instance and `Sig/` | 16 files, 4,899 lines | The interface is about any language and lives in `HeapLang/` [H1]; general statements there [H7] | Every law is stated three times [H2]; nine restatements [H5]; nine rules for knowing a claim, one needed [H6] | The owner's rule "one world for users" is met; defects [H9], [H11]; `omega` on the whole context [H10]; refusals [E17] |
| `HeapLang/Lib/` | 19 files, 2,964 lines | Yes | Two interface classes below their natural shape [H21]; the lock's initialization [H19] | Recursion through the rules that take a computation is lost [H18]; the knot does not need claims [H20]; what a port leaves out is not said [H22] |
| `Examples/` | 19 files, 2,728 lines | Four files are clients of ported libraries and one shows a law of the heap: tests [E1] | They show what the interface lacks [E5] | Not minimal [E1]; repeated definitions and proofs [E2]; boilerplate [E8] |
| `Limits/` | 11 files, 1,086 lines | Yes, among the best parts; but `Limits/` and `Tests/` import each other, and one limit is about any BI [E12] | Yes | The sharpest result, `PlainNotKnownTask.ne_valid`, is not a headline [E11] |
| `Tests/` | 59 files, 10,405 lines | Four things under one name [E3] | The tests below the interface are stated at every base, ghost state and decoder | As tests: eight do not test what they say [E13], [E20]; 19 of 54 messages pinned [E17]; a third of the tests of the interface are copies [E19] |
| Scripts and documents | 1,625 lines of scripts; the README and five documents | The gate and the documents depend on the repository around the package [A1], [G3]; working material sits among the documents [A7] | Five rules of the gate conclude more than they check [G1] | The gate is exemplary; the licence [B1]; claims of the README to correct [A5] |

## Decisions for the owner

These are the decisions that the code cannot make for itself. Each comes with my recommendation;
the findings it settles are in brackets. Steps 3 to 6 of the roadmap below assume that D1 to D8
are taken, because 376 verdicts of the tables are `decide` and follow from them.

- **D1. The class of knowledges** [T1]. Define what is known by the deflationary chain, unless a
  client of closure under the validity is shown. Either way, correct "two extreme choices" in
  `docs/consistent-knowledge.md` §1.4 and discuss inflationary and deflationary fixed points.
- **D2. The combination** [T2]. Keep `fits_known` and give it a demonstration that consumes it (a
  stored update with its rank inferred, [E13] (b)). Then either offer in `Sig` what
  `PreservesFitsAll` buys (a native update or triple under an invariant, or a second level), or
  remove the obligation from `Sig` and move what only serves it to `Extensions/`.
- **D3. One knowledge interface for programs** [T6], [E21]. The formula layer (`Theory.known` with
  the fragment of calls). `Claims.known` becomes its one-fragment instance or leaves the path with
  its tests; one statement of each rule per layer (`Lattice`, `Theory`, `Sig`).
- **D4. The extensions, by kind** [X5]. The justification of the theory (`Monotone`, `Robust`,
  `Strata`, with `Cut` and `Measure`) presented with the theory, off the path of the program logic;
  moving between worlds in one place with one case study, or cut; replacement with a case study or
  out of the package; linking, which a reader from the CCR line of work will look for, with a case
  study in `Examples/` or a place in the theory.
- **D5. Total correctness** [T4], [P6]. Adopt the design of `docs/total-correctness-calls.md` (a
  total weakest precondition against a call specification), delete the Lean file under `docs/`,
  and parameterize the measure by a well-founded relation.
- **D6. An interface for any language** [H1]. Parameterize `Sig` by a language package and the
  generic tactics by any state interpretation; keep the instance and the heap tactics in
  `HeapLang/`. If this waits, say so in the README.
- **D7. The model's own interface** [E14]. Move the connective instances of `HasRank`, the numerals
  and `BoundLe` to `Extensions/Model/Tower/` with their tests, unless the publication presents the
  model as a logic of its own; then it needs an example outside `Tests/`.
- **D8. Saved propositions and stored updates** [M3], [T8]. To `Extensions/` unless a case study
  uses them; keep `saved` and one derived notion.
- **D9. The case studies** [E1]. The ten files that E1's table keeps, in its order, which reads as
  a course; the rest become tests or merge into them.
- **D10. The artifact** [A1], [G3]. Separate lake libraries for the library, the case studies, the
  limits and the tests; the package carries its documents and its lint.
- **D11. The rank type of the program logic** [T5]. State the program logic over `[Rank I]` and
  instantiate it at the ordinals in `IProp.lean`, or say in one sentence why it is specialized.
- **D12. The later modality** [T7], [A8]. Propose upstream a BI that does not bundle the later;
  the thirteen restated proof-mode instances then go.

## Roadmap

1. **Legal** [B1], [B2]: a header on every file, the upstream notice on the derived files, entries
   in `NOTICE` for paco and the right path for the formula library.
2. **Defects and statements that say more than holds**: [H9], [H11] (a panic and double printing),
   [H19], [E13] (a), [E20], the README's and the gate's conclusions ([A5], [G1]), and the sentence
   of [T1] in `docs/consistent-knowledge.md`.
3. **Decide D1 to D8**, then cut by the tables: 111 declarations to drop, 136 to merge, 459 to move,
   23 to rename, 40 to test, and the 376 marked `decide`.
4. **The interface**: [E5] (a), (b) and (h), which are small; one test per message and the worst
   messages reworded [E17]; premises at the guarded hypotheses [H18]; the restatements [H5], [H6];
   declaring a node [E4]; the features documented by tests [E18].
5. **The layout**: separate libraries [A1]; tests, fixtures and worked cases apart [E3], [A3];
   the path without proof-mode instances and negative results [M1], [M2]; the census of this review
   as a step of the gate, so that the claim about the path is checked [A2].
6. **The documents**: soundness and its base [T3]; related work [T11]; `ne_valid` among the
   headlines [E11]; six or eight main theorems instead of 118 [A5]; the theory document as the
   argument and the reference tables in the usage guide [A7].
7. **Upstream**: the twelve items of [A8]; the first, a BI that does not bundle the later, removes
   most of the restated material.

## What is strong

The chapters each say what is strong in their part. In short:

- **The knowledge theory** is 133 lines: a class of knowledges, its meet and three rules, for any
  map on any complete lattice, with no hypothesis.
- **Every side condition has a counterexample** in `Limits/`, with witnesses of non-vacuity. The
  sharpest, `PlainNotKnownTask.ne_valid`, shows that the validity of the calls can have no fixed
  point at all, which is the best motivation for the central definition.
- **The step functional is factored through pre-fixed points**: `gwp`, `pwp`, `twp` and all
  sixteen laws of HeapLang are instances of rules proved once.
- **Adequacy has a small statement base** (105 definitions for `pwp_adequacy`), with no knowledge
  and no formula in it.
- **The model asks nothing of the ghost family**: no functor, no positivity, no contractiveness.
- **The interface** meets the owner's rule (one world, `PROP` never named, ranks the ordinals), and
  the proof mode is Iris-Lean's own, on a few instances.
- **The gate**: nine steps, each of which can fail, which check the documents against the code. Few
  developments of this size do.
- **The tests of the interface pin what a user sees**, and the tests of rank inference and of the
  closed worlds at `Nat` show that the model does not depend on the ordinals.
- **Provenance** is in the code: a port names its upstream file and each declaration its upstream
  name.

## The numbers

Verdicts, by area (the tables of [`declarations/`](declarations/)):

| Area | Declarations | keep | move | merge | drop | decide | test | rename |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Prelude/`, `Model/`, `IProp.lean` | 1,010 | 671 | 163 | 11 | 64 | 70 | 21 | 10 |
| `ProgramLogic/` | 401 | 269 | 40 | 14 | 25 | 49 | 3 | 1 |
| `Extensions/`, `Lib/`, `ProofMode/` | 356 | 234 | 23 | 17 | 1 | 79 | 0 | 2 |
| `HeapLang/` | 690 | 610 | 7 | 16 | 4 | 33 | 16 | 4 |
| `Examples/` | 215 | 103 | 68 | 11 | 8 | 23 | 0 | 2 |
| `Tests/` | 690 | 332 | 156 | 67 | 9 | 122 | 0 | 4 |
| `Limits/` | 98 | 96 | 2 | 0 | 0 | 0 | 0 | 0 |
| **all** | **3,460** | **2,315** | **459** | **136** | **111** | **376** | **40** | **23** |

`test` means: keep, but nothing exercises it; `decide`: the verdict follows from a decision above.

The critical path (`Model/`, `ProgramLogic/`, `IProp.lean`: 59 files, 11,377 lines, 1,389
declarations), by what reaches each declaration ([A2]):

| Reached from | Declarations |
|---|---:|
| a case study or a verified library | 786 |
| the interface, the HeapLang instance or the proof mode only | 91 |
| `Lib/` or `Extensions/` only | 89 |
| `Limits/` only | 62 |
| tests only | 207 |
| nothing | 154 |

The README's 118 main theorems: 33 are end results (the 17 closing theorems of the case studies
and of the quicksort library, the 16 statements of `Limits/`). Of the other 85, a case study or a
library reaches 30, the interface only 6, `Lib/` or `Extensions/` only 16, limits only 3, tests
only 19, and nothing 11 ([A5] lists them).

## Method, and what the report does not cover

**Reading.** I read 17,274 lines of the package line by line myself: `Prelude/`, `Model/`,
`IProp.lean`, `ProgramLogic/`, `Extensions/`, `Lib/`, `Limits/`, `Core.lean`, the HeapLang
instance and the six theorem files of `Sig/`; and the 1,625 lines of the gate's scripts. Six
delegated readers read the other 19,833 lines line by line, one part each, under one brief
([`notes/BRIEF.md`](notes/BRIEF.md)): `Examples/`; `ProofMode/` with the tactics, notation and
printing of `HeapLang/`; `HeapLang/Lib/`; and the three directories of `Tests/`. Every finding taken
from a note was read again at the cited lines, every prediction about Lean's behaviour that carries
a finding was run (the checks), and a number that is a reader's count is marked so.

**The census** ([`census/`](census/)). A copy of the package in which every `example` has a name
is built, and a Lean program lists for each named declaration the declarations whose type or value
mentions it. "Reach" is the closure of these references from the user's side. What a kernel-level
census does not see, and how the report handles it:
- coercions, metaprograms, and what is used through an attribute (elaborators, delaborators,
  simprocs, instances found by search) leave no reference: those rows have rules of their own;
- Lean shares the proofs of definitions, so the examples that are propositions are named as
  theorems (`census/out/shared-aux.tsv` lists what sharing still hides); 14 examples of
  `Tests/Interface/Codes.lean` under `#guard_msgs` stay unnamed, because their pinned messages
  change under a name;
- a lemma that holds by `rfl` and is used through `simp` leaves no reference: the census adds those
  uses from the text (10 uses of 7 lemmas, `census/out/rfl-edges.tsv`), and check C28 shows that
  the three `@[simp]` lemmas that nothing mentions are used by no `simp` either.

**The verdicts.** A row's verdict comes from a rule of
[`declarations/rules.py`](declarations/rules.py) that names it (1,404 rows), or, when no rule names
it, from its reach (2,056 rows: `keep`, except four declarations that nothing uses at all, `drop`).
A default `keep` means that I found nothing to change, not that nothing could be improved. The
generator refuses verdicts that contradict each other: a dropped declaration with a user that
stays, or a declaration moved above a user that stays below it. Both checks found real errors in
an earlier state of the tables, which are fixed.

**Documents.** Read: the package README, `docs/two-foundations.md`, `docs/consistent-knowledge.md`,
`docs/no-step-index-usage.md`, `docs/total-correctness-calls.md` and its Lean file,
`docs/no-step-index-review-guide.md`, `docs/naming.md`, `NOTICE`. Not read:
`docs/publication-review/`, commit `69133aaa`, other agents' working notes, and the earlier review
and process documents (`docs/no-step-index-review.md`, `docs/no-step-index-response.md`,
`docs/no-step-index-review-fixes.md`, `docs/review-guide.md`, `docs/history/`, and the body of
`docs/no-step-index-interface.md`). One delegated reader consulted
`docs/no-step-index-interface.md`, a design record of the package, for the history of
`Tests/ProgramLogic/` (three citations in its note); I read its first paragraph and the two lines
that [A7] cites. No finding rests on what that document says about the package.

**Not covered.** The papers of the related work were not read: [T11] lists them after checking
titles and venues. Iris-Lean was read only where the report compares the package with it. Build
times were not measured. The `example`s of the tests are judged file by file (chapter 6, §6.4),
not row by row.

## The checks

From `no-step-index/` after `lake build`; each file says what output to expect.

| Check | For | File | What it shows |
|---|---|---|---|
| C1 | [T10] | [`Check1.lean`](checks/Check1.lean) | the hypothesis `✓ w` of `Fits` is redundant |
| C2, C2′ | [T10] | [`Check1.lean`](checks/Check1.lean) | `Claims.Consistent` and `Claims.TConsistent` are `Lattice.Consistent` of the validity, by definition |
| C3 | [X4] | [`Check2.lean`](checks/Check2.lean) | the algebras of the ghost map and of the heap are one, by `rfl` |
| C4 | [H5] | [`Check2.lean`](checks/Check2.lean) | `twp_wand` has two statements under one short name |
| C5 | [M12], [H4] | [`Check2.lean`](checks/Check2.lean) | four spellings of the type of propositions |
| C6 | [H9] | [`Check3.lean`](checks/Check3.lean) | a step at an equality test off the integers leaves an unevaluated term |
| C7 | [H14], [H18] | [`Check3.lean`](checks/Check3.lean) | the implicit arguments of a lemma stated as a triple cannot be named |
| C8 | [H11] | [`Check3.lean`](checks/Check3.lean) | under the scope `Sig`, nested wands are printed twice at each level |
| C9 | [H11] | [`Check3.lean`](checks/Check3.lean) | printing the bare constant `Formula.Theory.known` panics (the one expected PANIC line) |
| C10 | [H14] | [`Check3.lean`](checks/Check3.lean) | `inv` is a keyword where the scope `Sig` is open |
| C11 | [H14] | [`Check3.lean`](checks/Check3.lean) | one of the three claim forms has no message outside `known(…)` |
| C12 | [H11] | [`Check3.lean`](checks/Check3.lean) | `pp.explicit` does not show what the notation hides |
| C13 | [H18], [E5] | [`Check4.lean`](checks/Check4.lean) | the rules that take a computation, with the premise at the guarded hypotheses; a function with recursive calls under `‖` that the present `wp_par` refuses and the new one proves |
| C14 | [H19] | [`Check4.lean`](checks/Check4.lean) | upstream's `newlock` for the spin lock, and the present statement from it |
| C15 | [H20], [E5] | [`Check4.lean`](checks/Check4.lean) | Landin's knot with no claim, no code and no invariant |
| C16 | [E13] | [`Check5.lean`](checks/Check5.lean) | the test of strata is vacuous; a validity that makes it a test |
| C17 | [E15] | [`Check5.lean`](checks/Check5.lean) | the missing test of coinduction at the model |
| C18 | [T2], [E13] | [`c18-stored-update.sh`](checks/c18-stored-update.sh) | the demonstration of the combination compiles without the combination |
| C19 | [E17] | [`Check5.lean`](checks/Check5.lean) | two refusals of the tactics as they print today |
| C20 | [E18] | [`Check5.lean`](checks/Check5.lean) | `Extended.lean`: the missing closing, `evenCell` in the notation by `rfl`, an instance not needed |
| C21 | [E20] | [`Check6.lean`](checks/Check6.lean) | the bridges of the two tests of replacement: one refuted, one trivializing |
| C22 | [E20] | [`Check6.lean`](checks/Check6.lean) | the test of two rules of linking does not need them |
| C23 | [T7] | [`Check6.lean`](checks/Check6.lean) | a later is accepted as the body of an invariant and stores nothing |
| C24 | [E20] | [`Check6.lean`](checks/Check6.lean) | a bridge that is proved |
| C25 | [E22] | [`Check6.lean`](checks/Check6.lean) | a call specification written with `CallSpec.triples` preserves fitting |
| C26 | [E20] | [`Check6.lean`](checks/Check6.lean) | the test of the guarded bind is about a program that never returns |
| C27 | [E22] | [`c27-world-by-sums.sh`](checks/c27-world-by-sums.sh) | a world of the formula tests built by the library's sums |
| C28 | census | [`c28-simp-attributes.py`](checks/c28-simp-attributes.py) | the three `@[simp]` lemmas that nothing mentions are used by no `simp` |
| — | [T1] | [`Chain.lean`](checks/Chain.lean), [`chain.py`](checks/chain.py), [`chain3.py`](checks/chain3.py) | the deflationary chain as the class of knowledges; the search for the strict example |
| — | [T3] | [`Base.lean`](checks/Base.lean) | the statement bases of the adequacy theorems |
| — | [G2] | [`doc-code.py`](checks/doc-code.py) | the Lean blocks of the documents against the sources |

## To reproduce

From `no-step-index/`, after `lake build`:

```sh
scripts/check-all.sh                                      # the gate: "all checks passed"
for f in Check1 Check2 Check3 Check4 Check5 Check6 Base Chain; do
  lake env lean ../docs/publication-review-2/checks/$f.lean
done                                                      # no error; C9 prints one PANIC line
../docs/publication-review-2/checks/c18-stored-update.sh  # "exit 0"
../docs/publication-review-2/checks/c27-world-by-sums.sh  # "exit 0"
python3 ../docs/publication-review-2/checks/c28-simp-attributes.py
python3 ../docs/publication-review-2/checks/chain.py
```

From the repository root (`<scratch>` and `<out>` are absolute paths of your choice):

```sh
python3 docs/publication-review-2/checks/doc-code.py
docs/publication-review-2/census/run.sh . <scratch> <out>  # builds a copy of the package twice
cd docs/publication-review-2/declarations && python3 gen.py ../../.. <out> . && rm -rf __pycache__
cd .. && python3 findings.py && rm -rf __pycache__
```

`run.sh` also writes `edges.tsv` (6.8 MB: every reference between two declarations), which is not
committed; `gen.py`, `census/who.sh` and `census/cut.py` read it.

## One thing changed outside this directory (in this worktree only)

The 16 files of `docs/publication-review/` are marked `skip-worktree` and removed from the working
copy of this worktree, so that nobody working here reads them. Nothing is committed about them.
To undo:
`git ls-files -z docs/publication-review | xargs -0 git update-index --no-skip-worktree && git checkout -- docs/publication-review`.

[T1]: 01-theory.md#t1-major-the-class-of-knowledges-is-not-the-canonical-extreme-it-is-presented-as
[T2]: 01-theory.md#t2-major-the-combination-of-the-two-foundations-has-no-consumer-on-the-users-side
[T3]: 01-theory.md#t3-major-for-presentation-soundness-does-not-rest-on-knowledge-or-on-the-formula-language
[T4]: 01-theory.md#t4-major-total-correctness-is-half-a-theory-in-the-library-and-half-under-docs
[T5]: 01-theory.md#t5-medium-the-program-logic-is-fixed-at-one-rank-type-and-one-universe
[T6]: 01-theory.md#t6-major-for-clarity-two-knowledge-interfaces-and-one-rule-stated-up-to-seventeen-times
[T7]: 01-theory.md#t7-medium-upstream-the-later-modality-is-true
[T8]: 01-theory.md#t8-medium-the-formula-language-missing-nodes-and-unexercised-generality
[T9]: 01-theory.md#t9-medium-nine-ownership-predicates-for-one-notion
[T10]: 01-theory.md#t10-minor-smaller-points-of-the-theory
[T11]: 01-theory.md#t11-medium-related-work
[M1]: 02-model.md#m1-medium-proof-mode-instances-and-a-proof-mode-class-live-in-theory-files
[M2]: 02-model.md#m2-major-negative-results-are-on-the-critical-path
[M3]: 02-model.md#m3-major-modelghostsavedlean-has-no-client-and-states-its-laws-three-times
[M4]: 02-model.md#m4-medium-the-two-toy-label-types-are-fixtures
[M5]: 02-model.md#m5-medium-the-comparison-of-updates-serves-extensions-only
[M6]: 02-model.md#m6-medium-the-order-library
[M7]: 02-model.md#m7-medium-generic-names-in-the-root-namespace
[M8]: 02-model.md#m8-minor-modelinvordinalslean-is-not-about-invariants
[M12]: 02-model.md#m12-minor-smaller-points
[P1]: 03-program-logic.md#p1-medium-simulationlean-is-a-file-of-monotonicity-lemmas-with-no-client-on-the-users-side
[P2]: 03-program-logic.md#p2-medium-rules-in-pairs-x_triple--x
[P3]: 03-program-logic.md#p3-minor-general-facts-about-languages-are-stated-in-the-program-logic
[P5]: 03-program-logic.md#p5-minor-positionslean-five-of-seven-statements-are-unused
[P6]: 03-program-logic.md#p6-medium-totalcallslean-mirrors-callslean
[P7]: 03-program-logic.md#p7-minor-callspec-has-an-order-with-no-order-structure
[X1]: 04-extensions-lib-proofmode.md#x1-medium-polaritylean-is-about-any-bi
[X2]: 04-extensions-lib-proofmode.md#x2-medium-the-replacement-rules-are-stated-twice
[X3]: 04-extensions-lib-proofmode.md#x3-medium-the-libraries-are-ports-that-must-be-kept-in-step-by-hand
[X4]: 04-extensions-lib-proofmode.md#x4-medium-two-of-the-five-libraries-have-no-client
[X5]: 04-extensions-lib-proofmode.md#x5-major-the-status-of-the-extensions-is-undecided
[X6]: 04-extensions-lib-proofmode.md#x6-minor-statements-advertised-and-unused
[X8]: 04-extensions-lib-proofmode.md#x8-minor-copies-of-private-code-of-iris-lean
[X9]: 04-extensions-lib-proofmode.md#x9-minor-code-decisions-by-failure-positions-by-number-closed-where-the-theory-is-open
[X10]: 04-extensions-lib-proofmode.md#x10-minor-what-a-user-of-the-tactics-is-not-told
[H1]: 05-heaplang.md#h1-major-the-interface-is-heaplangs-though-little-of-it-is-about-heaplang
[H2]: 05-heaplang.md#h2-medium-every-law-is-stated-three-times
[H4]: 05-heaplang.md#h4-minor-names
[H5]: 05-heaplang.md#h5-medium-nine-restatements-in-sigtriplelean
[H6]: 05-heaplang.md#h6-medium-nine-rules-for-knowing-a-claim-one-of-them-needed
[H7]: 05-heaplang.md#h7-minor-general-statements-in-heaplang-and-theorems-beside-metaprograms
[H9]: 05-heaplang.md#h9-major-defect-a-step-at-an-equality-test-off-the-integers-leaves-an-unevaluated-term
[H10]: 05-heaplang.md#h10-medium-every-step-that-meets-an-integer-test-runs-omega-on-the-whole-context
[H11]: 05-heaplang.md#h11-medium-defects-printing
[H14]: 05-heaplang.md#h14-minor-the-notation
[H18]: 05-heaplang.md#h18-major-a-rule-that-takes-a-computation-of-the-user-takes-it-at-no-hypothesis-of-coinduction
[H19]: 05-heaplang.md#h19-major-the-locks-delayed-initialization-fixes-the-resource-before-the-call
[H20]: 05-heaplang.md#h20-major-landins-knot-does-not-need-the-claims
[H21]: 05-heaplang.md#h21-medium-two-interface-classes-are-below-their-natural-shape
[H22]: 05-heaplang.md#h22-minor-what-a-port-leaves-out-is-not-said-in-the-file
[E1]: 06-examples-tests-limits.md#e1-major-the-directory-is-not-minimal
[E2]: 06-examples-tests-limits.md#e2-major-definitions-and-proof-text-are-repeated
[E3]: 06-examples-tests-limits.md#e3-major-tests-is-four-things-under-one-name
[E4]: 06-examples-tests-limits.md#e4-major-the-one-example-of-a-users-node-is-written-against-the-model
[E5]: 06-examples-tests-limits.md#e5-major-in-sum-what-the-examples-show-the-interface-lacks
[E8]: 06-examples-tests-limits.md#e8-minor-boilerplate
[E11]: 06-examples-tests-limits.md#e11-medium-the-sharpest-result-is-not-a-headline
[E12]: 06-examples-tests-limits.md#e12-minor-placement
[E13]: 06-examples-tests-limits.md#e13-major-three-tests-of-the-model-do-not-test-what-they-say
[E14]: 06-examples-tests-limits.md#e14-major-the-models-own-user-interface-is-specified-by-tests-only
[E15]: 06-examples-tests-limits.md#e15-medium-what-the-tests-of-the-model-do-not-test
[E17]: 06-examples-tests-limits.md#e17-major-the-refusals-19-of-54-messages-are-pinned-and-the-first-mistake-of-a-user-has-the-worst-one
[E18]: 06-examples-tests-limits.md#e18-major-six-files-of-testsinterface-are-the-packages-only-examples-of-features-and-three-are-written-below-the-interface
[E19]: 06-examples-tests-limits.md#e19-medium-a-third-of-the-tests-of-the-interface-are-copies
[E20]: 06-examples-tests-limits.md#e20-major-five-tests-of-the-program-logic-do-not-need-the-rule-they-are-the-test-of
[E21]: 06-examples-tests-limits.md#e21-major-the-tests-below-the-interface-are-the-last-users-of-a-layer-and-repeat-the-case-studies
[E22]: 06-examples-tests-limits.md#e22-medium-the-worlds-of-the-formula-tests-are-assembled-by-hand-and-library-content-sits-in-them
[B1]: 07-codebase.md#b1-blocker-for-publication-no-file-carries-a-licence-header-and-notice-says-they-do
[B2]: 07-codebase.md#b2-medium-notice-is-stale-in-two-places
[A1]: 07-codebase.md#a1-major-one-library-holds-the-theory-the-tests-the-limits-and-the-case-studies
[A2]: 07-codebase.md#a2-major-the-critical-path-is-larger-than-what-the-users-results-rest-on
[A3]: 07-codebase.md#a3-medium-the-directories-depend-on-each-other-in-ways-the-layout-does-not-show
[A5]: 07-codebase.md#a5-minor-claims-of-the-readme-to-correct
[A6]: 07-codebase.md#a6-minor-the-builds-settings-and-the-lint
[A7]: 07-codebase.md#a7-medium-the-documents
[A8]: 07-codebase.md#a8-minor-one-list-of-contributions-to-iris-lean
[G1]: 07-codebase.md#g1-medium-five-rules-conclude-more-than-they-check
[G2]: 07-codebase.md#g2-minor-what-no-step-checks
[G3]: 07-codebase.md#g3-minor-the-gate-is-tied-to-the-repository-around-the-package
