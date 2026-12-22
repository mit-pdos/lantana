# 6. `Examples/`, `Limits/`, `Tests/`

89 files, 14,219 lines: 19 case studies (2,728 lines, 215 declarations), 11 files of limits (1,086
lines, 98 declarations), 59 files of tests (10,405 lines, 690 declarations and 371 `example`s). I
read `Limits/` line by line myself. `Examples/` and `Tests/` were read line by line by delegated
readers; I checked the findings I use at the cited lines and, where a number is given, by a count of
my own. The verdict on each declaration is in [`declarations/examples.md`](declarations/examples.md),
[`declarations/limits.md`](declarations/limits.md) and [`declarations/tests.md`](declarations/tests.md).

## 6.1 `Examples/`

### What is strong

- The programs are small (1 to 15 lines), every file ends in a theorem closed from every state
  (`Adequate e σ φ` or strong normalization) with no hypothesis, and the proofs read like Iris
  proofs without the later.
- The five proofs that carry the idea of the logic — `Callback.exchange_known`,
  `EvenOdd.parity_known`, `Reentrant.step_known`, `TaskQueue.Clients.repeatInc_known`,
  `LockedCallback.tick_known` — each put the step that replaces Löb induction on one visible line.
- The docstrings say what Iris does at the same point; all but three are accurate.
- Clients are written against a class (`Lock`, `TaskQueue`) and closed at two implementations.
- No `sorry`, no `axiom`, no `set_option`, no attribute, no line over 100 characters.

### E1 (major). The directory is not minimal

The owner's criterion is "minimal examples". What each file shows that nothing else shows:

| File | Lines | The one thing | Verdict |
|---|---:|---|---|
| `LockClient` | 168 | a lock whose resource holds a claim; written against the class `Lock` | keep |
| `Callback` | 128 | the simplest self-reference: a claim stored in an invariant, known by coinduction | keep, without `keep_*` |
| `Reentrant` | 82 | a triple taken as an argument, fed from a family of claims | keep |
| `EvenOdd` | 234 | mutual recursion through the heap by one coinduction; total claims of a user | keep |
| `LandinsKnot` | 155 | the knot as a library: the client proves no recursion | keep |
| `Twice` | 263 | claims in the precondition of a claim; the consequence rule | keep about 200 lines |
| `TaskQueue/Clients`, `Closed` | 235 | a library whose specification speaks of claims; one client closed at two implementations | keep, without the pair |
| `NestedLocks` | 154 | a handle stored by its code in another lock's resource | keep |
| `RecursiveMailbox` | 185 | a node of the user | keep (E4) |
| `LockedCallback` | 164 | nesting and self-reference in one resource | optional capstone |
| `StoredTask` | 174 | `Callback` with a fork; a knot loop | merge into `Callback` / `LandinsKnot` |
| `SentHandles` | 158 | a handle that is not persistent moved through a library; `sendLock` is `LockClient` again | `sendJoin` optional; `sendLock` to tests |
| `TwoLocks` | 129 | ll. 26–39: `LockClient` closed at a second lock; the rest repeats `LockClient` | 14 lines into `LockClient`; drop the rest |
| `CounterClient`, `ParClient`, `RwLockClient`, `ArrayClient` | 439 | clients of ported Iris-Lean libraries: nothing of this logic | tests |
| `ReadOnlyCell` | 60 | a law of the heap: nothing of this logic | test |

Ten files, about 1,400 lines, show every capability, against 19 files and 2,728 lines; and in the
order of the table they read as a course. `docs/two-foundations.md` §6 draws the same line: a case
study is a program at the interface closed from every state, a test is one mechanism on its
smallest instance. By that definition the five library clients and the fragments `Callback.keep_*`,
`Twice.tickClient`, `Twice.aboveClient`, the pair of `TaskQueue/Clients`, `TwoLocks.twoLockClient`
and `SentHandles.sendLock` are tests. The README's convention is that a module has "its one idea";
`Twice` has four closed programs.

Tests and documents depend on the examples (`Tests/Interface/Printing.lean` pins statements of
four of them; `Tests/Interface/Extended.lean` imports two; the usage guide copies blocks from
four): a cut must be followed there.

### E2 (major). Definitions and proof text are repeated

- `runs` is defined three times (`LockClient.lean` l. 81, `Callback.lean` l. 49,
  `LockedCallback.lean` l. 66; a fourth in a test), the unit thunk three times, the five-line proof
  of its claim three times, `counterCode` twice, the cell holding 0 or 1 twice.
- The signature `heapSig (ExtRes := GenMap TokenR)` is defined under three names (`lockSig`,
  `arraySig`, `queueSig`), and nine closing signatures and six instances are scattered over the
  examples. They belong beside the library whose ghost state they add.
- About 275 lines, a tenth of the directory, are second copies of proof text (the reader's count):
  `EvenOdd` 53 lines in three pairs, `RecursiveMailbox` 48 lines of `HeapLang/Lib/Mailbox.lean`,
  `TwoLocks` 46 lines of `LockClient`, `LandinsKnot` 31, `StoredTask` 25, `SentHandles` 23. The
  same five lines around `iinv` occur 18 times.

### E4 (major). The one example of a user's node is written against the model

`RecursiveMailbox.lean` ll. 33–58 declare the node: `Fragment.{1}`, `Signature.{1}`, `Form`,
`Form.put`, `Carrier`, `Algebra`, `invAt`, a fitting proof assembled by hand from `fits_pointsTo`,
`Fits.exists`, `fits_pure`, `HasRank.fits`, then `AlgebraFor`, `FragmentIn`, `AlgebraIn`,
`S.level.reduce`, `Sig.inv_ofForm`: about twenty names of `Model/` and two universe annotations.
The package's claim is that a user of Iris works at the interface. Extending the syntax is the
feature the formula layer exists for, and its one example cannot be written in the interface's
words. Either the interface gets a way to declare a node (at least: a predicate under its own
invariant), or the documents say plainly that nodes are written against the model and
`RecursiveMailbox` is presented as that.

### E5 (major in sum). What the examples show the interface lacks

Each item is forced on an example by a rule or a notation, and each repeats.

| | Gap | Where it shows |
|---|---|---|
| a | The family rule does not find reducts: `Sig.known_cofix_map_pure_step` takes `hstep : ∀ i, e i -ᵖ-> e' i` with no default, where the single rules have `:= by pure_step` | `EvenOdd` ll. 67–74, 111; `TaskQueue/Clients` ll. 119–140; `Reentrant` l. 55: every body written again by hand |
| b | `wp_par` takes the first postcondition as a code and the second as a proposition | `ParClient` l. 59, `RwLockClient` l. 122, `ArrayClient` l. 83: the postcondition written twice |
| c | A triple inside a proposition is at no hypothesis of coinduction, so the hypothesis of `wp_cofix` cannot be passed where a triple is asked. The rules of the libraries that take a computation have the same shape (H18) | `Reentrant` (its docstring); the two shapes of the knot's hypothesis in `LandinsKnot` |
| d | No notation for a claim as a term: the claim syntax exists only inside `known(…)` | `S.callClaim ⊤ hl(&f #()) fun _ => code(True)` in `LockClient`, `Callback`, `LockedCallback`, `Twice` |
| e | A function that is both called and stored is specified twice, as a triple and as a claim, with parallel proofs | `Twice` ll. 34–45 and 141–150; no library states a claim of its functions |
| f | Where a class is asked of the meaning of a code, the user restates the meaning by hand | `RwLockClient` l. 34; `LandinsKnot` l. 142 |
| g | A claim is about a call, so `wp_pures` must not step through it: pure steps are counted by hand | `Callback` ll. 82–88 |
| h | No law at the interface for a load at an offset of an array | `ArrayClient` l. 89 names `gwp_load_offset`, the only place where a user meets the name `gwp` |

Fix (a), (b), (h) (small, mechanical). (c) is H18 seen from the client: a premise at the guarded
hypotheses, `WP[g, g]`, takes the hypothesis of `wp_cofix`, and both knots are then proved with no
claim (checks C13 and C15); what remains to decide is how a triple says so. State (e) in the usage
guide as a limit, with `Twice` as its example; (d) is a notation (with H14: a syntax category of
claims).

### E6 (minor). Example files install global instances, and the root module imports them

Six anonymous global instances (`LockClient.lean` l. 155, `TwoLocks.lean` l. 31,
`RwLockClient.lean` l. 142, `TaskQueue/Closed.lean` ll. 29, 31, 42) choose an implementation, one of
them at the standard signature (`instance : TaskQueue heapSig`). `NoStepIndex.lean` imports all 19
examples, and the usage guide tells a user to `import NoStepIndex`. Eleven closing statements
depend on such an instance without showing it. Name the instance in the statement (as
`NestedLocks` does) or make it local.

### E7 (minor). The README's "Main theorems" against the files

- 16 of the 32 closing theorems are listed. `ArrayClient` is, the three other library clients are
  not.
- Seven closing theorems have the postcondition `True` (`LockClient.callbackClient_adequate`,
  `TwoLocks.callbackClient_ticket_adequate`, `Callback.demo_adequate`,
  `StoredTask.mainPar_adequate`, `StoredTask.loop_adequate`, the two `pairMain_adequate_*`); two of
  them are among the 16 listed, and both programs run forever in a thread. Safety of a program
  with stored code is a theorem worth stating; the list should say "safe", and the stored programs
  that compute something (`Twice.storedClient_adequate`, `EvenOdd`, `LandinsKnot`) should come
  first.
- `NestedLocks.lean` l. 8 says "three invariants nested" where there are two.
- The closing theorems are named `…_adequate` and `…_terminates`; the interface's rules are
  `Sig.triple_adequacy`; `docs/naming.md` spells the suffix `adequacy`. `scripts/Axioms.lean`
  prints as "closed theorems" the names containing `safe`, `adequacy` or `soundness`, so none of
  the 32 is printed by that rule.

### E8 (minor). Boilerplate

- 25 `public import` lines in 12 files are redundant: the module is already brought by another
  import of the same file. `open Formula` is in ten files and needed in one (`RecursiveMailbox`).
  Both checked by elaboration: the 12 files elaborate without the 25 lines, and nine files
  without the `open`.
- A header is 16 to 21 lines; with the closing lines, the opening of a triple (`wp_start`,
  `iintro %Φ …`, `unfold`) and the return, 597 of the 2,728 lines are boilerplate (the reader's
  count). The usage guide says a user needs `import NoStepIndex`, `open scoped Sig` and
  `open HeapLangNotation`; no example has fewer than five `open` lines.
- Remedies: one import and one exported namespace for a user's file; `wp_start` taking the
  introduction pattern and unfolding the head constant; the closing signatures beside their
  libraries.

### E9 (minor). Capabilities with a test and no case study

Linking against a call specification (`Tests/Interface/Linking.lean`, written at
`S.level.gwpAt G (incrSpec f) ⊥ ⊥` with no notation of the interface); an ask of the user and a
signature of a rank above ω (`Tests/Interface/Extended.lean`); a ghost constructor of the user
(`Tests/Interface/Var.lean`); saved propositions and stored updates (`Tests/Interface/Saved.lean`);
adequacy from a non-empty heap; a total triple by plain induction. If the publication claims a
capability, a reader looks for it in `Examples/`. (For linking see also X5.)

### E10 (minor). Names, docstrings, dead code

- Dead: `Twice.tick` (and its docstring), `EvenOdd.odd_known`, `Callback.keep_run` with
  `keep_known` and `keepN`.
- Wrong docstrings: `StoredTask.lean` l. 13, `NestedLocks.lean` l. 8, `Twice.lean` ll. 101–102.
- `known_idle`, `known_alloc` (`LockClient`) against `X_known` everywhere else; `counterClient`,
  `twice` and `tick` each name two programs; `mailN` against the library's `mailboxN`; signatures
  named after their first user (`lockSig` closes a program with no lock).
- `c ↦# n` in two files, `c ↦ hl_val(#n)` elsewhere.
- Said nowhere in `Examples/`: why every code is an `abbrev` (22 of 22 are); that a claim is not
  persistent and `□` is a choice; when a specification is stated at every knowledge, at a generated
  one, or at `S.known` (three forms of top-level statement occur).

## 6.2 `Limits/`

Eleven files of machine-checked counterexamples: what fits at no rank (`Diagonal`), why a negative
fixed point is inconsistent (`NegativeFixpoint`), that a handle cannot be rewritten under
(`NoRewriteUnderHandle`), that a stored update cannot be eliminated at a generated knowledge
(`UpdateLimit`), that the update of a world is neither monotone nor antitone (`WorldUpdate`), that
the guard of the validity is necessary (`UnguardedImport`), the limits of linking and of import at
one rank (`LinkingLimit`, `NoSameRankImport`), and that what holds plainly need not be known
(`PlainNotKnown`, `PlainNotKnownTask`).

### What is strong

This directory is among the best parts of the package for a publication. Every side condition of
the theory that a reader would question has a counterexample here, each in its own namespace, and
the counterexamples come with witnesses that they are not vacuous (`known_inhabited`,
`boxInv_inhabited`). `UnguardedImport.lean` is a model of the genre: the definition without the
guard, the theorem that it would make every claim known, the program that is then stuck.

### E11 (medium). The sharpest result is not a headline

`PlainNotKnownTask.ne_valid`: in that world no knowledge equals its validity — the validity
functional of the calls has **no fixed point**. This is the strongest motivation for the central
definition (a consistent knowledge is a post-fixed point; a fixed point need not exist), and it
answers the first question of a reader who knows coinduction. It is in the last file of the
directory, is not among the README's main theorems, and `docs/consistent-knowledge.md` does not
lead with it. Promote it: state it in the theory's own terms (for a validity `V` on a lattice:
`∀ G, G ≠ V G`), next to `known_consistent`.

### E12 (minor). Placement

- `Limits/` imports three files of `Tests/` (`Tests/ProgramLogic/Formula/World.lean` in two limits,
  `Tests/Model/Ghost/OneShot.lean`, `Tests/Model/Formula/UpdateWorld.lean`) and `Tests/` imports
  two files of `Limits/` (`StoredTask` → `FloorHandle`, `Integration` → `UpdateLimit`). The two directories
  depend on each other, and `Tests/` doubles as a library of fixtures (E3).
- `UpdateLimit.lean` contains three `example`s: tests inside the limits.
- `NegativeFixpoint.lean` imports only Iris and holds in any consistent affine BI: it is a fact
  about BI, a candidate for upstream, and the one limit that is not about this package.
- The directory `Limits/` and the file `Model/Inv/Limits.lean` (on the critical path, M2) have one
  name for two things.
- 27 theorems of the directory have no user, which is as it should be: they are the results.

## 6.3 `Tests/`

59 files, 10,405 lines, in four directories that follow the layers.

| Directory | Files | Lines | `example`s | Named theorems | `#guard_msgs` | Files with no `example` | Files that another file imports |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Tests/Model/` | 19 | 2,533 | 183 | 71 | 0 | 7 | 8 |
| `Tests/ProgramLogic/` | 26 | 3,426 | 36 | 146 | 0 | 18 | 8 |
| `Tests/Interface/` | 12 | 3,410 | 68 | 38 | 251 | 7 | 6 |
| `Tests/HeapLang/` | 2 | 1,036 | 84 | 11 | 17 | 0 | 0 |
| | 59 | 10,405 | 371 | 266 | 268 | 32 | 22 |

Checks C16 to C20 are in [`checks/Check5.lean`](checks/Check5.lean) and
[`checks/c18-stored-update.sh`](checks/c18-stored-update.sh).

### What is strong

- The tests of rank inference (`Tests/Model/Ranks/RankInference.lean`) and of the worlds
  (`Tests/Model/Ghost/Worlds.lean`: four closed worlds at the rank order `Nat`, each run to
  `fupd_soundness`) are real evidence that the model does not depend on the ordinals.
- `Tests/Interface/Codes.lean` and `Printing.lean` pin what a user sees: the constructor each
  form of `code(…)` gives, the meaning found for it, how goals print, and the refusals with their
  messages. No other part of the package is specified this closely.
- The three demonstrations of `Tests/Model/Foundations/` (`Storage`, `TwoClaims`,
  `StoredUpdate`) are the smallest instances of the theory's three ideas, each under 210 lines,
  stated over every rank order.
<!-- STRONG-MORE -->

### E3 (major). `Tests/` is four things under one name

A file of `Tests/` is one of: a test (a mechanism on its smallest instance, which fails when the
mechanism changes), a fixture that other files import, a worked case that the documents cite as
the Lean side of the theory, or library content. The numbers:

- 32 of the 59 files contain no `example`: they are developments of named definitions and
  theorems (3,537 lines). In `Tests/ProgramLogic/` that is 18 files of 26.
- 22 files are imported by another file, and 27 import another test. The four directories are
  not independent either: `Tests/Interface/` imports `Tests/Model/Formula/Sums` and
  `Tests/ProgramLogic/Knowledge/Ambient`; `Tests/ProgramLogic/` imports `Tests/Model/Ranks/Omega`.
- `Limits/` imports three tests (four imports: `Tests/ProgramLogic/Formula/World` twice,
  `Tests/Model/Ghost/OneShot`, `Tests/Model/Formula/UpdateWorld`), and two tests import a limit
  (E12). `Tests/ProgramLogic/Formula/World.lean` has nine importers.
- The two documents of the theory cite declarations of `Tests/Model/` 40 times as the Lean side of
  a statement (`docs/two-foundations.md` 20, `docs/consistent-knowledge.md` 20), and the usage
  guide sends the reader to `Tests/Interface/Linking.lean`, `Var.lean` and `Extended.lean` for
  three things the interface is said to offer (E18).
- Library content that lives in a test:

  | Declaration | Where | What it is |
  |---|---|---|
  | `instance : Rank Nat` | `Tests/Model/Ranks/Naturals.lean` l. 15 | the only rank order besides the ordinals; a global instance, imported by the root module |
  | `OneShot` and its laws | `Tests/Model/Ghost/OneShot.lean` | a resource algebra Iris-Lean does not have; imported by a limit and two tests |
  | `hasRank_exists` | `Tests/Model/Ranks/Omega.lean` l. 26 | the instance at `ω` of a lemma that holds at every rank order: a family whose ranks are bounded by `s` has an existential of rank `s` (checked) |
  | `storedUpdate_seq` | `Tests/Model/Formula/ThirdParty.lean` l. 27 | a derived rule of stored updates, general in the theory |
  | `tok`, `tok_alloc`, `tok_exclusive`, `tok_update`, `fits_tok` | `Tests/Model/Ghost/BaseNames.lean` ll. 23–49 | `Lib/Token.lean` again, over every rank order and every value type, which the library is not |
  | `truth`, `truthValidity`, `truth_intro`, `truth_elim` | `Tests/Model/Formula/TruthLibrary.lean` | the template of a third party's library of claims, which the documents cite 11 times |
  | `defaultHandle_ne_weakenedHandle`, `not_fits_weakenedHandle` | `Tests/Model/Ranks/RankInference.lean` | a negative result (an invariant at two ranks is two invariants): a limit |

**Why it matters.** The owner's criterion is "only the theory … and minimal examples". The first
thing a reviewer does to see what the theory is, is to set `Tests/` aside. That breaks four files
of `Limits/`, the worked cases of both documents, the second rank order, and three sections of
the usage guide. `scripts/check-layers.py` allows all of it: the rows of `Tests/…` and `Limits/…`
are `(None, None)` (ll. 129–134).

**Recommendation.** Give each file one role.
1. Library content into the library: `Rank Nat` beside `Model/Tower/Rank.lean` (or in
   `Extensions/Model/Tower/`, see E14); `HasRank.exists_of_le` in `Model/Tower/HasRank.lean`;
   the one-shot algebra in `Lib/OneShot.lean`; `Theory.storedUpdate_seq` in
   `Model/Formula/Updates.lean`; `Lib/Token` stated over every rank order, which deletes `tok`.
2. Worked cases that a document cites into `Examples/` (a subdirectory for the model, with no
   program): `Foundations/Storage`, `TwoClaims`, `StoredUpdate`, `Formula/TruthLibrary`. The
   negative result of `RankInference.lean` into `Limits/Model/`.
3. Fixtures in files named as fixtures (`Tests/Fixtures/`, or one `Fixtures.lean` per
   directory): the worlds (`Formula/World`, `UpdateWorld`, `Ghost/Worlds`), the small libraries of
   claims (`facts`, `guard`, `refutations`, `flag`). `Limits/` imports the fixture or the example,
   never a test.
4. `scripts/check-layers.py`: no file outside `Tests/` imports `Tests/`; a test imports fixtures
   and the library only.

### E13 (major). Three tests of the model do not test what they say

**(a) The test of strata is vacuous.** `Tests/Model/Knowledge/Strata.lean` is the only file of
`Tests/Model/Knowledge/`, and both documents cite its theorem as the test of knowledge in strata
(`docs/two-foundations.md` ll. 435–436; `docs/consistent-knowledge.md` l. 1160). The upper
validity is `lower n ∧ ¬ G (n + 1)`, the docstring says of the upper knowledge that "it holds
only `0`", and the theorem is

```lean
theorem upper_zero {n : Nat} (h : Known true n) : n = 0
```

Nothing is known at the upper stratum: `⊤` is a generated knowledge, and the validity at `⊤` is
false everywhere. So `¬ Known true n` for every `n`, and the proof of `upper_zero` proves
`n = 17` as well (check C16: `upper_empty`, `upper_anything`). The test shows that a claim which
depends negatively on what is known is not known, which is a fact about `known` and needs no
strata. A repair is proved in the same check: with the upper validity
`lower n ∨ (n = 1 ∧ ¬ G 2)` the upper stratum knows exactly the claim `0` (`upper_iff`), and
the claim `1` is valid at what is known and is not known (`one_valid_not_known`), which is the
point of a robust reading: a consistent knowledge that is not a fixed point.

**(b) The demonstration of the combination proves the combination and does not use it.**
`Tests/Model/Foundations/StoredUpdate.lean` is the file the documents cite 15 times for "an
update that is stored in the invariant it opens". Its section "It can be stored" proves that the
stored update fits (`fits_update`, by `fits_known`) and gives the result to one instance
(`cellInterp_update_stratified`); `fits_updateAt` does the same at a cut. Nothing in the file
uses either: with the section and `fits_updateAt` removed (34 of 210 lines) and the import of
`Model/Combined/KnownFits` replaced by the cut, the file compiles (check C18). The cells, the run
of the stored update and adequacy are proved with the interpretation at a variable knowledge,
which needs no fitting. This is finding T2 at its source: the one place where the theory says
"here the two foundations meet" is a lemma with no consumer.

**(c) No refusal of the model is pinned.** `#guard_msgs` occurs 0 times in `Tests/Model/`. The 14
negative tests, all in `Ranks/RankInference.lean`, have the form

```lean
example : True := by
  fail_if_success have : HasRank … := inferInstance
  trivial
```

which passes for any error, a misspelt name included. Rank inference is where a user of the
model meets failures (a family of unbounded ranks, a `def` that hides the rank, a bound that is
not above the rank). None of the messages is shown to a reader, and none is protected.

**(d) Small.** `update_valid_true` (`StoredUpdate.lean` l. 193) is `Lattice.known_elim_true` at
one instance, under the heading "What cannot be had"; it is the only user of that lemma.

**Recommendation.** (a) Replace the validity by the one of C16 or state what holds
(`Known true n ↔ False`) and say so in both documents. (b) Either make the demonstration consume
the fitting (store the update natively: `invP N (update r c)` with its rank inferred, which is
what `fits_known` buys) or remove the section and say that the combination is not needed here.
(c) Pin each refusal with `#guard_msgs`, as `Tests/Interface/` does.

### E14 (major). The model's own user interface is specified by tests only

`Model/` offers an interface of its own: `invP N P` with the rank of `P` inferred, masks,
`fupd`, the numerals of the ordinals. Above the model nothing uses it: a user of `Sig` writes a
code, whose leaves need a rank and whose connectives are codes, so no rank of a compound
proposition is inferred there. By the census:

- of the 23 instances of `HasRank` in `Model/Tower/HasRank.lean`, 18 are reached by tests only
  (`sep`, `exists`, `or`, `forall`, `wand`, `bupd`, …), 2 by nothing (`bigSepM`, `bigSepS`), and
  3 by the user's side (`pure`, `ownM_base`, `bigSepL`); 7 of the 11 instances of `RankLe` and
  `RankEq` are reached by tests only;
- every declaration of the numerals in `Model/Inv/Ordinals.lean` (`NatLe`, `OrdNat` and their
  instances, `RankLe.of_ordNat`, `RankLe.le_omega`, `RankIn.of_omega`, `RankEq.of_ordNat`) is
  reached by tests only;
- `invP` occurs in `Model/Inv/Invariants.lean`, `Model/Formula/Invariants.lean`, `ProofMode/` and
  tests, and nowhere in `ProgramLogic/`, `HeapLang/`, `Lib/` or `Examples/`.

So `Ranks/RankInference.lean` (364 lines) and `Inv/Tower.lean` (175 lines) are not regression
tests of something the package uses. They are the only specification and the only use of an
interface. The same holds for the generality in the rank order: 29 files of `Model/` are stated
over `[Rank I]`; the only instance besides the ordinals is the one in
`Tests/Model/Ranks/Naturals.lean`; four test files state something at `Nat`; no level of the
formula layer is built at any rank order but `Ordinal.{0}` (and the data quantifiers ask
`I : Type (max d e + 1)`, `Model/Formula/Binders.lean` l. 64).

**Recommendation.** Decide whether the model with `invP` and rank inference is offered to users
without the formula layer, and say it in the README.
- If yes: `Rank Nat` and `HasRank.exists_of_le` into the library, one closed world of
  `Ghost/Worlds.lean` as an example outside `Tests/`, the refusals pinned (E13 c), and one level
  of the formula layer at `Nat` or a sentence that the layer is exercised at the ordinals only.
- If no: the connective instances, the numerals and `BoundLe` move to `Extensions/Model/Tower/`
  with their tests, and `Model/` keeps what the formula layer needs (this is M1 and M2 from the
  other side).

### E15 (medium). What the tests of the model do not test

- **Coinduction.** No file of `Tests/Model/` or `Limits/Model/` proves a claim by coinduction.
  No validity in `Tests/Model/` uses its injection argument, so no library of claims of the tests
  has claims that refer to one another. The rule that the author of a library of claims is given,
  `Theory.known_inject_cofix_map` (`Model/Formula/Theory.lean` l. 113), and
  `Theory.known_inject_cofix` (l. 127) have no user in the package. Self-reference, which is what
  the theory is about, is first exercised with a program. Check C17 is the missing test, in
  15 lines: a library whose claim `n` is valid when the claim `n + 1` is known; every claim of
  the chain is known and no finite unfolding proves it. Whichever statement of the rule survives
  T6 needs this test.
- **`iinv` at the model.** `Inv/Tower.lean`, titled "Invariants in the proof mode", opens every
  invariant by `imod invAt_acc …`. The tests of `iinv` at a bare `fupd` are in
  `Tests/HeapLang/ProofMode.lean`, in statements with no construct of HeapLang.
- **The core of `Model/Knowledge/`.** `Tests/Model/Knowledge/` holds the one file of E13 (a),
  which tests an extension. `Model/Knowledge/Cut.lean` is exercised by two lines of
  `Foundations/StoredUpdate.lean`; `Lattice.known_equiv_forall`, `Lattice.knownAt_top` and
  `Lattice.consistent_iff_exists_knownAt` by nothing.
- **Three main theorems.** `fupd_pure_keep`, `WithNative.storable_extend_iff` and
  `Code.native_handle` are in the list of main theorems (`scripts/Axioms.lean` ll. 45, 49, 90)
  and have no user and no test.

### E16 (minor). Repeated text in the tests of the model

About 250 lines. The larger items: the fixture `flag` with `hasRank_exists_flag` twice
(`Ranks/RankInference.lean` ll. 152–167, `Inv/Tower.lean` ll. 103–109); one nested-invariant
script three times in `Inv/Tower.lean` (ll. 47–55, 75–85, 124–135); the run of a closed world
twice in `Ghost/Worlds.lean` (ll. 58–73, 91–113); the library of pure facts in
`Formula/SmallWorlds.lean` and `Formula/Sums.lean`; a hand-written world of two slots in
`SmallWorlds.lean`, `ThirdParty.lean` and `Tests/ProgramLogic/Formula/MixedWorld.lean`; the check
"rank inference sees through the decoder" in four files; the comparison of numerals by structural
recursion in `Ranks/Naturals.lean` ll. 20–28 and `Model/Inv/Ordinals.lean` ll. 37–48.

The story "an update or a task stored in the invariant that it opens" is told four times, once
per layer (`Tests/Model/Foundations/StoredUpdate.lean`, `Tests/Model/Formula/UpdateWorld.lean`,
`Tests/ProgramLogic/Knowledge/StoredTask.lean`, `Examples/StoredTask.lean`), and no file names
the others. That repetition is by design; one sentence in each docstring would say so.

### E17 (major). The refusals: 19 of 54 messages are pinned, and the first mistake of a user has the worst one

`Tests/HeapLang/ProofModeErrors.lean` says in its docstring "pinned by their messages, one test
per refusal", and the usage guide says "`Tests/Interface/Codes.lean` pins each message" (l. 271).
By a search of each message over `Tests/`:

| Source | Errors a user can reach | Pinned by a test |
|---|---:|---:|
| `HeapLang/Tactics.lean` (the tactics) | 24 | 8 |
| `ProofMode/Cofix.lean` (`wp_cofix`) | 3 | 1 |
| `ProofMode/Namespaces.lean` (`solve_ndisj`) | 3 | 1 |
| `HeapLang/Sig/Triple.lean` (`wp_start`) | 1 | 0 |
| `HeapLang/Sig/Notation.lean` (the forms) | 13 | 3 |
| `ProofMode/CodeNotation.lean` (`code(…)`) | 10 | 6 |
| | 54 | 19 |

I ran the unpinned ones that a user reaches first. The ten of the notation are short and say
what to write ("a triple claim is written in `known(…)` or `known[G](…)`; a triple has `RET`: …").
Among the others, and among the pinned ones, these are not fit to publish:

1. **A proposition given to the rule that allocates an invariant.** The notation `inv N (l ↦ v)`
   takes the proposition; the rule `Sig.inv_alloc N (l ↦ v)` takes a code and answers

   ```
   error: icases: IntoWand type class synthesis failed with iprop(?_ ?_ ={?_}=∗[?_] inv N ?_) and l ↦
     hl_val(#0)
   ```

   in a tactic proof, which is how the rule is used in the package (31 times), and Lean's
   "Application type mismatch … `iProp ?_ ?_` … `Sig.Code ?_`" as a term. The remedy
   (`code(l ↦ v)` or `↑(l ↦ v)`) is in a comment of the test. This is the first rule a user
   applies. It is pinned four times as the expected behaviour (`Codes.lean` ll. 1006–1034,
   `Printing.lean` ll. 117–143); giving the signature (`(S := S)`) does not help (checked).
2. **`wp_pures` at a goal that is no weakest precondition**: "wp_finish: the goal iprop(P -∗ P)
   is not a weakest precondition of HeapLang" names a tactic the user did not call and a goal the
   user did not write (check C19; not pinned).
3. **`wp_cofix` at a total weakest precondition**: "… is not a telescope of universal quantifiers
   and wands that ends in a weakest precondition whose hypotheses are those of every
   configuration" (check C19; not pinned). The goal does end in a weakest precondition. What the
   user needs to read is that total correctness is proved by induction.
4. **A claim applied after `iinv`** (`Printing.lean` ll. 1124–1129). The goal is then the plain
   weakest precondition, where a claim does not run. The message shows the rule and the attempt
   at the last subexpression tried, with four metavariable numbers, and not the reason.
5. **`wp_apply` in general** appends the error of the last place tried, stated with a goal the
   user never wrote (`pwp β d J ⊥ E hl(#1) fun v => …`, `ProofModeErrors.lean` ll. 89–93);
   Iris-Lean's own message is the first line alone.

Three pins carry metavariable numbers (`Codes.lean` ll. 999, 1071; `Printing.lean` ll.
1125–1128) where four others set `pp.mvars false`; seven pin Lean's or Iris-Lean's own wording
("Application type mismatch", "failed to synthesize … Hint: …", "Tactic `assumption` failed"),
which changes with a release.

**Recommendation.** Make the code argument of `Sig.inv_alloc` and its relatives accept what the
notation accepts (an elaborator for the argument, or a custom error that names `code(…)`); reword
2 to 5; one test per message; then the two sentences are true. Where the text is Lean's, pin
the fact (`fail_if_success`, or `#guard_msgs (drop error)`) and keep the text in a comment.

### E18 (major). Six files of `Tests/Interface/` are the package's only examples of features, and three are written below the interface

| File | The only worked case of | Cited by | In the words of the interface? |
|---|---|---|---|
| `Var.lean` | a ghost constructor of the user (`ExtGF`) | guide ll. 589–590 | no: `Carrier`, `lift`, `repr`, `lift_repr`, `fits_pointsTo`, `own (F := VarF)`, `ownNamed_*`, `GhostIn`, `RankIn` |
| `Extended.lean` | an ask of the user (`extAsks`), a rank above `ω` (`rank`), a signature with three extensions | guide ll. 590, 628 | in part: `Claim.inject (F := facts) ⟨⟨φ⟩, nofun⟩`, `S.theory.known_inject_intro`, `pwp_wand` |
| `Linking.lean` | linking against a call specification | guide l. 712; README | no: `S.level.gwpAt G (incrSpec f) ⊥ ⊥ E …`, `CallSpec.gwp_call_le`, `gwp_mono_callSpec`, `CallSpec.pwp_close`, `gwp_of_empty` |
| `Saved.lean` | saved propositions and stored updates at a signature (`Sig.savedProp_*`, `Sig.storedUpdate_*`) | guide l. 346 | mostly |
| `Total.lean` | a total triple by induction | guide l. 425 | yes |
| `Adequacy.lean` | four of the six adequacy statements | — | yes |

By the census, `Sig.savedProp_alloc`, `Sig.savedProp_update`, `Sig.savedProp_update_halves`,
`Sig.storedUpdate_intro`, `Sig.storedUpdate_elim` and `Sig.wp_adequacy_pointsTo` are reached by
tests only; `ExtGF`, `extAsks` and `rank` are given a value in `Extended.lean` only. So three of
the five extension points of a signature, saved propositions and linking are documented by a
test, and for linking the test is the model's proof
(`Tests/ProgramLogic/Knowledge/Ambient.lean`) at the base of a signature: eight lines of
`iapply CallSpec.gwp_call_le (CallSpec.le_refl _)` and anonymous constructors for each call.

Three smaller things in the same files, each checked (C20):
- the docstring of `Extended.lean` and the guide (l. 590) say that the client at the rank above
  `ω` is closed; it is not, and the closing is one line;
- `evenCell` (`Extended.lean` ll. 108–110) is written `Code.existsData.{0} fun n => Code.sep …
  (Code.box …)`; `code(∃ n : Int, l ↦ hl_val(#n) ∗ □ known(factClaim (n % 2 = 0)))` is the same
  term by `rfl`;
- the instance `VarF.instUCMRA` (`Var.lean` ll. 29–30, "so that instance search does not take
  `VarF X` apart") is not needed: both files' signatures and closings elaborate without it.

**Recommendation.** For each feature decide whether it is published. If it is, it has an example
in `Examples/` written in the words of the interface, which for a ghost constructor, an ask and
linking means adding those words to `HeapLang/Sig/` (a spelling of "a proposition of rank `s` as
data" and of its round trip; "the claim of an ask" with its two rules; a weakest precondition
against a call specification with one rule for a call and one for closing). If it is not, it
leaves `Sig` and the guide. This is E9 with the evidence; with H1 it is the list of what the
interface still lacks.

### E19 (medium). A third of the tests of the interface are copies

`Tests/Interface/` and `Tests/HeapLang/` are 4,446 lines. By the reader's count about 1,300 of
them repeat something; I checked the three large items.

- **38 statement pins** (`Printing.lean` ll. 508–883, 376 lines): `#check @X` of 21 theorems of
  libraries, examples and tests and of 17 rules of the interface. What they protect — a statement
  prints in the notation with no term of the model — is shown by three of them. The rest fail
  when a binder is renamed or a statement is improved. They pin `[inst : Component (GenMap TokenR)
  S.Base]`, `autoParam (E ⊆ E') Sig.known_wp_triple._auto_1`, `{α : Type u_1}`. One pin is the
  only mention of its rule outside its declaration (`Sig.known_cofix_pure_step_triple`, H6).
- **48 pins of one mechanism** (`Codes.lean` ll. 577–857, 281 lines): the meaning found for a
  code through an abbreviation, for 15 forms × {one abbreviation, two, two with an argument}. The
  mechanism (the search for `Code.Means` unfolds an `abbrev`, and falls back to the default
  silently) does not depend on the form; each form's instance is pinned without abbreviation at
  ll. 160–206. Six cases would do.
- **Three proofs copied with traces** (`Printing.lean` ll. 890–1121, 232 lines):
  `Tests/Interface/Par.lean`'s proof line for line (its third copy in the package) and the spin
  lock's `tryAcquire_spec` and `acquire_spec`, the first in an idiom the library has left
  (`iinv … Hclose` and `imod Hclose`, where the library writes `iintro !> {$Hl}`). Each trace
  prints 9 to 14 lines of context for the 1 to 3 that are the point.

48 of the 132 pins of `Printing.lean` and 46 of the 117 of `Codes.lean` are compared with
`whitespace := lax`: in the files that pin printing, the layout of everything long is not pinned,
and the expected texts are wrapped by hand.

What the pins show about the interface itself: of the 17 rules of known claims that take the
meaning of a code (`HeapLang/Sig/Claims.lean`), six name the instance arguments `hp`, `hq`, five
name them `h` and six leave them anonymous; the pure step is a default argument
(`:= by pure_step`) in the six rules for one claim and an explicit premise in the three rules
for a family, which is why `Tests/Interface/ClaimFamily.lean` writes each program twice; a variable
bound in a code loses its name when the invariant is opened (`code(∃ f : Val, …)` gives
`∃ x, l ↦ x ∗ …`, `Printing.lean` ll. 1253–1274; the guide tells the user to name it in the
pattern); after `wp_cofix` the context holds `g' : Conf S.Base S.GF Exp Val → S.iProp` and
`hg : ∀ a, ⊥ a ⊢ g' a`, in the types of the model, which the guide does not mention.

**Recommendation.** Keep four statement pins, six abbreviation pins, and five traces on local
examples of ten lines with named binders (after `wp_start`, after `iinv`, after `wp_cofix`, after
`wp_apply` of a triple, after `Sig.known_intro_pure_step`). The two directories go from 4,446 to
about 3,000 lines and, with one test per message (E17), cover more.

<!-- TESTS-PROGRAMLOGIC -->
