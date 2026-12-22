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
| `TwoLocks` | 129 | ll. 26–39: `LockClient` closed at a second lock; the rest repeats `LockClient` | 14 lines into `LockClient`; `twoLockSig` (ll. 113–117) to `NestedLocks`, which uses it with `LockedCallback`; drop the rest |
| `CounterClient`, `ParClient`, `RwLockClient`, `ArrayClient` | 439 | clients of ported Iris-Lean libraries: nothing of this logic | tests |
| `ReadOnlyCell` | 60 | a law of the heap: nothing of this logic | test |

Ten files, about 1,400 lines, show every capability, against 19 files and 2,728 lines; and in the
order of the table they read as a course. `docs/two-foundations.md` §6 draws the same line: a case
study is a program at the interface closed from every state, a test is one mechanism on its
smallest instance. By that definition the four library clients, `ReadOnlyCell` and the fragments
`Callback.keep_*`, `Twice.tickClient`, `Twice.aboveClient`, the pair of `TaskQueue/Clients`,
`TwoLocks.twoLockClient` and `SentHandles.sendLock` are tests. The README's convention is that a
module has "its one idea"; `Twice` has four closed programs.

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
[`checks/c18-stored-update.sh`](checks/c18-stored-update.sh), checks C21 to C26 in
[`checks/Check6.lean`](checks/Check6.lean), check C27 in
[`checks/c27-world-by-sums.sh`](checks/c27-world-by-sums.sh).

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
- `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean` is the model of a test below the interface:
  a client verified against a call specification at any mask and with no handle, a library that
  keeps a private invariant in its own names, the two linked, and the result closed by adequacy,
  in 185 lines and with the tactics.
- Two negative tests are stated inside the logic and would fail if the logic were wrong:
  `HeapLangBasic.loop_twp_false` (the total weakest precondition of the diverging loop gives
  `False`, by induction: it fails if `twp` admits coinduction) and the examples of `Nested.lean`
  (`¬RankIn (max b r) (.rank b)`).
- The tests below the interface are stated at every base, ghost state, label family, bound and
  decoder, which is the generality the library claims and the interface cannot show.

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

**Recommendation.** (a) Replace the validity by the one of check C16 or state what holds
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
  with their tests, and `Model/` keeps what the formula layer needs (this is A2, seen from the
  tests).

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
per refusal", and the usage guide says "`Tests/Interface/Codes.lean` pins each message" (l. 272).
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

   in a tactic proof, which is how the rule is used in the package (21 of its 26 uses), and Lean's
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

What the volume does not buy: no test runs `wp_if_true`, `wp_if_false` or a unary operation (no
program of the package has one), `wp_unop`, `wp_binop` and `wp_case` run only inside `wp_op` and
`wp_match`, the allocation of an array at the total weakest precondition is never run (it works:
checked), and the tests of the interface apply 4 of the 15 rules of known claims (the reader's
count).

**Recommendation.** Keep four statement pins, six abbreviation pins, and five traces on local
examples of ten lines with named binders (after `wp_start`, after `iinv`, after `wp_cofix`, after
`wp_apply` of a triple, after `Sig.known_intro_pure_step`). The two directories go from 4,446 to
about 3,000 lines and, with one test per message (E17), cover more.

### E20 (major). Five tests of the program logic do not need the rule they are the test of

`Tests/ProgramLogic/` has no `#guard_msgs` and 36 `example`s; its 146 named theorems are small
developments. For the rules of the five rows below, all but the last among the README's main
theorems, the test is the only application in the package or the example the documents give, and
it applies the rule where a plainer rule does.

| Rule | Its one application | What the application shows | Check |
|---|---|---|---|
| `Theory.withdraw`, `Theory.deposit` (replacement with bridges) | `Formula/Decorator.lean` ll. 90–106, `withdraw_wp` and `deposit_wp`, each under a hypothesis called a bridge | the bridge of `withdraw_wp` is false: at `f := λ _, !#l` it is what `Limits/ProgramLogic/PlainNotKnownTask.not_known_of_plain` refutes, so the theorem applies to nothing. The bridge of `deposit_wp` at `f` holds exactly when the output claim is known from nothing, and then the conclusion holds of anything | C21 |
| `CallSpec.pwp_close_union` (two specifications closed together, the second against the first) | `Knowledge/Mutual.lean` ll. 100–118, `parity_close` | neither part takes its step against the other (both steps are steps against `∅`, weakened), so `CallSpec.pwp_close` at the union proves the statement | C22 |
| `Claims.valid_of_fupdLe` (a first step imported from another bound, decoder, mask and specification) | `Mutual.even_valid`, `odd_valid`, which `docs/two-foundations.md` gives as the example of the rule | applied at the same bound, decoder, mask and postcondition, with `J₀ := ∅`: the statement is the monotonicity of a step in its call specification | C22 |
| `CallSpec.pwp_link` (linking with a hidden library) | `WeakestPre/HiddenLibrary.lean` l. 173 | a good test (above), in the simplest case: the residual specification is `∅`, so the side condition that distinguishes linking from closing (`CallSpec.Frames`) is `Frames.empty`. `Frames.union`, `Frames.family`, `Frames.sep_spec` and the main theorem `gwp_mono_callSpec_persistent` have no user | census |
| `gwp_bind_guarded` (a return to the head of a loop under the hypothesis of coinduction) | `WeakestPre/BackEdge.lean`, "a test of `gwp_bind_guarded`" | the hypothesis asks that `e₀`, not a value, returns only values `v` with `ctx (ofVal v) = ctx e₀`; at an injective context (every evaluation context of HeapLang) there is no such value, the program never returns, and the plain bind proves the statement. The docstring concedes "no `e₀` here returns". The rule is exercised, with programs that return, by the four tactic lemmas that apply it | C26 |

Around these:
- **No bridge is proved in the package.** The other applications of replacement are at polarities
  that need none (`Formula/CellList.lean` ll. 50, 54; `Knowledge/Replacement.lean` ll. 28, 41),
  where the conclusion is monotonicity with `known_plain`, or under an assumed bridge
  (`Knowledge/Replacement.lean` l. 32). The library's supplier of bridges,
  `Claims.plain_known_of_fupdLe` (a main theorem), has no user. It does supply one: at the family
  of `Knowledge/Ambient.lean`, whose decoder and conditions do not read the knowledge, a wand
  between two claims is deposited with nothing assumed (check C24). `Moves.comp` (a main theorem)
  is applied nowhere.
- **`CallSpec.pwp_close_family`** has no application at all; its row in the document's table has
  no example.
- **Two statements are conditional on a world that no file provides.** `HeapLangBasic.par_pwp`
  (ll. 149–152) takes the interpretation `D`, the labels `c` and the meaning of the labels `hc`
  as hypotheses and has no instance; `Tests/Interface/Par.lean` proves the same program closed.
  `HeapLangBasic.load_safe` concludes `Adequate (load l) σ …`, a statement about executions,
  under a ghost state and a decoder that the caller must supply.

**Why it matters.** With E13 (the model) this makes eight tests whose statement is weaker than
its title. For a reviewer of the theory the consequence is sharper than for the tests: replacement
with bridges, staged closing and linking against a residual specification are presented as
results (the README's list; the tables of positions and of linking in `docs/two-foundations.md`)
and have no instance in which the hypothesis that makes them results does work.

**Recommendation.** For each rule: an instance that needs it, or the rule leaves the list of
main theorems (and, for the rules of `Extensions/`, X5 decides whether it stays in the package).
Concretely: a deposit with a proved
bridge (check C24) in place of the assumed ones; `odd` as a wrapper that calls `even` for
`pwp_close_union`; a second library linked after the first for `Frames`; delete `BackEdge.lean`
or replace it by a loop whose body returns; state `par_pwp` with `invP` and close it, or keep the
interface's test.

### E21 (major). The tests below the interface are the last users of a layer, and repeat the case studies

**The claims layer.** `ProgramLogic/Knowledge/` is on the critical path. Its second half (what is
known for a family of claims: `Claims.Generated`, `known`, `known_intro`, `known_cofix`,
`known_cofix_map`, `known_consequence`, `known_le_known`, `tknown…`, all of `Positions.lean`,
`AtRank.fits_known`) is used by the eight files of `Tests/ProgramLogic/Knowledge/`, by two files
of `Limits/` and by one extension. Nothing in `HeapLang/`, `Lib/`, `ProofMode/`, `Examples/` or
`Tests/Interface/` uses it: the formula layer takes from `Claims` the validity, the licence and
the closing lemmas, and states what is known again (T6). The one statement that connects the two
routes, `Formula.callsView_known` (`ProgramLogic/Formula/CallsAlone.lean` l. 69: "a library
written over a family of claims runs on the calls alone"), has no user and no test. Within the
half, 14 statements are used by nothing, tests included: `known_of_fupdLe`,
`plain_known_of_fupdLe`, `negative_elim`, `mixed_intro`, `mixed_elim`, `known_gwp_fupdLe`,
`pwp_of_claim`, `valid_of_wpPre`, `tknown_cofix`, `tvalid_elim`, `withdraw_persistent`,
`deposit_persistent`, `Generated.positive`, `Generated.negative`.

Total correctness is tested at one layer each: the total claims of a family (`Claims.tknown`,
`tknown_intro`, `tknown_total`) by `Knowledge/KnotFactorial.lean` alone, and the total calls of
the formula layer (`ProgramLogic/Formula/TotalCalls.lean`) by no test below the interface; they
are reached through `Sig.known_twp…` by one library and one case study
(`HeapLang/Lib/LandinsKnot.lean`, `Examples/EvenOdd.lean`), and `Tests/Interface/Total.lean`
names no total claim (T4; H20 for what the library's use is worth).

So the question these eight files put is about the theory: is `Claims.known` published? If it
is (the documents present it as the general statement, `docs/consistent-knowledge.md` §2), it
wants one test in which a result proved for a family of claims arrives at a formula world through
`callsView_known`, and its tests closed (below). If the formula layer is the route, the half and
its tests go together and `ProgramLogic/Knowledge/` shrinks to what `Calls.lean` uses.

**The same stories at two or three layers.** No file says which other file tells its story.

| Story | Below the interface | At the interface |
|---|---|---|
| the callback that stores itself (`exchange`, `skip`, `demo`) | `Knowledge/Callback.lean`; `Formula/Client.lean` | `Examples/Callback.lean` |
| a task stored in the cell it opens | `Knowledge/StoredTask.lean` | `Examples/StoredTask.lean` |
| factorial by Landin's knot | `Knowledge/KnotFactorial.lean` | `HeapLang/Lib/LandinsKnot.lean`, `Examples/LandinsKnot.lean` |
| a library against an operation, closed | `Knowledge/Ambient.lean`; `Formula/Ambient.lean` | `Tests/Interface/Linking.lean` (a copy, E18) |
| `par`, `countdown`, `load`, the diverging loop | `WeakestPre/HeapLangBasic.lean` | `Tests/Interface/Par.lean`, `Total.lean`, `Adequacy.lean`; `HeapLang/Lib/Diverge.lean` |

What only the lower versions have is real and should be what they are kept for: a label family
that is not a formula's, with no native label (`StoredTask`); the two routes of storage on one
body with the ghost state allocated (`Callback.both_routes`, `save_both`: the only application of
`storable_and_fits_known`, which is the pair of its two hypotheses at what is known, chapter 2;
`CallbackDecoder.lean` is the only application of `same_known_of_fitsAll`, T2);
the laws of the heap applied without the tactics; a statement at every theory with the calls,
instantiated at three worlds (`Client`, `Link`, `MixedLink`).

**Half of the files about programs stop before a closed statement.** Twelve statements in ten
files end in `Adequate` or in termination. Ten files that are about programs have none:
`Formula/Positions`, `Decorator`, `CellList`, `PrivateReader`, `Knowledge/StoredTask` (both
theorems assume the handle of the cell, and the file never allocates it), `Callback` (declares
`demo` at l. 32 and never verifies it), `Mutual` (closes two specifications for an arbitrary
program and gives none), `Ambient`, `Linking` (assumes the claims it starts from),
`WeakestPre/BackEdge`. `KnotFactorial.main_total` proves `#120` and concludes termination only.
The package's own definition of a test is "one mechanism of a layer on its smallest instance";
an entailment between hypotheses has no instance.

**Recommendation.** Decide the claims layer (with T6 and X5). Keep below the interface what the
interface cannot say, one file per mechanism, each ending in a closed statement and each naming
its case study; drop the lower copy where it adds nothing (`HeapLangBasic` sections 4 and 6,
`Formula/Client.demo_closed`, `Tests/Interface/Linking.lean`).

### E22 (medium). The worlds of the formula tests are assembled by hand, and library content sits in them

- **Three worlds by hand.** `Formula/World.lean` (ll. 27–122), `MixedWorld.lean` (ll. 24–91) and
  `Link.lean` (ll. 63–138) each write a slot type, the fragments by cases, the memberships as
  `⟨slot, rfl⟩`, the algebras by cases and the installations as `⟨rfl⟩`. `docs/two-foundations.md`
  (ll. 1219–1223) says of exactly these lines that a world of sums "writes none of these lines",
  and the interface (`stdNodes`, `stdAlgebras`) and `Tests/Model/Formula/Sums.lean` do it so. No
  file of `Tests/ProgramLogic/` uses `⊕ₛ`. Checked (C27): `World.lean` by the sums elaborates with
  `Handles level` found by instance search and its three examples unchanged; in a copy of the
  package the seven tests and three limits that use it build unchanged, and only `MixedWorld`,
  which takes its `Bool` slots, wants the same rewrite. `MixedWorld` may stay as the one case by
  hand that the document quotes; `Link.lean`'s point (a third party's fragment is one more
  summand) is made by a sum.
- **A fitting lemma of the library is an instance in a test.** A theory of the calls against a
  call specification `J` asks `J.PreservesFits`. The library has the instances for `∅` and `∪`
  (`ProgramLogic/WeakestPre/Fits.lean` ll. 51–57) and none for `CallSpec.triples`, with which
  every specification of the package is written; `Formula/Ambient.lean` ll. 32–34 proves it for
  one specification. Every other theory of the package, the interface's included, is against
  `∅`: with the library alone a user cannot instantiate "a theory against an ambient
  specification" at any other. The general statement is three lines (check C25).
- **A test declares into the library's namespace.** `Formula/Link.lean` ll. 45–59 declares
  `Formula.Code.and` and `Formula.Code.read_and` "as the pattern of a third party's fragment"
  (an exception listed in the README): importing the test changes what `Code.and` means.
  `Tests/Model/Formula/Sums.lean` shows the pattern in its own namespace (`guard`).
- **Tests of the model under `Tests/ProgramLogic/`**: `Formula/NativeLeaves.lean` (no program;
  readings of a level), `Knowledge/CallbackDecoder.lean`, `HeapLangBasic.stored_update_run`
  (omits the language; the only test of `invAt_alloc_dep` and `invAt_of_tagAt`).
- **The style of before the tactics.** 36 applications of a law of the heap by `iapply` in 11
  files (`wp_bind; iapply gwp_load $$ Hl; iintro Hl`) and no `wp_apply`, while `HiddenLibrary.lean`
  shows that `wp_alloc`, `wp_load`, `wp_store` and `iinv` work at `pwp β (dec D) J ⊥ E`. In
  `HeapLangBasic.lean` the raw laws are the subject; elsewhere they are noise.

**Recommendation.** One fixture with the HeapLang world of the calls built by sums and the level
above it (with E3); `CallSpec.PreservesFits` for `triples` and `family` in the library; `and` in
the test's namespace; the three model tests to `Tests/Model/`; the tactics where the law is not
the subject.

### E23 (minor). Names and citations in the tests of the program logic

- "Link" names four things: instantiating a client proved at an abstract level (`Formula/Link`,
  `MixedLink`), a lower family known in the family above (`Knowledge/Linking`, by
  `Claims.known_le_known`), `CallSpec.pwp_link` (`WeakestPre/HiddenLibrary`), and
  `CallSpec.pwp_close` at a signature (`Tests/Interface/Linking`). The README uses the word for
  `pwp_link` only.
- `Formula/Client.exchange_safe` and `Link.exchange_safe` are the safety of `demo`; "counter" is
  three different programs in `WeakestPre/`; `Formula/World.lean` says "formula tier", the only
  use of the word; `Nested.lean` says "predicativity limit", likewise.
- `Formula/Positions.lean` has two named theorems with one statement (`wrapper_run_plain`,
  `wrapper_run_known`, ll. 68–75), kept by two entries of `scripts/naming-allow.txt`; neither name
  is used. Two `example`s under one comment need no exception.
- `docs/two-foundations.md` cites tests for what they do not show: `Mutual.even_valid` for
  `Claims.valid_of_fupdLe` and `Mutual.parity_close` for the staged closing (E20);
  `Examples.EvenOdd.parity_known` and `Examples.Reentrant.step_known` under
  `Claims.known_cofix_map`, which they do not apply (they apply the interface's rule, a copy at
  the formula layer).

## 6.4 `Tests/` file by file

Every file with its role and a verdict. The declarations are in
[`declarations/tests.md`](declarations/tests.md); five files hold `example`s only and have no row
there (`Model/Inv/Namespaces`, `ProgramLogic/Formula/MixedLink`, `ProgramLogic/Knowledge/Replacement`,
`Interface/Printing`, `HeapLang/ProofModeErrors`).

| File (under `Tests/`) | Lines | What it is | Verdict |
|---|---:|---|---|
| `Model/Ranks/Naturals` | 34 | library content: `instance : Rank Nat` and two numerals; no test | move to the library (E3, E14) |
| `Model/Ranks/Omega` | 33 | two lemmas at `ω` that three tests use; no test | move: the general lemma into `Model/Tower/HasRank.lean` (E3) |
| `Model/Ranks/RankInference` | 364 | the regression table of rank inference at `Nat`, the ordinals and an abstract order; 14 negative tests | keep; pin the refusals by message (E13c); the negative theorem to `Limits/` (E3) |
| `Model/Inv/Tower` | 175 | invariants allocated, nested and opened through the lemmas, across `ω` | keep; the title says "in the proof mode" and no `iinv` is used (E15) |
| `Model/Inv/Namespaces` | 60 | namespaces and `solve_ndisj` at the model | keep |
| `Model/Ghost/OneShot` | 90 | a resource algebra with nine facts; imported by two tests and a limit | move to `Lib/` (E3) |
| `Model/Ghost/BaseNames` | 96 | ghost names in the base; a second token library | keep the test; merge the token into `Lib/Token` (E3) |
| `Model/Ghost/Worlds` | 194 | four closed worlds at `Nat`, each run to soundness | keep (the evidence that the model does not need the ordinals) |
| `Model/Ghost/Saved` | 173 | saved propositions at `Nat`; the development `AuthPtr` | decide with M3 |
| `Model/Ghost/Libraries` | 169 | the five libraries of `Lib/` in one base, under invariants | keep; it tests `Lib/`, not the model (X4) |
| `Model/Foundations/Storage` | 110 | worked case: stratification alone | move to the examples of the model (E3) |
| `Model/Foundations/TwoClaims` | 37 | worked case: knowledge alone | move (E3) |
| `Model/Foundations/StoredUpdate` | 210 | worked case: the two together | move; decide the fitting section, which nothing uses (E13b, T2, check C18) |
| `Model/Knowledge/Strata` | 44 | the one test of knowledge in strata | repair: the tested stratum is empty (E13a, check C16) |
| `Model/Formula/TruthLibrary` | 67 | the template of a third party's library of claims; no `example` | move to the examples of the model (E3) |
| `Model/Formula/SmallWorlds` | 181 | instance search, injections, a toy theory, quantifiers over data | keep |
| `Model/Formula/Sums` | 248 | the test of sums; three one-fragment libraries that `Tests/Interface/Extended.lean` imports | keep; the libraries to a fixture (E3) |
| `Model/Formula/UpdateWorld` | 121 | the smallest world with stored updates; imported by a limit | keep the tests; the world to a fixture (E3) |
| `Model/Formula/ThirdParty` | 127 | two libraries of claims in one theory; `storedUpdate_seq` | keep; the lemma to the library (E3) |
| `ProgramLogic/Formula/World` | 140 | fixture: the world of seven tests and three limits, assembled by hand | move to a fixture; build by sums (E3, E22, check C27) |
| `ProgramLogic/Formula/NativeLeaves` | 166 | readings of a level; no program | move to `Tests/Model/Formula/` (E22) |
| `ProgramLogic/Formula/Client` | 135 | `Examples/Callback.lean` at every theory with the calls; closed | decide: keep for what it adds and say so (E21) |
| `ProgramLogic/Formula/Link` | 196 | the client at a second world; declares `Formula.Code.and` | keep; the world by a sum, `and` in its own namespace (E22) |
| `ProgramLogic/Formula/MixedWorld` | 124 | fixture: a world with calls and stored updates, by hand | keep as the one world by hand that the document quotes (E22) |
| `ProgramLogic/Formula/MixedLink` | 35 | the client at the mixed world: two `example`s | merge into `Link.lean` |
| `ProgramLogic/Formula/Integration` | 137 | the only program proof that runs a stored update; closed; two limits | keep; the two limits to `Limits/` (E12) |
| `ProgramLogic/Formula/CellList` | 59 | replacement at a positive polarity over a list of cells | keep; it is monotonicity, say so (E20) |
| `ProgramLogic/Formula/Positions` | 105 | the table of positions on a wrapper; not closed | keep; close it; one statement has two names (E21, E23) |
| `ProgramLogic/Formula/Decorator` | 189 | replacement with bridges on a decorator | drop the two bridged theorems (E20, check C21); keep the program part |
| `ProgramLogic/Formula/PrivateReader` | 78 | fixture of `ImportReader`: a reader with a private invariant, in a world that is not a formula's | keep |
| `ProgramLogic/Formula/ImportReader` | 140 | import into the level above; closed; the level above is a fixture of `Formula/Ambient` | keep (the convincing test of `import_plain`) |
| `ProgramLogic/Formula/Ambient` | 168 | a theory against an ambient specification; `import_known`; closed twice | keep; the fitting instance to the library (E22, check C25) |
| `ProgramLogic/Knowledge/StoredTask` | 145 | a task stored in the cell it opens, at the claims layer; never allocated | decide with the claims layer (E21) |
| `ProgramLogic/Knowledge/KnotFactorial` | 191 | total claims of a family: the only test of `Claims.tknown` | decide with the claims layer; the closing drops the result (E21) |
| `ProgramLogic/Knowledge/Callback` | 185 | the two routes of storage; the callback at the claims layer, not closed | keep the two routes; decide the rest (E21) |
| `ProgramLogic/Knowledge/CallbackDecoder` | 64 | two decoders that know the same; no program | move to `Tests/Model/` (E22) |
| `ProgramLogic/Knowledge/Mutual` | 187 | two parts that call each other, as operations and as claims; no client | restate: both rules are applied where they are not needed (E20, check C22) |
| `ProgramLogic/Knowledge/Ambient` | 139 | a library against an operation, closed against the calls; fixture of three files | keep (the original of `Tests/Interface/Linking.lean`) |
| `ProgramLogic/Knowledge/Linking` | 101 | a lower family known above; a consequence; from assumed claims | decide with the claims layer; start the chain (E21) |
| `ProgramLogic/Knowledge/Replacement` | 50 | three `example`s of the position rules as cases of replacement | keep; a bridge is assumed (E20, check C24) |
| `ProgramLogic/WeakestPre/HeapLangBasic` | 247 | the laws without the tactics, coinduction, "no `twp` of a loop"; three programs redone at the interface | keep sections 1 to 3; merge the rest (E20, E21) |
| `ProgramLogic/WeakestPre/BackEdge` | 49 | "a test of `gwp_bind_guarded`" with no instance | drop (E20, check C26) |
| `ProgramLogic/WeakestPre/HiddenLibrary` | 185 | linking with a hidden library; closed | keep (the model of a test); add a second library (E20) |
| `ProgramLogic/WeakestPre/Nested` | 97 | the rank of a weakest precondition stored in an invariant; negative examples | keep |
| `ProgramLogic/WeakestPre/OrdinalHeap` | 114 | an invariant of rank `ω` on a program; closed | keep; say that the marks are artificial |
| `Interface/Adequacy` | 95 | four of the six adequacy statements | keep; the helpers beside the statements (E18) |
| `Interface/ClaimFamily` | 67 | a family of triple claims known together: the only use of its rule | keep (E5a for why the bodies are written twice) |
| `Interface/Codes` | 1086 | the forms of `code(…)`, their meanings, the refusals | keep; 48 pins of one mechanism to 6; one test per message (E17, E19) |
| `Interface/Extended` | 195 | three extended signatures: the only values of `extAsks`, `rank`; a closing missing | decide (E18, check C20) |
| `Interface/Iterate` | 66 | a triple of the argument applied under the hypotheses of coinduction | keep |
| `Interface/Linking` | 82 | `Tests/ProgramLogic/Knowledge/Ambient.lean` at the base of a signature | drop, or an example once the interface has the words (E18) |
| `Interface/Lock` | 46 | two derived rules of `Lock` with no user; no test | decide: into `HeapLang/Lib/Lock.lean` or remove |
| `Interface/Par` | 79 | a cell shared with a forked thread through an invariant | keep |
| `Interface/Printing` | 1407 | how forms, statements and goals print | keep; 38 statement pins to 4, three copied proofs to five small traces (E19) |
| `Interface/Saved` | 102 | saved propositions and stored updates at a signature: the only users of their rules | decide with M3 (E18) |
| `Interface/Total` | 54 | a total triple by induction | move to `Examples/` (E18) |
| `Interface/Var` | 131 | a ghost constructor of the user, in the words of the model | decide; the library part to `Lib/` or `Examples/` (E18) |
| `HeapLang/ProofMode` | 854 | the tactics at `gwp`, `pwp` and `twp` on small programs | keep; add the tactics that no test runs (E19) |
| `HeapLang/ProofModeErrors` | 182 | refusals of the tactics, pinned | keep; one test per message (E17) |
