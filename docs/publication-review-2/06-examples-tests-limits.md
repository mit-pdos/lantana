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

<!-- TESTS -->
