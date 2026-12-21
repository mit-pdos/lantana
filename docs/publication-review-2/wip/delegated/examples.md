# Review notes: the case studies, `no-step-index/NoStepIndex/Examples/`

Reader's notes for the lead. Scope: the 19 files of `Examples/` (2,728 lines), every line read.
Paths below are relative to `/work/wt/lantana-publication-review-2/no-step-index/NoStepIndex/`
unless they start with `docs/` or `README` (then relative to the worktree root or to
`no-step-index/`, as named).

Read for orientation, in full unless a range is given: `no-step-index/README.md`,
`docs/no-step-index-usage.md`, `docs/naming.md`, `docs/two-foundations.md` (lines 1-140, 359-1371,
1608-1933), all seven files of `HeapLang/Sig/`, `HeapLang/Basic.lean`, and of `HeapLang/Lib/`:
`Lock`, `SpinLock`, `LandinsKnot`, `Par`, `TaskQueue`, `LockedQueue`, `Mailbox` (lines 1-130),
`RwLock`; outlines of `Counter`, `Array`, `Spawn`, `TicketLock`. Tests read in full for overlap:
`Tests/Interface/{Lock,Par,ClaimFamily,Total,Iterate,Saved,Extended,Linking}.lean`; module
docstrings of the other `Tests/Interface/*` and of
`Tests/ProgramLogic/Knowledge/{Callback,StoredTask,KnotFactorial,Mutual}.lean`,
`Tests/ProgramLogic/Formula/Client.lean`.

Lean was not run (rule 4). Every "unused" below was checked by
`grep -rn NAME no-step-index/NoStepIndex no-step-index/scripts`; what a grep cannot settle is
under "To verify with Lean".

Words used below, so that the notes stand alone:

- *signature* `S : Sig`: the user's choice of ghost state, extra formula nodes and rank; `heapSig`
  is the standard one, `heapSig (ExtRes := R)` adds the resource algebra `R`.
- *code* `p : S.Code`: a formula (syntax) for a proposition, written `code(…)`; it *means* a
  proposition at each knowledge `G` (`[p.Means P]`, found by instance search). Invariants and lock
  resources are given as codes; this is what replaces the later of Iris.
- *claim* `c : S.Claim`: a datum such as "the program `e` runs safely"; `known(c)` says that the
  logic's knowledge holds it, `known[G](c)` that the knowledge `G` does. A claim is *known* from a
  pure step of its program and a proof of the reduct (`Sig.known_intro_pure_step`), with the claim
  itself as hypothesis in the coinductive form (`Sig.known_cofix_pure_step`), or a whole family
  together (`Sig.known_cofix_map_pure_step`).
- *generated knowledge*: a knowledge `G` with `[S.Generated G]`, at which known claims may be used.
  A triple written `{{ P }} e {{ … }}` holds at every knowledge; `{{ P }} e @ G ; E {{ … }}` names
  one.
- *closed*: `Sig.triple_adequacy h σ : Adequate e σ φ`, for every initial state `σ`: the program
  does not get stuck, and a value it returns satisfies `φ`.

---

## 1. `Examples/LockClient.lean` (168 lines)

**Purpose.** Two programs written against the class `Lock S` (any lock, any signature).
`counterClient` shares a cell holding 0 or 1 between a forked writer and the main reader.
`callbackClient` shares a cell holding a closure together with a claim that the closure runs
safely; a forked thread takes the closure out and runs it under the lock. Both are closed at the
spin lock. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-5 | import | `Lib.SpinLock`, `Sig.Adequacy`, `Sig.Standard` | | remove 4-5 | both arrive with `Lib.SpinLock` (→ `Lib.Lock` → `Sig.Triple` → `Sig.Printing` → `Sig.Notation` → `Sig.Claims` → `Sig.Adequacy` → `Sig.Standard`), all `public import` |
| 19-24 | open | six `open` lines | | merge | the same five lines open 15 of the 19 files (cross-file F3) |
| 26 | variable | `{S : Sig}` | | keep | |
| 31 | abbrev | `cellBody c` | code: the cell `c` holds an integer that is 0 or 1 | merge | same body as `SentHandles.bitCode` (`SentHandles.lean:46`) and `Tests/Interface/Par.lean:31 parBody`; the only code of `Examples/` written with `↦#` |
| 35 | def | `counterClient S [L]` | program: a forked thread stores 1 under the lock, the main thread reads under the lock | rename | it is not a counter, and `Examples.CounterClient.counterClient` (`CounterClient.lean:30`) is another program |
| 44 | theorem | `counterClient_spec` | at every lock and every knowledge the program returns 0 or 1 | keep | 31-line proof, Iris's script |
| 81 | abbrev | `runs f` | claim: the call `f #()` is safe from the full mask, with postcondition `True` | move | defined three times in `Examples/` and once in `Tests/` (finding 2) |
| 85 | abbrev | `callbackCode c` | code: `c` holds some closure `f` and a claim that `f` runs (not under `□`: usable once) | keep | the definition the file is about |
| 89 | def | `idle` | `λ _, #()` | merge | = `Callback.skip` (`Callback.lean:34`) = `LockedCallback.skip` (`LockedCallback.lean:39`) |
| 92 | def | `alloc` | `λ _, ref(#1)` | keep | |
| 96 | def | `callbackClient S [L]` | program: a forked thread swaps `idle` in and runs what it found, under the lock; the main thread stores `alloc` | keep | |
| 104 | theorem | `known_idle` | it is known that `idle` runs | merge, rename | third copy of the same 5-line proof (`Callback.lean:71`, `LockedCallback.lean:80`); every other example names it `X_known` |
| 110 | theorem | `known_alloc` | it is known that `alloc` runs | rename | `alloc_known` |
| 116 | theorem | `callbackClient_spec` | at every lock and every generated knowledge the program is safe (postcondition `True`) | keep | |
| 153 | abbrev | `lockSig` | the standard signature with the spin lock's tokens | move | the same signature is defined again as `arraySig` (`ArrayClient.lean:125`) and `queueSig` (`TaskQueue/Closed.lean:27`); `SentHandles` imports it from here |
| 155 | instance | (anonymous) `Lock lockSig` | the spin lock | move | with `lockSig` |
| 157 | theorem | `counterClient_adequate` | closed from every state: the result is 0 or 1 | keep | listed in README "Main theorems" |
| 161 | theorem | `callbackClient_adequate` | closed from every state: safe (`fun _ => True`) | keep | not listed in the README; named in `docs/two-foundations.md` §6 "What to read" |

**Findings.**

1. **minor** — The README and the theory document point at different theorems of this file.
   README "Main theorems" lists `LockClient.counterClient_adequate`; `docs/two-foundations.md` §6
   "What to read" names `callbackClient_spec` and `callbackClient_adequate`. Only the second shows
   anything Iris needs a later for: `LockClient.lean:85-86`
   `abbrev callbackCode (c : Loc) : S.Code := code(∃ f : Val, c ↦ f ∗ known(runs f))`, a lock
   resource that speaks of the safety of a stored program. The first is the textbook lock client.
   Recommendation: list `callbackClient_adequate` in the README (or both), and say in the docstring
   which of the two is the point.
2. **minor** — `runs`, the unit thunk and its claim are redefined here.
   `LockClient.lean:81-82` `abbrev runs (f : Val) : S.Claim := S.callClaim ⊤ hl(&f #()) fun _ => code(True)`
   is word for word `Callback.lean:49-50` and `LockedCallback.lean:66-67` (and
   `Tests/Interface/Saved.lean:32`). `idle` (l.89) is `Callback.skip`; `known_idle` (l.104-108) is
   `Callback.skip_known` (l.71-75). `docs/naming.md` §1: "One fact has one name". Recommendation:
   one definition in a library file (see cross-file F2).
3. **minor** — `counterClient` is misnamed: `LockClient.lean:35`
   `def counterClient (S : Sig) [L : Lock S] : Exp`; the program stores 1 and reads, nothing
   counts, and `CounterClient.lean:30 def counterClient : Exp` is the client of the monotone
   counter. A reader of the README sees `LockClient.counterClient_adequate` beside a file called
   `CounterClient.lean`. Recommendation: `cellClient` (with `cellBody`).
4. **nit** — `known_idle`, `known_alloc` (l.104, 110) against `skip_known`, `exchange_known`,
   `parity_known`, `step_known`, `twice_known`, `tick_known`, … in every other example. Rename to
   `idle_known`, `alloc_known`.
5. **nit** — `c ↦# n` (l.32) where the other examples write `c ↦ hl_val(#n)`
   (`SentHandles.lean:47`, `NestedLocks.lean:67`); in `Examples/` the notation `↦#` occurs here and
   at `Twice.lean:114` only. One spelling.
6. **nit** — l.4-5 redundant imports (see inventory).
7. **nit** — `callbackCode` stores `known(runs f)` (one use), `Callback.taskCell` stores
   `□ known(runs f)` (`Callback.lean:53`). Both are right for their programs, but nothing in either
   file says that a claim is not persistent by itself and that the `□` is a choice. One sentence in
   the docstring of `callbackCode` ("without `□`: the thread that takes the closure takes the
   claim") would do.

**To verify with Lean.** Delete l.4-5 and build `NoStepIndex.Examples.LockClient`.

**Good.** The best first example of the directory: the program is 8 lines, the proof of
`counterClient_spec` reads as the Iris proof with no later anywhere, and `callbackClient` adds
exactly one thing to it (the claim in the lock's resource). The comments at l.57, 65, 129, 140
mark the two threads. Written at every `Lock S`, so `TwoLocks.lean:33-39` closes it at a second
lock in two lines.

---

## 2. `Examples/ReadOnlyCell.lean` (60 lines)

**Purpose.** A cell is allocated, made read-only by discarding its fraction
(`pointsTo_persist`), and read by a forked thread and twice by the main thread; the result is 2.
The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-5 | import | `Sig.Triple`, `Sig.Standard`, `Tactics` | | remove 4-5 | both arrive with `Sig.Triple` |
| 22 | open | `open Formula` | | remove | nothing of `Formula` is named in the file (to verify) |
| 26 | def | `readOnlyCell` | `let c := ref(#1); fork(!c); !c + !c` | move | see finding 1 |
| 31 | variable | `{S : Sig}` | | keep | |
| 33 | theorem | `readOnlyCell_spec` | at every signature and knowledge the program returns 2 | move | |
| 54 | theorem | `readOnlyCell_adequate` | closed at `heapSig` from every state: result 2 | move | not in README "Main theorems" |

**Findings.**

1. **major (for the criterion "minimal examples")** — The file shows nothing of this logic. There is
   no invariant, no code, no claim, no later to avoid: `ReadOnlyCell.lean:38`
   `imod pointsTo_persist $$ Hl with #Hl` is a law of the heap resource
   (`Lib/Heap/Heap.lean:144`), the same in Iris-Lean (`Iris/BI/Lib/GenHeap.lean:202`), and
   `Tests/HeapLang/ProofMode.lean:281-285` already tests it on the same expression
   (`hl(!#l + !#l)`). What the file adds over that test is a `fork` and a closing theorem.
   Recommendation: move to `Tests/Interface/` (it is the smallest closed program at the interface,
   a good smoke test there), and drop the README row.
2. **nit** — l.22 `open Formula` and l.4-5 imports are unused.

**To verify with Lean.** Delete l.4, 5, 22 and build the file.

**Good.** 18 lines of proof, readable, closed with a real postcondition (`v = #2`).

---

## 3. `Examples/TwoLocks.lean` (129 lines)

**Purpose.** Closes the two clients of `LockClient.lean` at the ticket lock (two 3-line
theorems), then proves a client with two cells under two locks, taken as two explicit instances
`L₁ L₂ : Lock S`, and closes it at one signature with the spin lock for the first and the ticket
lock for the second. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-4 | import | `Examples.LockClient`, `Lib.TicketLock` | | keep | |
| 21 | open | `open Formula` | | remove | nothing of `Formula` is named (to verify) |
| 24 | open | `open LockClient (…)` | | keep | |
| 29 | abbrev | `ticketSig` | standard signature + the ticket lock's ghost state | move | belongs beside `TicketLock`; `SentHandles` imports this file for it |
| 31 | instance | (anonymous) `Lock ticketSig` | the ticket lock | move | with `ticketSig` |
| 33 | theorem | `counterClient_ticket_adequate` | closed: 0 or 1 | keep | the point: same proof, other lock |
| 37 | theorem | `callbackClient_ticket_adequate` | closed: safe (`True`) | keep | |
| 43 | variable | `{S : Sig}` | | keep | |
| 47 | def | `twoLockClient S L₁ L₂` | program: `LockClient.counterClient` twice, on two cells and two locks | remove or move | finding 1 |
| 62 | theorem | `twoLockClient_spec` | at every pair of locks: returns a pair of numbers, each 0 or 1 | remove or move | 46-line proof, `counterClient_spec` written twice |
| 117 | abbrev | `twoLockSig` | standard signature + spin tokens × ticket ghost state | move | `NestedLocks` and `LockedCallback` import this file only for it |
| 120 | theorem | `twoLockClient_adequate` | closed at spin + ticket: pair of 0/1 | remove or move | README main theorem |

**Findings.**

1. **major (minimality)** — `twoLockClient` and its 46-line proof (l.66-111) repeat
   `LockClient.counterClient_spec` (`LockClient.lean:46-76`) once per lock: the blocks l.71-75 and
   76-80, l.84-89 and 90-95, l.98-102 and 103-107 differ only in the index. The one new fact is
   that two implementations of `Lock` live at one signature with a product of resources
   (`TwoLocks.lean:117-118` `heapSig (ExtRes := GenMap TokenR × GenMap HeapLang.TicketLock.TicketR)`),
   and `NestedLocks.nestedLocks_adequate` (`NestedLocks.lean:146-149`) and
   `LockedCallback.ticks_adequate` show that same fact with a program that needs it.
   Recommendation: delete `twoLockClient*` (or move it to `Tests/Interface/`), keep l.26-39 as the
   last section of `LockClient.lean`, and README "Main theorems" then lists
   `callbackClient_ticket_adequate` for "the same proof at another lock".
2. **minor** — The file is the home of two signatures that other examples import:
   `ticketSig` (l.29) used by `SentHandles.lean:100`, `twoLockSig` (l.117) used by
   `NestedLocks.lean:147` and `LockedCallback.lean:157`. So three case studies import a fourth
   only for a one-line `abbrev`, and a reader of `NestedLocks` must open `TwoLocks` and from there
   `LockClient`. Recommendation: the closing signatures of the libraries go with the libraries
   (`HeapLang/Lib/SpinLock.lean`: `lockSig`; `TicketLock.lean`: `ticketSig`), or one file
   `Examples/Signatures.lean`.
3. **nit** — l.21 `open Formula` unused (to verify).

**To verify with Lean.** Delete l.21 and build. After moving `twoLockSig`, that
`NestedLocks`/`LockedCallback` build with `import NoStepIndex.HeapLang.Lib.TicketLock` and
`...Lib.SpinLock` instead of `Examples.TwoLocks`.

**Good.** l.33-39 is the cleanest demonstration in the tree of "written against an interface,
closed at each implementation": two theorems whose proofs are the term
`Sig.triple_adequacy counterClient_spec σ`, unchanged from `LockClient.lean:159`.

---

## 4. `Examples/CounterClient.lean` (71 lines)

**Purpose.** A client of the monotone counter of `HeapLang/Lib/Counter.lean`: one increment in a
forked thread, two in the main thread, the read is at least 2. Uses only the library's three
specifications. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-5 | import | `Lib.Counter`, `Sig.Adequacy`, `Sig.Standard` | | remove 4-5 | arrive with `Lib.Counter` |
| 22 | open | `open Formula` | | remove | unused (to verify) |
| 27 | abbrev | `counterN` | the namespace given to `newcounter_mono_spec` | keep | |
| 30 | def | `counterClient` | program | keep | name shared with `LockClient.counterClient` |
| 37 | variable | `{S : Sig} [Component (GenMap MonoNat) S.Base]` | at every signature with monotone numbers | keep | |
| 39 | theorem | `counterClient_spec` | returns some `n ≥ 2` | keep | 16-line proof |
| 62 | abbrev | `counterSig` | standard signature + monotone numbers | move | beside the library |
| 64 | theorem | `counterClient_adequate` | closed at `counterSig`: `∃ n, v = #n ∧ 2 ≤ n` | keep | not in README "Main theorems" |

**Findings.**

1. **major (minimality)** — The file shows that a ported Iris-Lean library has a client; it uses
   no code, no claim and no invariant of its own (the invariant "stays in the library", docstring
   l.11). The capability it exercises, a library's invariant without later behind a persistent
   handle, is the capability of `LockClient.counterClient`. It is, however, imported by a test:
   `Tests/Interface/Extended.lean:77-79` closes `counterClient_spec` at a signature with a user's
   node. Recommendation: move to `Tests/Interface/` beside `Extended.lean` (or keep as the single
   "client of a ported library" and move `ParClient`, `RwLockClient`, `ArrayClient` instead; see
   cross-file F1).
2. **minor** — README "Main theorems" lists no theorem of this file although the table of case
   studies says each is closed. Either list `counterClient_adequate` or drop the file from the
   table.
3. **nit** — l.4, 5, 22 unused.

**To verify with Lean.** Delete l.4, 5, 22 and build.

**Good.** The shortest closed client of a library: 6 lines of program, 16 of proof, a
postcondition that says something (`2 ≤ n`).

---

## 5. `Examples/ParClient.lean` (83 lines)

**Purpose.** A client of parallel composition (`HeapLang/Lib/Par.lean`) and of the counter with
contributions (`HeapLang/Lib/Counter.lean`): `incr c ‖ incr c`, then a read of exactly 2. The
docstring is accurate, and is the only place in `Examples/` that explains why the first
postcondition of `wp_par` is a code.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-6 | import | `Lib.Counter`, `Lib.Par`, `Sig.Adequacy`, `Sig.Standard` | | remove 5-6 | arrive with the libraries |
| 24 | open | `open Formula` | | remove | unused (to verify) |
| 29 | abbrev | `contribN` | namespace given to `newcounter_contrib_spec` | keep | |
| 32 | def | `parClient` | program, 3 lines | keep | |
| 39 | variable | `{S : Sig} [Component (GenMap (FracAuth (A := Nat))) S.Base]` | | keep | |
| 41 | theorem | `ccounter_split γ` | the whole counter at 0 splits into two halves at 0 | move | an instance of the library's `ccounter_op` (`HeapLang/Lib/Counter.lean:195`) at `q₁ = q₂ = 1/2`; a lemma about `HeapLang.Counter.ccounter` declared in `Examples.ParClient` |
| 46 | theorem | `ccounter_join γ` | two halves at 1 join into the whole at 2 | move | same |
| 51 | variable | `[Component (GenMap TokenR) S.Base]` | tokens of the join handles | keep | |
| 53 | theorem | `parClient_spec` | returns 2, at every signature with both resources | keep | 16-line proof |
| 75 | abbrev | `parSig` | standard signature + tokens × contributions | move | beside the libraries |
| 77 | theorem | `parClient_adequate` | closed: `v = #2` | keep | not in README "Main theorems" |

**Findings.**

1. **major (minimality)** — Like `CounterClient`, a client of two ported libraries: no code of
   its own beyond the coercion at l.59, no claim, no invariant of its own. What it alone shows is
   `wp_par` with a ghost resource as postcondition. Recommendation: move to `Tests/Interface/`
   (see cross-file F1).
2. **minor** — The postcondition of the two threads is written twice, once as a code and once as
   a proposition: `ParClient.lean:59`
   `wp_smart_apply wp_par (fun _ => ↑(ccounter γ (Qp.half 1) 1)) (fun _ => ccounter γ (Qp.half 1) 1)`.
   This is forced by the library: `HeapLang/Lib/Par.lean:70-71`
   `theorem wp_par (Ψ₁ : Val → S.Code) … (Ψ₂ : Val → S.iProp)`, where Iris-Lean's `par_spec` takes
   two propositions. The same doubling is at `RwLockClient.lean:122-123` and
   `ArrayClient.lean:83-86` (4 lines there). Recommendation: a form of `wp_par` that takes `Ψ₂`
   also as a code (`[∀ v, (Ψ₂ v).Means (P₂ v)]`), so that a symmetric client writes the
   postcondition once: `wp_par (fun _ => code(…)) (fun _ => code(…))`, or better a single argument
   when both are the same.
3. **minor** — `ccounter_split`, `ccounter_join` (l.41-49) are facts about the library's
   `ccounter`, declared in the example's namespace. `docs/naming.md` §1: "A lemma about a
   namespaced definition lives in that namespace, whichever module proves it." They are also only
   `ccounter_op` rewritten by `Qp.half_add_half`. Recommendation: either state one general lemma in
   `HeapLang/Lib/Counter.lean` (`ccounter γ q (n₁ + n₂) ⊣⊢ ccounter γ (Qp.half q) n₁ ∗ ccounter γ (Qp.half q) n₂`)
   or inline the two `have`s in the proof.
4. **nit** — l.5, 6, 24 unused.

**To verify with Lean.** Delete l.5, 6, 24 and build. That
`wp_par (fun _ => code(ccounter γ (Qp.half 1) 1))` elaborates (i.e. whether `↑(…)` is needed or
`code(…)` finds the leaf).

**Good.** Exact result (`v = #2`), 3-line program, the split and the join of the contribution
are the only non-mechanical steps and they are named.

---

## 6. `Examples/RwLockClient.lean` (152 lines)

**Purpose.** A client of the reader-writer lock interface (`HeapLang/Lib/RwLock.lean`): a forked
writer adds 2 to a cell, two readers read it in parallel, each reads an even number. The lock
protects a family of codes indexed by a fraction, whose meaning the client proves fractional. The
docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-6 | import | `Lib.RwSpinLock`, `Lib.Par`, `Sig.Adequacy`, `Sig.Standard` | | remove 5-6 | arrive with the libraries |
| 28 | variable | `{S : Sig}` | | keep | |
| 31 | abbrev | `evenCell c q` | code: the fraction `q` of the cell `c`, which holds an even integer | keep | |
| 34 | instance | `evenCell_fractional c` | the proposition that `evenCell c q` means is fractional in `q` | restate | finding 2: the statement repeats the body of `evenCell` as a proposition instead of naming it |
| 55 | def | `reader S [L]` | program | keep | |
| 59 | def | `writer S [L]` | program | keep | |
| 64 | def | `rwClient S [L]` | program | keep | |
| 72 | variable | `[L : RwLock S]` | | keep | |
| 74 | theorem | `reader_spec` | from the handle, a reader returns an even integer | keep | |
| 89 | theorem | `writer_spec` | from the handle, the writer is safe | keep | |
| 104 | variable | `[Component (GenMap TokenR) S.Base]` | | keep | |
| 106 | theorem | `rwClient_spec` | returns a pair of even integers | keep | |
| 140 | abbrev | `rwLockSig` | standard signature + tokens × the lock's ghost state | move | beside `RwSpinLock` |
| 142 | instance | (anonymous) `RwLock rwLockSig` | | move | |
| 144 | theorem | `rwClient_adequate` | closed: pair of even integers | keep | not in README "Main theorems" |

**Findings.**

1. **major (minimality)** — A client of a ported library; the logic-specific content is one line
   (`evenCell` is a `Qp → S.Code`). It has no claim and no invariant of its own. Of the 152 lines,
   18 (l.34-51) prove a fact of separation logic about fractions of a points-to, which has nothing
   to do with this logic. Recommendation: move to `Tests/Interface/` or to a directory of library
   clients (cross-file F1). If one client of a ported library stays in `Examples/`, this is not the
   one: it is the longest of the four.
2. **minor** — `RwLockClient.lean:34-35`
   `instance evenCell_fractional (c : Loc) : Fractional fun q => iprop(∃ n : Int, c ↦{.own q} hl_val(#n) ∗ ⌜n % 2 = 0⌝ : S.iProp)`
   restates the body of `evenCell` (l.32) by hand, because `RwLock.newlock_spec` asks
   `[∀ G', Fractional (P · G')]` of the proposition `P` that instance search computes from the code
   (`HeapLang/Lib/RwLock.lean:67-68`). The user must know what `Means` will compute and write
   exactly that; if `evenCell` changes, the instance silently stops applying and the failure
   appears at l.113 as a missing instance. Nothing names the instance. Recommendation: state it on
   the code (`Fractional fun q => (evenCell c q).pred G`, or whatever spelling instance search
   meets), or let `newlock_spec` take the fractionality as an explicit argument, so that the link
   between l.32 and l.35 is checked.
3. **minor** — `RwLockClient.lean:122-123`: the readers' postcondition written twice (`code(…)`
   and `iprop(…)`), as in `ParClient` finding 2, here with no comment saying why.
4. **nit** — l.5-6 redundant imports.

**To verify with Lean.** Whether `instance : ∀ G, Fractional fun q => (evenCell (S := S) c q).pred G`
(or `Code.Means`-based) is found by `L.newlock_spec (evenCell c)`; delete l.5-6 and build.

**Good.** `reader_spec` and `writer_spec` are stated as triples with the handle as precondition
and used by `wp_apply … $$ Hlk`, the shape a user of Iris expects; the program is split into
`reader`, `writer`, `rwClient` and the proof follows that split.

---

## 7. `Examples/ArrayClient.lean` (133 lines)

**Purpose.** A client of the array library and of parallel composition: build the array
`[0, 2, 4]` by `arrayInit` with a doubling function, clone it, read both arrays at offsets in two
parallel threads that each hold half of each array, free both, return 12. The docstring is
accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-6 | import | `Lib.Array`, `Lib.Par`, `Sig.Adequacy`, `Sig.Standard` | | remove 5-6 | arrive with the libraries |
| 24 | open | `open Formula` | | remove | unused (to verify) |
| 29 | def | `double` | `λ i, i + i` | keep | |
| 33 | def | `arrayClient` | program, 6 lines | keep | |
| 42 | abbrev | `doubles` | the list `[#0, #2, #4]` | keep | |
| 46 | variable | `{S : Sig}` | | keep | |
| 48 | theorem | `double_wp E n` | for each `i < n`, `double #i` returns `i + i` (a big separating conjunction of weakest preconditions) | keep | the premise that `arrayInit_spec` asks |
| 58 | variable | `[Component (GenMap TokenR) S.Base]` | | keep | |
| 60 | theorem | `arrayClient_spec` | returns 12 | keep | 59-line proof |
| 125 | abbrev | `arraySig` | standard signature + tokens | merge | identical to `LockClient.lockSig` and `TaskQueue.Closed.queueSig` |
| 127 | theorem | `arrayClient_adequate` | closed: `v = #12` | keep | README main theorem |

**Findings.**

1. **major** — The example names a law of the layer below the interface, four times:
   `ArrayClient.lean:89` `wp_apply gwp_load_offset (off := 2) rfl $$ Hb₁` (also l.92, 99, 102).
   `gwp_load_offset` is `HeapLang/Laws.lean:445`, stated at the general
   `gwp β d J r g E hl(!#(l + off)) Φ`, the weakest precondition of which
   `docs/no-step-index-usage.md` §13 says "nothing above needs" it. It is the only `gwp_` law named
   in any example or library (`grep -rno "gwp_[a-z_]*" Examples HeapLang/Lib`: these four and
   `Sig.gwp_of_wp` in `Lib/Par.lean:59`). Iris-Lean's name for the law is `wp_load_offset`
   (`Iris/HeapLang/DerivedLaws.lean:172`). Recommendation: either `wp_load` handles
   `l ↦∗{dq} vs` at an offset, or the interface gives the law under Iris-Lean's name
   (`wp_load_offset`, `wp_store_offset`), and the example uses that.
2. **major (minimality)** — 59 lines of proof for a client of a ported library, of which the
   logic-specific part is the code at l.83-84. About 10 lines (l.67-76) take a list of length 3
   apart; the two parallel branches (l.88-97, 98-107) are the same 10 lines with offsets swapped;
   the par postcondition is written twice (l.83-86). The program was chosen to exercise
   `arrayInit`, `arrayClone`, `arrayFree`, offsets and halves at once: that is a test of the
   library's specifications, not a case study. README "Main theorems" lists
   `arrayClient_adequate` while omitting the three smaller library clients. Recommendation: move to
   `Tests/Interface/`.
3. **minor** — `ArrayClient.lean:75` `simp at h₀ h₁ h₂` is a bare `simp` in the middle of a
   proof (followed by `subst`); a change to the simp set breaks the example. Replace by
   `simp only […]` or state the three equations directly.
4. **nit** — `arraySig` (l.125) is `lockSig`; l.5, 6, 24 unused.

**To verify with Lean.** `simp? at h₀ h₁ h₂` at l.75 for the `simp only` set; delete l.5, 6, 24
and build.

**Good.** The result is exact (`v = #12`) and the program is short; `double_wp` shows how a
premise that is a big conjunction of weakest preconditions is discharged.

---

## 8. `Examples/Callback.lean` (128 lines)

**Purpose.** The basic example of a program stored in the heap with a specification that refers
to itself. A cell under an invariant holds a function together with a persistent claim that it
runs (`taskCell`). The callback `exchange l` writes itself into the cell and calls what was there;
its own claim is proved by coinduction, with the claim itself as hypothesis to restore the
invariant (`exchange_known`). `demo` calls it once and then calls the cell, which loops forever;
`demo` is closed (it is never stuck). A last section extracts a claim from an invariant that also
holds an arbitrary code. The docstring is accurate; its comparison with Iris ("Iris keeps the
weakest precondition of the task in the invariant and proves `exchange l` by Löb induction") is
the clearest statement of the point in `Examples/`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-6 | import | `Sig.Triple`, `Sig.Invariants`, `Sig.Standard`, `Tactics` | | remove 4-6 | all three arrive with `Sig.Triple` |
| 21-25 | open | five `open` lines | | merge | cross-file F3 |
| 31 | abbrev | `exchange l` | the closure `rec self _ := xchg(#l, self) #()` | keep | an `abbrev` so that it unifies with the closure that `demo` builds (docstring says so) |
| 34 | def | `skip` | `λ _, #()` | merge | = `LockClient.idle`, `LockedCallback.skip` |
| 38 | def | `demo` | allocate a cell with `skip`, call `exchange l` once, call the cell | keep | 1 line; diverges at the second call |
| 41 | variable | `{S : Sig}` | | keep | |
| 46 | abbrev | `taskN` | namespace of the cell's invariant | keep | reused by `StoredTask` |
| 49 | abbrev | `runs f` | claim: `f #()` is safe, postcondition `True` | move | second of three copies (cross-file F2) |
| 53 | abbrev | `taskCell l` | code: `l` holds some `f` with `□ known(runs f)` | keep | the invariant body Iris needs a later for |
| 56 | theorem | `exchange_known l` | from the invariant of the cell, it is known that `exchange l` runs | keep | the key theorem; 12 lines |
| 71 | theorem | `skip_known` | it is known that `skip` runs | merge | = `LockClient.known_idle`, `LockedCallback.skip_known` |
| 77 | theorem | `demo_spec` | at every generated knowledge `demo` is safe (postcondition `True`) | keep | 22 lines |
| 101 | theorem | `demo_adequate` | closed at `heapSig` from every state: `fun _ => True` | keep | README main theorem; safety only, and the program does not return |
| 107 | abbrev | `keepN` | namespace | move | to `Tests/Interface/` with the next two |
| 109 | theorem | `keep_known p t` | from an invariant holding any code `p` beside `□ known(runs t)`, an update gives `□ known[G](runs t)` at every knowledge `G` | move | no program, no closing theorem; used only by `keep_run` |
| 118 | theorem | `keep_run p t` | from that invariant, `t #()` is safe | move | used nowhere (`grep -rn keep_run NoStepIndex scripts`: this line and the docstring l.15) |

**Findings.**

1. **minor** — The section "A client that keeps its own proposition beside a task" (l.104-123)
   is a test, not part of the case study. `keep_known` and `keep_run` have no program of their
   own, are not closed, and nothing uses `keep_run`. The same check exists one layer down:
   `Tests/ProgramLogic/Knowledge/Callback.lean:169 outer_run` ("a client keeps a private
   proposition with a task", its docstring l.11). Recommendation: move l.104-123 to
   `Tests/Interface/` (a file `Callback.lean` there, or `Saved.lean`, which already has
   `stored_handle`), and cut the last clause of the module docstring (l.15). The file is then 104
   lines and has one subject.
2. **minor** — The closing theorem says less than the README suggests. `Callback.lean:101`
   `theorem demo_adequate (σ : State) : Adequate demo σ (fun _ => True)`: the postcondition is
   `True`, and `demo` never returns (after l.39's first call the cell holds `exchange l`, whose
   call exchanges itself with itself and calls itself). So the theorem is "no thread of `demo` is
   ever stuck". That is the right statement for this program, but the README lists it under "The
   case studies, closed from every state" without the word "safe", beside theorems with exact
   results. Recommendation: either say "safe (never stuck); it loops" in the README row, or change
   `demo` so that the second call returns a value the postcondition checks (for instance the cell
   holds a counter-bumping task and `demo` reads the counter).
3. **minor** — `runs` (l.49), `skip` (l.34), `skip_known` (l.71-75) are the definitions that
   `LockClient` and `LockedCallback` repeat; `StoredTask` imports this file to reuse them
   (`StoredTask.lean:3`), which shows they are shared vocabulary. Recommendation: one library home
   (cross-file F2).
4. **nit** — `demo_spec` counts pure steps by hand around the allocation of the invariant:
   `Callback.lean:82-88` `wp_pure` / `wp_pure` / `imod Sig.inv_alloc taskN (taskCell l) $$ [Hl] with #H` … / `wp_pure`.
   A reader cannot see why two and then one. The counting exists because the claim is about the
   call `(exchange l) #()`, which `wp_pures` would step through. Allocating the invariant directly
   after `wp_alloc` and then `wp_smart_apply Sig.known_wp $$ Hx with %_ -` (as l.99 does) would
   hide the count, if it works (to verify).
5. **nit** — l.4-6 redundant imports.

**To verify with Lean.** (a) Replace l.82-90 by
`imod Sig.inv_alloc taskN (taskCell l) $$ [Hl] with #H` (with its bullet),
`ihave Hx := exchange_known l $$ H`, `wp_smart_apply Sig.known_wp $$ Hx with %_ -`.
(b) Delete l.4-6 and build. (c) After moving l.104-123, `Tests/Interface/Printing.lean` still
builds (it pins `exchange_known`, `runs`, `taskN`, `taskCell` at l.544-549, 1146-1166, 1260-1268,
none of the `keep_*`).

**Good.** `exchange_known` is the proof a newcomer should read first: 12 lines, and the one step
that Iris cannot do without a later is alone on its line, `Callback.lean:66` `iapply hself $$ H`
(the claim being proved restores the invariant that stores it). The rule used is named in the
first line (`Sig.known_cofix_pure_step`). The program is one line.

---

## 9. `Examples/StoredTask.lean` (174 lines)

**Purpose.** Reuses the cell of tasks of `Callback.lean` with two more tasks: `storeSelf l`
writes itself into the cell, `callCell l` calls what the cell holds. A forked thread stores the
two forever (a loop proved by `wp_cofix`) while the main thread calls the cell once. Closed:
safe. A last section proves a diverging loop built with Landin's knot safe. The docstring is
accurate for the first part and wrong for the last (finding 2).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-4 | import | `Examples.Callback`, `Lib.LandinsKnot` | | keep / remove 4 | l.4 serves only l.137-169 |
| 24 | open | `open Examples.Callback (taskN runs taskCell skip skip_known)` | | keep | the vocabulary of `Callback` is shared |
| 25 | open | `open HeapLang.LandinsKnot (…)` | | move | with l.137-169 |
| 31 | abbrev | `storeSelf l` | the closure `rec f _ := #l ← f` | keep | |
| 35 | abbrev | `callCell l` | the closure `λ _, (!#l) #()` | keep | |
| 39 | def | `storer` | loop: store `storeSelf`, store `callCell`, repeat | keep | the two closures are written again inline |
| 42 | def | `mainPar` | allocate the cell, fork the storer, call the cell | keep | |
| 44 | variable | `{S : Sig}` | | keep | |
| 48 | theorem | `storeSelf_known l` | from the invariant, it is known that `storeSelf l` runs | merge | `Callback.exchange_known` without the call: same rule, same step |
| 62 | theorem | `callCell_known l` | from the invariant, it is known that `callCell l` runs | keep | not coinductive (`Sig.known_intro_pure_step`) |
| 78 | theorem | `storer_spec l` | from the invariant, the storer is safe at every generated knowledge | keep | the only `wp_cofix` in `Examples/` |
| 107 | theorem | `mainPar_spec` | `mainPar` is safe | keep | |
| 134 | theorem | `mainPar_adequate` | closed at `heapSig`: `fun _ => True` | keep | README main theorem; safety only |
| 140 | def | `loopF` | `λ self x, self x` | move | to `LandinsKnot.lean` or `Tests/` |
| 143 | def | `loop` | `landinsKnot loopF #()`: calls itself forever | move | |
| 146 | abbrev | `trueCode _` | the code `True`, as a family over values | move | exists only to fit the shape of `landinsKnot_spec` |
| 148 | theorem | `loopF_spec f v` | given a triple claim of `f` with pre and post `True`, `loopF f v` is safe | move | |
| 160 | theorem | `loop_spec` | `loop` is safe | move | |
| 168 | theorem | `loop_adequate` | closed: `fun _ => True` | move | not in README |

**Findings.**

1. **major (minimality)** — The file shows no mechanism that `Callback.lean` does not.
   `storeSelf_known` (l.48-60) is `Callback.exchange_known` (`Callback.lean:56-69`) with the call
   removed: the same rule (`Sig.known_cofix_pure_step`) and the same step
   (`StoredTask.lean:58` `iapply hself $$ H`). `callCell_known` (l.62-74) is the open-load-close-call
   block that `Callback.demo_spec` has inline (`Callback.lean:92-99`). What is added is a forked
   thread and a `wp_cofix` loop, neither specific to stored programs, and both shown by the
   libraries (`wp_cofix` proves the loops of `SpinLock`, `TicketLock`, `Counter`, `Spawn`,
   `TaskQueue`, `Quicksort`, `Diverge`, `RwSpinLock`). The same program is already a test one
   layer down (`Tests/ProgramLogic/Knowledge/StoredTask.lean`). Recommendation: one of
   (a) move the file to `Tests/Interface/`; (b) make `mainPar` the closed program of
   `Callback.lean` in place of `demo` (two threads on the cell is a better end-to-end statement
   than a sequential program that loops) and delete `demo`. Either way one file, not two.
2. **minor** — The docstring misdescribes the last section: `StoredTask.lean:13` "The same loop
   tied by Landin's knot is safe too (`loop_adequate`)". `loop` (l.140-143) is
   `hl(&landinsKnot &loopF #())` with `loopF := hl_val(λ self x, self x)`: a function that calls
   itself. It is not the storer's loop, it does not touch the cell, and it uses nothing else of the
   file. It is a second client of `landinsKnot_spec`, at the trivial specification. Recommendation:
   move l.137-169 to `Examples/LandinsKnot.lean` under a heading such as "A knot that diverges"
   (the partial specification needs no measure) or to `Tests/Interface/`, and drop the import l.4.
3. **minor** — The shape of the library's specification leaks into the statement:
   `StoredTask.lean:149`
   `{{ (□ ∀ (v' : Val), known[G]({{ trueCode v' }} hl(&f &v') {{ u, trueCode u }})) ∗ True }}`.
   The `∗ True` and the named family `trueCode` (l.146) are there only so that `loopF_spec` has the
   form of the argument `hF` of `landinsKnot_spec` (`HeapLang/Lib/LandinsKnot.lean`), whose claims
   are triple claims over a precondition family `p` and a postcondition family `q`. A reader sees a
   vacuous conjunct and a constant with a docstring. Recommendation: a form of the knot's
   specification for functions with no precondition (call claims), or let the example pass
   `(p := fun _ => code(True))` explicitly and say why.
4. **minor** — Repeated blocks. `storer_spec`: l.85-93 and l.95-103 are the same nine lines but
   for `storeSelf`/`callCell`. The open-load-close-call block occurs three times with the same
   text: `StoredTask.lean:66-73`, `StoredTask.lean:123-130`, `Callback.lean:92-99`.
   Recommendation: one triple
   `{{ inv taskN (taskCell l) }} hl((!#l) #()) @ G ; ⊤ {{ v, RET v; True }}`, used by
   `callCell_known`, `mainPar_spec` and `Callback.demo_spec`; it removes about 16 lines and names
   the step "call what the cell holds".
5. **nit** — Two scripts for the same goal: closing `taskCell` with a claim from the hypothesis
   is `iexists …; iframe Hl; iapply hself $$ H` at `Callback.lean:64-66` and
   `iexists …; iframe Hl; imodintro; iapply hself $$ H` at `StoredTask.lean:55-58` (also l.91, 101,
   117). A reader comparing the two files wonders what the `imodintro` is for.

**To verify with Lean.** Whether the `imodintro`s at l.57, 91, 101, 117 can be deleted (as in
`Callback.lean:66`, `87`); that l.137-169 build inside `Examples/LandinsKnot.lean` unchanged.

**Good.** `storer_spec` shows `wp_cofix as IH` … `iexact IH` in a loop that allocates nothing
and never returns, in 26 lines; `callCell_known` shows that a claim that is not recursive needs
only `Sig.known_intro_pure_step`. The two rules sit side by side at l.50 and l.64, which is
instructive.

---

## 10. `Examples/EvenOdd.lean` (234 lines)

**Purpose.** Two functions stored in two cells, each calling the other through its cell
(`even lo` reads `lo`, `odd le` reads `le`). Their specifications at every integer are proved
together, by coinduction over a family indexed by `Int ⊕ Int` (`parity_known`). The program that
calls `even` at 10 returns `true`. A second half proves the same with total claims, by induction
on a measure, and closes with termination. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-6 | import | `Sig.Triple`, `Sig.Invariants`, `Sig.Standard`, `Tactics` | | remove 4-6 | arrive with `Sig.Triple` |
| 22 | open | `… Language.Notation` | | remove? | the file never writes `-ᵖ->` (to verify) |
| 27 | variable | `{S : Sig}` | | keep | |
| 33 | abbrev | `even lo` | the closure `λ n, if n = #0 then #true else (!#lo) (n - #1)` | keep | |
| 37 | abbrev | `odd le` | same with `#false` and `le` | keep | |
| 41 | def | `parity` | allocate two cells, store the two functions (written inline again), call the first at 10 | keep | 5 lines |
| 49 | abbrev | `parityN` | namespace | keep / remove | see finding 3 |
| 52 | abbrev | `cells le lo` | code: `le` holds `even lo` and `lo` holds `odd le` | keep | never changes after allocation |
| 57 | abbrev | `parityCall le lo` | the family of calls: `even lo #n` at `.inl n`, `odd le #n` at `.inr n` | keep | |
| 62 | abbrev | `parityAnswer` | the family of answers | keep | |
| 67 | abbrev | `parityBody le lo` | the reduct of each call, written by hand | remove | third copy of the two bodies (l.33/37, l.44/45, l.68/69); needed only because the rule does not find reducts (finding 2) |
| 71 | theorem | `parity_known le lo` | for every member `i`, from the invariant it is known that the call `i` returns its answer | keep | the key theorem; 37 lines, two identical branches |
| 113 | theorem | `even_known le lo n` | the member `.inl n`, readable | keep | used once (l.139) |
| 118 | theorem | `odd_known le lo n` | the member `.inr n`, readable | keep or remove | used nowhere (`grep -rn odd_known NoStepIndex scripts`: its definition only) |
| 123 | theorem | `parity_spec` | at every generated knowledge `parity` returns `true` | keep | |
| 145 | theorem | `parity_adequate` | closed at `heapSig`: `v = #true` | keep | README main theorem |
| 150 | theorem | `parity_total_known le lo n` | for `n : Nat`, the total claims of `even lo #n` and `odd le #n` at the measure `n`, as a conjunction | restate | stated as a conjunction where `parity_known` is a family with corollaries |
| 206 | theorem | `parity_total_spec` | total triple of `parity` at `S.known` | keep | script of `parity_spec` again |
| 228 | theorem | `parity_terminates` | closed: every execution of `parity` from every state terminates | keep | README main theorem |

**Findings.**

1. **major** — 53 of the 234 lines are the second copy of a proof block of the same file.
   (a) `parity_known`: the branch for `.inl n` (l.77-93) and for `.inr n` (l.94-110) are the same
   17 lines but for `hself (.inr (n - 1))` / `hself (.inl (n - 1))`.
   (b) `parity_total_known`: l.170-186 and l.187-203 are the same 17 lines but for `ih.2` / `ih.1`.
   (c) `parity_total_spec` (l.208-226) is `parity_spec` (l.125-143) line for line, but for
   `ihave Hc := (parity_total_known le lo 10).1 $$ Hinv` / `wp_apply Sig.known_twp` instead of
   `even_known le lo 10` / `Sig.known_wp`.
   For a newcomer the one step that matters, `EvenOdd.lean:88-89`
   `ihave Hc := hself (.inr (n - 1)) $$ Hinv` / `wp_apply Sig.known_wp $$ Hc with %v %hv`, is
   inside 40 lines of case analysis written twice. Recommendation: one function with a boolean
   (`parityFn b l := λ n, if n = #0 then #b else (!#l) (n - #1)`, `even lo := parityFn true lo`),
   so that the family has one branch, as `TaskQueue/Clients.lean:115 member : Bool → Val` does; or
   a private lemma for "load the other function and run its claim" used by the four branches.
   For (c), say in a comment that the script is `parity_spec`'s, or keep only one closed program
   per half.
2. **minor (interface)** — The user writes every reduct by hand. `EvenOdd.lean:67-69`
   `abbrev parityBody (le lo : Loc) : Int ⊕ Int → Exp | .inl n => hl(if #n = #0 then #true else (!#lo) (#n - #1)) | …`
   and `EvenOdd.lean:74` `refine Sig.known_cofix_map_pure_step (e' := parityBody le lo) …`,
   with the side goal l.111 `rintro (n | n) <;> pure_step`. The rule has
   `(hstep : ∀ i, e i -ᵖ-> e' i)` with no default (`HeapLang/Sig/Claims.lean:231`), where the
   rules for one claim have `(hstep : e -ᵖ-> e' := by pure_step)` and find `e'`
   (`Claims.lean:217`, `244`). The same cost is paid in `TaskQueue/Clients.lean` (`memberBody`,
   `member_beta`) and `Reentrant.lean:55` (`(e' := fun n : Int => hl(&count &step #n))`).
   Recommendation: a form of the family rule (or a tactic) in which each member's reduct is found
   by `pure_step` inside the premise.
3. **minor** — The invariant is used only as a read-only share. `cells` (l.52) never changes
   after l.133, and each of the six loads is wrapped in the same five lines (l.83-87, 100-104,
   134-138, 175-179, 192-196, 217-221: `wp_bind (!_)` / `iinv Hinv with ⟨Hle, Hlo⟩ Hclose` /
   `wp_load` / `imod Hclose $$ [$Hle $Hlo]` / `imodintro`), 30 lines where six `wp_load` would do
   with persistent points-to (`le ↦□ even lo ∗ lo ↦□ odd le`, by `pointsTo_persist` as in
   `ReadOnlyCell.lean:38`). The rule's resource `R` is any proposition, so nothing requires an
   invariant. Since invariants are shown elsewhere, removing it here would leave the coinduction
   alone on the page. To verify with Lean.
4. **minor** — Two statement styles for the same pair of facts. `parity_known` (l.71-73) is a
   family over `Int ⊕ Int` with `parityCall`/`parityAnswer`, and `even_known`/`odd_known` restate
   its members; `parity_total_known` (l.150-156) is a conjunction and has no family. `odd_known` is
   not used. Recommendation: present `even_known` and `odd_known` as the statements (both halves
   the same way), and keep the family as the proof device.
5. **nit** — `rw [hv]` / `congr 2` / `grind` four times (l.91-93, 108-110, 184-186, 201-203) to
   show `decide ((n - 1) % 2 = 1) = decide (n % 2 = 0)`; a two-line arithmetic lemma stated once
   would say what is being proved.
6. **nit** — l.4-6 redundant imports.

**To verify with Lean.** (a) Finding 3: replace the invariant by `le ↦□ even lo ∗ lo ↦□ odd le`
in `parity_known`, `parity_total_known` and the two specs. (b) That
`(Sig.total_triple_adequacy (parity_total_spec (S := heapSig)) σ).1` has the type of
`parity_adequate σ` (the total half implies the partial result). (c) Delete l.4-6 and
`Language.Notation` at l.22 and build.

**Good.** The only example in which the user introduces total claims (`Sig.known_of_twp`, l.161,
170, 187) and runs one (`Sig.known_twp`, l.223), and the clearest contrast in the tree between the
two ways to a recursive specification: coinduction over a family for the partial claims, induction
on the measure for the total ones, on the same program. Both closing theorems say something real
(`v = #true`; strong normalization from every state).

---

## 11. `Examples/Reentrant.lean` (82 lines)

**Purpose.** A higher-order function whose specification takes the triple of its callback as a
proposition, in Iris's style (`count_spec`), and a callback `step` that calls back into it
(`step n = count step n`). The recursion is closed by a family of claims over all integers
(`step_known`), from which the triple that `count_spec` asks is produced. No heap, no invariant.
`step 4` returns 4. The docstring is accurate, and names a real limit: "The hypothesis of
`wp_cofix` would not serve, as it is not the triple that `count_spec` takes."

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-5 | import | `Sig.Triple`, `Sig.Standard`, `Tactics` | | remove 4-5 | arrive with `Sig.Triple` |
| 21-25 | open | five lines; `Loc` is opened and unused | | merge | cross-file F3 |
| 28 | def | `count` | `λ f n, if n = #0 then #0 else f (n - #1) + #1` | keep | |
| 31 | def | `step` | `rec s n := count s n` | keep | |
| 33 | variable | `{S : Sig}` | | keep | |
| 35 | theorem | `count_spec f n` | if `f` returns `m` at every integer `m` (a triple, persistent, in the precondition), `count f n` returns `n` | keep | cited by `docs/two-foundations.md` §3 |
| 53 | theorem | `step_known` | for every integer `n` it is known that `step n` returns `n` if it returns | keep | the key theorem; 9 lines |
| 65 | theorem | `step_spec n` | the triple of `step n` at every generated knowledge | keep | |
| 75 | theorem | `step_adequate` | closed at `heapSig`: `step 4` returns 4 | keep | README main theorem |

**Findings.**

1. **minor (interface)** — The example exists because of a limit that it documents but that a
   user will hit without warning. A triple written inside a proposition is at the plain weakest
   precondition: `HeapLang/Sig/Notation.lean:255`
   `` `(iprop(□ ∀ $Φ:ident, $P -∗ $k -∗ Sig.wpAt sig% $G $E $e $Φ)) ``, with no hypotheses of
   coinduction, so the hypothesis that `wp_cofix` gives (a `WP[r, g]`) cannot be passed where
   `count_spec` asks a triple. In Iris the Löb hypothesis is passed directly. The way out shown
   here (a family of claims, then `Reentrant.lean:59-61`
   `iintro !> %m !> %Φ - HΦ` / `ihave Hc := hself m` / `wp_apply Sig.known_wp $$ Hc HΦ`) is three
   lines of conversion from a claim to a triple-proposition that any such client repeats.
   Recommendation: a lemma of the interface that turns a call claim held by `G` into the triple in
   a proposition (`G (S.callClaim E e p) ⊢ {{ True }} e @ G ; E {{ v, RET v; P v G }}`), and a
   sentence in `docs/no-step-index-usage.md` §7 that says when `wp_cofix` is not enough.
2. **minor (interface)** — The reduct is written by hand: `Reentrant.lean:55-56`
   `refine Sig.known_cofix_map_pure_step (e' := fun n : Int => hl(&count &step #n)) (fun G _ hself n => ?_) (fun n => by pure_step)`.
   Same gap as `EvenOdd` finding 2. Here the family is one function at all its arguments, the
   common case; a rule "a function's claims at every argument, known together" with the β-step
   built in would make this one line.
3. **nit** — l.4-5 redundant imports; `Loc` (l.23) is not used in the file.

**To verify with Lean.** Whether `(e' := …)` at l.55 can be left out (the second premise
`fun n => by pure_step` elaborated first); delete l.4-5 and build.

**Good.** The smallest example with a recursive specification: two one-line programs, three
proofs of 14, 9 and 7 lines, an exact result. `count_spec` is word for word what an Iris user
writes. It is the best place to show that a claim is about one call, so that a recursive function
needs a family over its arguments: that sentence is missing from the docstring and would help.

---

## 12. `Examples/LandinsKnot.lean` (155 lines)

**Purpose.** A client of the library's Landin's knot (`HeapLang/Lib/LandinsKnot.lean`): the
functional of the factorial is specified without any recursion in its proof (`factF_spec`), the
library ties the knot, and `main` (the knot at 5) returns 120. A second half proves the functional
again against the library's total specification with a measure on the argument and closes with
termination. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-5 | import | `Lib.LandinsKnot`, `Sig.Adequacy`, `Sig.Standard` | | remove 4-5 | arrive with the library |
| 19-24 | open | six lines | | merge | cross-file F3 |
| 27 | def | `factorial` | the factorial on `Nat` | keep | also defined at `Tests/ProgramLogic/Knowledge/KnotFactorial.lean:25` |
| 33 | def | `factF` | `λ f n, if n = #0 then #1 else n * f (n - #1)` | keep | |
| 35 | variable | `{S : Sig}` | | keep | |
| 38 | abbrev | `natPre v` | code: `v` is a natural number literal | restate | finding 2 |
| 42 | abbrev | `factPost u v` | code: if `v` is the literal `n`, `u` is the literal `factorial n` | restate | finding 2 |
| 45 | theorem | `factF_spec f v` | given the triple claims of `f` at every value (pre `natPre`, post `factPost`), `factF f v` meets the same specification | keep | 27-line proof, no coinduction |
| 79 | def | `main` | `landinsKnot factF #5` | keep | |
| 81 | theorem | `main_spec` | at every generated knowledge `main` returns 120 | keep | |
| 93 | theorem | `main_adequate` | closed at `heapSig`: `v = #120` | keep | README main theorem |
| 99 | def | `natOf` | the measure: the natural number of an integer literal, 0 otherwise | keep | used only here |
| 103 | theorem | `factF_total_spec f v` | given the total triples of `f` at the values of smaller measure, `factF f v` meets the total specification | keep or remove | finding 1 |
| 138 | theorem | `main_total_spec` | total triple of `main` at `S.known` | keep | pinned by `Tests/Interface/Printing.lean:584-588` |
| 149 | theorem | `main_terminates` | closed: `main` terminates from every state | keep | README main theorem |

**Findings.**

1. **minor** — About 31 lines are a second copy. The proof of `factF_total_spec` (l.110-135)
   is the proof of `factF_spec` (l.50-76): l.110-125 are l.50-65 and l.129-135 are l.70-76, word
   for word; the difference is the recursive call, `LandinsKnot.lean:66-69`
   (`ihave Hk := Hf $$ %hl_val(#(k : Int))` / `wp_apply Sig.known_wp_triple $$ Hk [] …` /
   `exact ⟨k, rfl⟩`) against l.126-128 (`wp_apply Hf with %u %hu` /
   `exact ⟨by simp [natOf], k, rfl⟩`). `main_total_spec` (l.139-147) is `main_spec` (l.83-91) but
   for the lemma applied. And the partial result is implied by the total one
   (`Sig.total_triple_adequacy` returns `Adequate e σ φ ∧ …`). Recommendation, one of:
   (a) keep the total half only for the factorial (`main_adequate` as the first component,
   `main_terminates` as the second), and show the partial knot on a function that does not
   terminate, which is where a partial specification is needed: `StoredTask.loop`
   (`StoredTask.lean:137-169`) is that example and is in the wrong file;
   (b) keep both and say in one comment that the script is the same but for the call.
2. **minor** — The precondition and the postcondition are written four times each, and the
   reader must compare them by eye: the codes `natPre` (l.39) and `factPost` (l.43), then the same
   formulas as propositions at l.47 and 49, l.104 and 106, l.107 and 109. This is because a triple
   takes propositions and a claim takes codes, and `main_total_spec` then passes the codes by hand
   (`LandinsKnot.lean:142` `landinsKnot_total_spec natPre factPost (hF := factF_total_spec)`),
   whose meanings must coincide with what l.104-109 wrote. Recommendation: two Lean predicates
   (`IsNat v : Prop`, `IsFact u v : Prop`), with `natPre v := code(⌜IsNat v⌝)`; every statement
   then names them, and the eight formulas become two.
3. **minor (library shape, for whoever reviews `HeapLang/Lib/LandinsKnot.lean`)** — The two
   specifications of the knot ask the hypothesis on the recursive call in different forms: a claim
   in the partial one (`LandinsKnot.lean:46`
   `□ ∀ (v' : Val), known[G]({{ natPre v' }} hl(&f &v') {{ u, factPost u v' }})`), a triple in a
   proposition in the total one (l.104-106 `□ ∀ v', [{ ⌜natOf v' < natOf v⌝ ∗ … }] hl(&f &v') @ G ; ⊤ [{ … }]`).
   So the same call is `wp_apply Sig.known_wp_triple $$ Hk []` in one proof and `wp_apply Hf` in
   the other, and the codes are inferred in one (`main_spec`, l.86) and passed in the other
   (l.142). This is the visible cause of finding 1.
4. **nit** — l.4-5 redundant imports. `factorial` is defined twice in the tree (here and in
   the lower-layer test).

**To verify with Lean.** That
`(Sig.total_triple_adequacy (main_total_spec (S := heapSig)) σ).1 : Adequate main σ (fun v => v = hl_val(#120))`
type-checks; whether `natPre factPost` at l.142 can be left to unification; delete l.4-5 and
build.

**Good.** `factF_spec` has no induction and no coinduction: the client of the knot proves only
one unfolding, and the library owns the invariant and the self-reference. That is the argument
for the library, and it is visible. Exact result (120) and termination, both from every state.

---

## 13. `Examples/Twice.lean` (263 lines, the longest)

**Purpose.** `twice f x = f (f x)` specified in Iris's style, with the persistent triple of `f`
in the precondition (`twice_spec`), and four closed clients: with a pure callback that itself
calls `twice` (`twiceClient`, result 5), with a stateful closure (`tickClient`, result 2), through
a weakened claim (`aboveClient`, result positive), and with `twice` stored in a cell under an
invariant and loaded twice (`storedClient`, result 4). For the stored form the specification is a
claim whose precondition contains the claims of `f` (`twiceClaim`). The docstring is accurate (it
does not mention `aboveClient` as a client, only `twice_known_above`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-5 | import | `Sig.Triple`, `Sig.Standard`, `Tactics` | | remove 4-5 | arrive with `Sig.Triple` |
| 28 | def | `twice` | `λ f x, f (f x)` | keep | `Examples.TaskQueue.Clients.twice` is another program |
| 30 | variable | `{S : Sig}` | | keep | |
| 34 | theorem | `twice_spec P f x n` | if `f` takes every stage `P k` to `P (k+1)` (a triple in the precondition), `twice f x` takes `P n` to `P (n+2)` | keep | Iris's statement; pinned by `Tests/Interface/Printing.lean:624-630` |
| 50 | def | `incr` | `λ x, x + #1` | keep | |
| 53 | def | `addTwo` | `λ x, twice incr x` | keep | |
| 55 | theorem | `incr_spec` | the persistent triple of `incr`: from the integer `k` to `k + 1` | keep | stated `⊢@{S.iProp} □ ∀ …` so that it is passed by `iapply` |
| 65 | theorem | `addTwo_spec` | the persistent triple of `addTwo`: from `2k` to `2(k+1)` | keep | |
| 78 | def | `twiceClient` | `twice addTwo #0 + #1` | keep | |
| 80 | theorem | `twiceClient_spec` | returns 5, at every knowledge | keep | |
| 95 | theorem | `twiceClient_adequate` | closed: `v = #5` | keep | cited by `docs/two-foundations.md` §3; not in README |
| 103 | abbrev | `tick l` | `λ _, faa(#l, #1)` | remove | used nowhere; its docstring is false (finding 2) |
| 106 | def | `tickClient` | allocate a cell, `twice` an inline increment of it, read | move | to `Tests/Interface/` (with `Iterate.lean`) |
| 108 | theorem | `tickClient_spec` | returns 2 | move | |
| 124 | theorem | `tickClient_adequate` | closed: `v = #2` | move | not in README |
| 130 | variable | `(p : Int → Val → S.Code) {P} [∀ k y, (p k y).Means (P k y)]` | | keep | |
| 135 | abbrev | `twiceClaim p t f x n` | claim: `t f x` takes `p n x` to `p (n+2)`, given, in the precondition, the known triple claims of `f` at every stage | keep | the definition the file is about |
| 141 | theorem | `twice_known p f x n` | `twiceClaim p twice f x n` is known | keep | same script as `twice_spec` (finding 5) |
| 153 | abbrev | `twiceN` | namespace | keep | |
| 157 | abbrev | `twiceCell p r` | code: `r` holds some `t` with `twiceClaim p t f x n` known for all `f x n` | keep | |
| 163 | abbrev | `intStage k y` | code: `y` is the integer `k` | keep | |
| 165 | theorem | `incr_known k y` | the triple claim of `incr` at the stages `intStage` is known | keep | `incr_spec` again, as a claim |
| 173 | theorem | `twice_known_above n` | from the known `twiceClaim … incr #n n`, the call claim "`twice incr #n` returns some `m > n`" is known | move, rename | the only use of `Sig.known_consequence_triple` in `Examples/`; "above" is unexplained |
| 191 | def | `aboveClient` | `twice incr #0` | move | |
| 193 | theorem | `aboveClient_spec` | returns a positive integer | move | |
| 205 | theorem | `aboveClient_adequate` | closed: `∃ m, z = #m ∧ 0 < m` | move | not in README |
| 210 | def | `storedClient` | store `twice` in a cell; call the cell at `incr` from 0, and again | keep | |
| 213 | theorem | `storedClient_spec` | returns 4 | keep | 41 lines, two identical blocks |
| 257 | theorem | `storedClient_adequate` | closed at `heapSig`: `v = #4` | keep | README main theorem |

**Findings.**

1. **major (minimality)** — Four closed programs in one file, of which one shows something
   that this logic does differently from Iris. Up to l.125 (`twice_spec`, `twiceClient`,
   `tickClient`) the file is Iris: a triple in a precondition, applied as in Iris. That capability
   is also `Reentrant.count_spec` (`Reentrant.lean:35-37`) and
   `Tests/Interface/Iterate.lean iter_spec`. `aboveClient` (l.173-207) exists to apply
   `Sig.known_consequence_triple` once; the program `twice incr #0` needs no claim at all
   (`twice_spec` proves it directly). What is specific is l.127-171 and l.209-258: a higher-order
   function in the heap, whose claim has claims in its precondition
   (`Twice.lean:135-139` `S.tripleClaim ⊤ hl(&t &f &x) code((□ ∀ (k : Int) (y : Val), known({{ p k y }} hl(&f &y) {{ z, p (k + 1) z }})) ∗ p n x) fun z => p (n + 2) z`).
   Recommendation: keep `twice_spec`, `incr`, one direct client and the stored section; move
   `tickClient*` and `twice_known_above` + `aboveClient*` to `Tests/Interface/` (the second as the
   test of the consequence rule); the file drops from 263 to about 190 lines and has one subject.
2. **minor** — Dead definition with a false docstring. `Twice.lean:101-103`
   "Add one to the cell `l`. An abbreviation, so that it is the closure that `tickClient` passes
   once the cell is allocated." / `abbrev tick (l : Loc) : Val := hl_val(λ _, faa(#l, #1))`.
   Nothing uses `tick` (`grep -rn "tick" Examples/Twice.lean`: l.103 and the names `tickClient*`);
   `tickClient` writes the closure inline (l.106) and `tickClient_spec` proves its triple inline
   (l.115-118) without naming it. Remove.
3. **minor** — `storedClient_spec`: l.225-238 and l.239-252 are the same 14 lines (bind, open,
   load, close, instantiate the claim, run it, give the claims of `incr`), differing in the names
   and in the pure side goal. Recommendation: one local triple "from the invariant, a call of what
   the cell holds at `incr` and an integer `k` returns `k + 2`", applied twice; the proof becomes
   about 15 lines and its shape matches the program (`(!r) incr ((!r) incr #0)`).
4. **minor** — `twice_known_above`: the name does not say what the theorem is (a weakening of
   the claim of `twice incr` to "the result is greater than `n`"), and nothing in the file
   introduces "above". If it stays: `twice_incr_known_gt`, with a docstring.
5. **minor (design, to raise with the owner)** — Every function is specified twice, as a triple
   and as a claim, with parallel proofs: `twice_spec` (l.39-45) and `twice_known` (l.142-150);
   `incr_spec` (l.58-63) and `incr_known` (l.167-171). The claim cannot be obtained from the
   triple with the present rules, since a claim is introduced from the weakest precondition of the
   reduct (`Sig.known_intro_pure_step_triple_wand`, `HeapLang/Sig/Claims.lean:111-115`), not of the
   call. The docstring presents the two forms as Iris's and this logic's; it should say that a
   library whose functions may be stored states both, and why. (No library of `HeapLang/Lib/`
   states a claim of one of its functions: `grep -rn "⊢ known(" HeapLang/Lib` is empty. A user who
   wants a library function in a cell presumably stores an η-expansion, whose reduct is the call
   that the library's triple covers; no example shows this.)
6. **nit** — l.4-5 redundant imports. `twice`, `incr`, `tick` name other programs in
   `TaskQueue/Clients.lean`, `HeapLang/Lib/Counter.lean`, `LockedCallback.lean`.

**To verify with Lean.** Delete l.101-103 (`tick`) and l.4-5 and build; after moving
`twice_known_above`, `Tests/Interface/Printing.lean:557-565` (which pins it) needs the new name.

**Good.** `twiceClaim` and `twiceCell` are the most convincing demonstration in the directory
that specifications nest: a claim whose precondition quantifies over claims, stored under a
quantifier in an invariant, opened with no later (`Twice.lean:226-233`). `twice_spec` is Iris's
statement unchanged. All four results are exact or meaningful.

---

## 14. `Examples/TaskQueue/Clients.lean` (181 lines)

**Purpose.** Programs written against the class `TaskQueue S` of `HeapLang/Lib/TaskQueue.lean`,
a queue of tasks whose specification speaks of claims (`put_spec` takes `known[G](task f a)`,
`take_spec` gives it back). Three tasks: a pump that runs two tasks of its own queue, a counter
that puts itself back, an adapter that runs a task held in a cell. `application` puts them in a
queue and runs one. A second part is a pair of tasks that put each other, their claims proved
together over the family `Bool`. Nothing is closed here; `Closed.lean` does it. The docstring is
accurate. It is the only example file with a "## Main statements" list.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3 | import | `Lib.TaskQueue` | | keep | |
| 21-28 | open | eight lines; l.25 `open Formula` | | merge; remove l.25? | to verify |
| 30 | variable | `{S : Sig}` | | keep | |
| 35 | def | `twice S [Q]` | "The pump": `λ q, run q; run q` | rename | the docstring calls it the pump; `Examples.Twice.twice` is the function applied twice |
| 39 | def | `repeatInc S [Q]` | on `(q, l)`: increment `l`, put itself back into `q` | keep | |
| 43 | def | `through` | "The adapter": on `(x, a)`, call what the cell `x` holds at `a` | keep | |
| 45 | theorem | `through_known x f a` | from the cell `x ↦ f` and a claim of the task `f a`, the claim of the task `through (x, a)` is known | keep | a claim from a resource that is not persistent |
| 54 | variable | `[Q : TaskQueue S]` | | keep | |
| 56 | theorem | `twice_known q` | from the handle of `q`, the claim of the pump on `q` | keep | |
| 63 | theorem | `repeatInc_known q l` | from the handle and the cell, the claim of the counter | keep | the key theorem: `Sig.known_cofix_pure_step` through a library's interface |
| 80 | def | `application S [Q]` | start a queue, put the counter and the adapter-of-the-pump, run one task, return `#37` | keep | finding 2 |
| 86 | theorem | `application_spec` | at every generated knowledge: returns `#37` | keep | cited by `docs/two-foundations.md` §5 |
| 115 | def | `member S : Bool → Val` | the two members of the pair: increment the cell, put the other member | move | finding 1 |
| 122 | abbrev | `memberBody S p` | the reducts of the two calls, by hand | move | |
| 128 | theorem | `member_beta p b` | `member S b p` steps to `memberBody S p b` | move | |
| 134 | abbrev | `pairArg S q l` | the common argument | move | |
| 137 | theorem | `member_known q l` | for each `b`, from the handle and the cell at the parity of `b`, the claim of the member `b` | move | `Sig.known_cofix_map_pure_step` |
| 155 | def | `pairMain S [Q]` | start a queue, put the member `true`, run one task | move | |
| 160 | theorem | `pairMain_spec` | safe (`True`) | move | cited by `docs/two-foundations.md` §5 |

**Findings.**

1. **major (minimality)** — The pair (l.110-176, 67 lines) is the test
   `Tests/Interface/ClaimFamily.lean` again: the same five names (`member`, `memberBody`,
   `member_beta`, `pairArg`, `member_known`, at `ClaimFamily.lean:23, 28, 34, 38, 43`), the same
   shape of proof (`refine Sig.known_cofix_map_pure_step (fun G _ IH b => ?_) (member_beta _)`
   here at l.140, `Sig.known_cofix_map_pure_step_triple (fun G _ IH b => ?_) (member_beta _)` there
   at l.46), a queue in place of a cell. Its closed theorems say `True`
   (`Closed.lean:37`, `48`), and the parity it carries
   (`Clients.lean:138` `⌜n % 2 = bif b then 0 else 1⌝`) is observed by nothing: it is there so
   that the two members have different resources. Mutual claims over a family are `EvenOdd`'s
   subject. Recommendation: move the pair to `Tests/Interface/` (beside or into
   `ClaimFamily.lean`); `docs/two-foundations.md` §5 then cites the test.
2. **minor** — The result of `application` is a literal that the program ends with:
   `Clients.lean:84` `&Q.run q; #37)` and l.87 `{{ v, RET v; ⌜v = hl_val(#37)⌝ }}`. The
   postcondition looks like a computed result and checks only that the last line is reached; the
   two closing theorems (`Closed.lean:33`, `44`) inherit it. The counter cell is owned by the
   counter task for ever, so the client cannot observe it. Recommendation: return `#()` with the
   postcondition `True` and call the theorem safety, or make the count observable (for instance a
   lower bound in an invariant, read at the end); in either case not a magic number.
3. **minor** — `twice` (l.35) is documented as "The pump"; name it `pump`. The README table has
   `Twice.lean` two rows above this directory.
4. **minor (interface)** — If the pair stays: `memberBody` and `member_beta` (l.119-130) are
   12 lines that repeat the two bodies of `member` (l.116-117) with the argument substituted, to
   feed `hstep` of `Sig.known_cofix_map_pure_step`. Same gap as `EvenOdd` finding 2.
5. **nit** — `iapply Sig.known_le` is written out three times (l.95, 101, 168) before a lemma
   with a premise, where the other examples let the instance `Sig.fromAssumption_known` convert
   (`Callback.lean:87` `iapply skip_known`). A reader meets two idioms for "what is known holds at
   `G`"; one sentence in the usage guide on when the explicit rule is needed would do.
6. **nit** — "## Main statements" (l.14-15) appears in no other example; either all or none.

**To verify with Lean.** Delete l.25 (`open Formula`) and build.

**Good.** `repeatInc_known` (12 lines) is the example that an Iris reader should see after
`Callback.exchange_known`: the same self-reference, but through a library whose handle hides
where the tasks are kept, `Clients.lean:69-70` `wp_smart_apply Q.put_spec $$ [$Hq Hl] with -` /
`iapply IH`. `through_known` shows that a claim may be proved from a resource that is used up.
The file is written once and closed twice.

---

## 15. `Examples/TaskQueue/Closed.lean` (54 lines)

**Purpose.** Closes the two programs of `Clients.lean` at two implementations of `TaskQueue`:
the queue on the spin lock (`HeapLang/Lib/LockedQueue.lean`) at `queueSig`, and the mailbox
(`HeapLang/Lib/Mailbox.lean`) at `heapSig`. Four closing theorems, each a term. The docstring is
accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-6 | import | `Lib.SpinLock`, `Lib.LockedQueue`, `Lib.Mailbox`, `Examples.TaskQueue.Clients` | | keep | none redundant |
| 18-22 | open | five lines | | keep | |
| 27 | abbrev | `queueSig` | standard signature + spin-lock tokens | merge | third definition of `heapSig (ExtRes := GenMap TokenR)` (`LockClient.lean:153`, `ArrayClient.lean:125`) |
| 29 | instance | (anonymous) `Lock queueSig` | the spin lock | merge | the same instance at the same type as `LockClient.lean:155` |
| 31 | instance | (anonymous) `TaskQueue queueSig` | the locked queue | restate | finding 1 |
| 33 | theorem | `application_adequate_queue` | closed: `v = #37` | keep | cited by `docs/two-foundations.md` §5 |
| 37 | theorem | `pairMain_adequate_queue` | closed: `True` | move | with the pair |
| 42 | instance | (anonymous) `TaskQueue heapSig` | the mailbox, at the standard signature | restate | finding 1 |
| 44 | theorem | `application_adequate_mailbox` | closed: `v = #37` | keep | README main theorem |
| 48 | theorem | `pairMain_adequate_mailbox` | closed: `True` | move | with the pair |

**Findings.**

1. **minor** — The implementation that is closed is chosen by a global anonymous instance, and
   the statement does not show it. `Closed.lean:42`
   `instance : TaskQueue heapSig := Mailbox.instTaskQueue`, then l.44-45
   `theorem application_adequate_mailbox (σ : State) : Adequate (application heapSig) σ (fun v => v = hl_val(#37))`.
   The program `application heapSig` contains the code of the queue through an instance argument
   that a reader of the statement cannot see; only the theorem's name says "mailbox". And the
   instance is global, at the standard signature: the root module imports this file
   (`no-step-index/NoStepIndex.lean:122`), and `docs/no-step-index-usage.md` l.11-12 tells a user
   to `import NoStepIndex`, so every user has "the task queue of `heapSig` is the mailbox" in
   scope. The same holds for the five other anonymous instances of `Examples/`
   (`LockClient.lean:155`, `TwoLocks.lean:31`, `RwLockClient.lean:142`, `Closed.lean:29`, `31`).
   Recommendation: name the implementation in the closing statement, as
   `TwoLocks.lean:121` does
   (`twoLockClient twoLockSig HeapLang.SpinLock.instLock HeapLang.TicketLock.instLock`):
   `application (Q := Mailbox.instTaskQueue) heapSig`; or make the instances `local`.
2. **minor** — `queueSig` and its `Lock` instance (l.27-29) are `LockClient.lockSig` and its
   instance under other names. With both files imported there are two instances of
   `Lock (heapSig (ExtRes := GenMap TokenR))`.
3. **minor** — Two of the four theorems say `True` (l.37, 48) and two say `v = #37`
   (see `Clients` finding 2): none states a result of the computation.

**To verify with Lean.** That
`Adequate (application (Q := Mailbox.instTaskQueue) heapSig) σ (fun v => v = hl_val(#37))`
elaborates and is proved by `Sig.triple_adequacy application_spec σ` without the instance at
l.42.

**Good.** Four closing theorems in 17 lines, each `Sig.triple_adequacy <spec> σ`: the cost of a
second implementation for a client is one instance and one line. The mailbox needs no ghost state
beyond the standard signature, which shows that `heapSig` alone suffices for stored programs.

---

## 16. `Examples/RecursiveMailbox.lean` (185 lines)

**Purpose.** The only example of a formula node added by the user. A mailbox whose messages
are mailboxes needs a predicate that mentions its own invariant (in Iris a guarded fixpoint with a
later). Here the user adds a leaf node to the syntax of codes, one per location (`mailboxes`), and
gives its meaning (`mailboxAlgebra`): the body of the mailbox, in which the invariant of the same
node occurs. Then the handle `isMailbox`, three specifications of the library's programs at this
handle, a client with three nested mailboxes, closed at a signature with the node. The docstring
is accurate and states the Iris counterpart.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-4 | import | `Lib.Mailbox`, `Sig.Standard` | | remove 4 | arrives with the library |
| 20-27 | open | eight lines, among them `Ordinals (Ordinal)`, `Formula` | | keep | needed for the model-level part |
| 30 | abbrev | `mailN` | `nroot.@"mailbox"` | rename | the library's constant for the same string is `mailboxN` (`HeapLang/Lib/Mailbox.lean:36`) |
| 35 | abbrev | `mailboxes : Fragment.{1}` | the fragment: an operation is a location (lifted), no children | keep | model-level type, universe written by hand |
| 38-40 | variable | `{S A : Signature.{1}} {B : Type} [UCMRA B] [HeapLangIn B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] [FragmentIn mailboxes S] {r : Ordinal.{0}}` | the model-level context of an algebra | restate | finding 1; `S` is a `Signature` here and a `Sig` from l.63 on |
| 43 | abbrev | `mailboxForm l` | the formula that is the node of `l` | keep | |
| 48 | def | `mailboxAlgebra` | meaning of the node of `l`: the cell is empty, or holds a location whose node has an invariant; with the proof that this fits one rank up | keep | `fits` assembled by hand from five lemmas of the model |
| 55 | instance | `mailboxes_algebraFor` | registers the algebra for signatures that contain the fragment | keep | |
| 63 | variable | `{S : Sig} [FragmentIn mailboxes S.nodes] [AlgebraIn S.level mailboxAlgebra]` | every signature with the node | keep | repeated at l.85 and l.154-155 |
| 66 | abbrev | `mailboxCode l` | the code of the node | keep | |
| 70 | abbrev | `isMailbox m` | `m` is a location whose node has its invariant | keep | the library has `HeapLang.Mailbox.isMailbox Φ q` |
| 74 | instance | `mailboxCode_means l` | the code means the body in the user's words | keep | the body a second time |
| 87 | theorem | `newMailbox_spec` | making a mailbox gives the handle | merge? | finding 2 |
| 100 | theorem | `send_spec q m` | sending a mailbox `m` into a mailbox `q` | merge? | finding 2 |
| 115 | theorem | `take_spec q` | taking gives nothing or a mailbox | merge? | pinned by `Tests/Interface/Printing.lean:567-576` |
| 144 | def | `mailClient` | three mailboxes nested by two sends, then two takes | keep | |
| 154 | theorem | `mailClient_spec` | the result is `injl #()` or some `injr m` | keep | |
| 176 | abbrev | `mailboxSig` | `heapSig (extNodes := .single mailboxes)` | keep | |
| 178 | theorem | `mailClient_adequate` | closed: the result is `injl #()` or some `injr m` | keep | README main theorem |

**Findings.**

1. **major (interface)** — The example is written below the interface for about 30 lines
   (l.32-58 and 73-78), and this is the documented way (`docs/no-step-index-usage.md` §9, six
   steps). What Iris writes in one line (`isMailbox v := ∃ l, ⌜v = #l⌝ ∗ inv N (… ▷ isMailbox m)`,
   quoted at l.10) needs here, from `Model/`: `Fragment`, `Signature`, `Form`, `Form.put`,
   `Carrier`, `Algebra` (with `eval` and `fits`), `invAt`, `fits_pointsTo`, `Fits.exists`,
   `fits_pure`, `HasRank.fits`, `AlgebraFor`, `FragmentIn`, `AlgebraIn`, `InvIn`, `HeapLangIn`,
   `UCMRA`, `Code.ofForm`, `S.level.reduce`, `Sig.inv_ofForm`, three universe annotations and an
   ordinal. For instance `RecursiveMailbox.lean:48-52`:
   `def mailboxAlgebra : Algebra S A B GF r mailboxes where eval o _ _ := iprop(o.down ↦ … ∗ invAt ↑mailN r (mailboxForm (S := S) (A := A) l))`
   / `fits _ _ _ _ := (fits_pointsTo _ _ _).or (Fits.exists fun _ => (fits_pointsTo _ _ _).sep (Fits.exists fun _ => (fits_pure _ _).sep HasRank.fits))`.
   None of these names is in `HeapLang/Sig/`. A user who can write the rest of `Examples/` cannot
   write this file without reading the model. Recommendation: the interface needs a way to declare
   a predicate that occurs under its own invariant with the body written once, in `code(…)`
   words (a command, or a general node "the invariant of a family of codes indexed by `ι`" with the
   fitting proof found by instance search). Until then the README row should say that a node is
   written against the model, and `fits` should at least be found by instances.
2. **major (duplication, and a limit to state)** — The three specifications (l.87-136, 50
   lines) are the library's proofs again. `newMailbox_spec` (l.88-97) is
   `HeapLang/Lib/Mailbox.lean:68-78` but for `unfold isMailbox`; `send_spec` (l.102-113) is the
   library's l.84-96; `take_spec` (l.118-136) is the library's l.102-121, tactic for tactic. The
   library's handle `isMailbox Φ q` is parameterized by the code of the messages, and the natural
   reading of "a mailbox of mailboxes" is `Φ := ` the recursive code; the example does not do that
   and re-proves everything at a body of its own. If the reason is that the algebra of a node is
   written below every `Sig`, where the library's `mailboxInv Φ l : S.Code` does not exist, then a
   user's node cannot reuse a library's handle, and that is a limit the docstring must state. If
   there is no such reason, the example should instantiate the library and drop 50 lines.
3. **minor** — The body is written twice in two vocabularies and matched by a proof the reader
   must trust: `RecursiveMailbox.lean:49-50` (model words: `o.down ↦ …`, `invAt ↑mailN r …`) and
   l.76 (user words: `l ↦ …`, `isMailbox m`), linked by l.77-78
   `⟨funext fun G => (S.level.reduce mailboxAlgebra G _ _).trans (by simp only [isMailbox, Sig.inv_ofForm]; rfl)⟩`.
4. **minor** — `S` is a `Signature.{1}` at l.38 and a `Sig` at l.63, in one file; in the other
   18 files `S` is always a `Sig`. Name the first otherwise (`N`, as the field is `S.nodes`).
5. **minor** — The closing theorem checks the shape of the result only: l.179
   `(fun v => v = hl_val(injl(#())) ∨ ∃ m, v = hl_val(injr(&m)))`. That is all the handle gives
   (another thread could have taken the message), but run alone the program returns `injr` of the
   inner mailbox, and the README lists the theorem beside exact results. Say "safe, and the result
   is an option" in the README row.
6. **nit** — `mailN` (l.30) against the library's `mailboxN` for the same label; l.4 redundant
   import; the instance context `[FragmentIn mailboxes S.nodes] [AlgebraIn S.level mailboxAlgebra]`
   is written three times (l.63, 85, 154-155).

**To verify with Lean.** Whether `fits` at l.51-52 is found by `HasRank`/`Fits` instances
(`fits _ _ _ _ := HasRank.fits` or `inferInstance`-style); whether the library's
`HeapLang.Mailbox.send_spec`/`take_spec` apply at `Φ := fun m => …` built from `mailboxCode`
(finding 2); delete l.4 and build. `Tests/Interface/Extended.lean` and `Printing.lean` import this
file, so any change is checked against them.

**Good.** After l.78 the file is interface-level again: `iinv Hinv with (Hl | ⟨%m, Hl, #Hm⟩) Hclose`
(l.122) gives the body in the user's words, with the nested handle `isMailbox m` and no later, and
the client's proof (l.157-171) is 15 lines of `wp_smart_apply`. The docstring's comparison with
Iris's guarded fixpoint is exact and short.

---

## 17. `Examples/NestedLocks.lean` (154 lines)

**Purpose.** An outer lock protects a cell that holds an inner lock and its counter; the outer
lock's resource contains the inner lock's handle, which is itself an invariant. Two workers go
through the outer lock to the inner one and increment the counter; a third thread replaces the
inner lock by a fresh one. No claim is used. The point is that a library's handle can be stored in
another library's resource, which is a code: the handle has a code. Closed with the spin lock
outside and the ticket lock inside. The docstring is accurate except for a count (finding 1).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3 | import | `Examples.TwoLocks` | | restate | needed only for `twoLockSig` (l.25, 147) and, through it, the two lock libraries |
| 22 | open | `open Formula` | | remove | unused (to verify) |
| 27 | variable | `{S : Sig}` | | keep | |
| 33 | def | `work Lo Li` | take the outer lock, read the pair (inner lock, counter), release; take the inner lock, increment, release, return the new count | keep | |
| 45 | def | `replace Lo Li` | make a fresh counter and inner lock, store them in the cell under the outer lock | keep | |
| 54 | def | `nestedLocks S Lo Li` | set up, fork a worker and the replacer, run a worker | keep | |
| 66 | abbrev | `counterCode d` | code: `d` holds a non-negative integer | merge | identical in `LockedCallback.lean` (same name) |
| 71 | abbrev | `cellCode Li c` | code: `c` holds a pair (lock, counter) with the handle of that lock at that counter, for some ghost name | keep | the definition the file is about |
| 77 | theorem | `work_spec` | from the outer handle, a worker returns a positive integer | keep | 18 lines |
| 99 | theorem | `replace_spec` | from the outer handle, the replacer is safe | keep | 14 lines |
| 117 | theorem | `nestedLocks_spec` | at every pair of locks, the program returns a positive integer | keep | 24 lines |
| 146 | theorem | `nestedLocks_adequate` | closed at `twoLockSig` with the spin lock outside and the ticket lock inside: `∃ n, v = #n ∧ 0 < n` | keep | README main theorem; instances named in the statement |

**Findings.**

1. **minor** — The docstring counts three invariants where there are two.
   `NestedLocks.lean:7-9` "three invariants nested, the outer lock's storing the handle of the
   inner lock's, which stores the counter". The outer lock has one invariant
   (`HeapLang/Lib/SpinLock.lean:57-58`), its body holds the inner lock's handle, which is one
   invariant (`HeapLang/Lib/TicketLock.lean:80-81`), whose body holds the counter, a points-to.
   Two invariants, three levels of storage. Fix the sentence.
2. **minor (minimality)** — "A library's handle stored by its code in another resource" is shown
   three times in `Examples/` (here, `SentHandles.lean`, `LockedCallback.lean`) and once in
   `Tests/Interface/Saved.lean` (`stored_handle`). This file is the cleanest of the three. See
   cross-file F1 for which stay.
3. **minor** — The file imports another case study for a one-line signature (`TwoLocks`
   finding 2).
4. **nit** — l.22 `open Formula`; `counterCode` is defined again in `LockedCallback.lean`.

**To verify with Lean.** Delete l.22 and build; build with
`import NoStepIndex.HeapLang.Lib.SpinLock` + `...Lib.TicketLock` and a local `twoLockSig`.

**Good.** The proof is the Iris proof and says so ("the proof is Iris's, which has no later
either", l.11). Nothing in the three specifications shows that `Li.isLock γ lk (counterCode d)`
sits inside a code: the user writes it in `code(…)` at l.72-73 and instance search does the rest.
The quantifier at l.72 ranges over the lock's own type of ghost names (`γ : Li.name`), so the
example also shows a code quantifying over a type that the interface of a library provides. The
closing statement names both implementations.

---

## 18. `Examples/SentHandles.lean` (158 lines)

**Purpose.** Two programs in which the handle of one library travels as a message of another.
`sendLock`: a thread makes a cell with a lock, pushes the pair into a queue (itself on a lock) and
keeps using the lock; the main thread pops and uses the lock it receives. `sendJoin`: a thread
spawns a computation and sends its join handle, which is not persistent, through a mailbox; the
main thread takes it and joins. No claim is used. Closed three times. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3-6 | import | `Examples.TwoLocks`, `Lib.LockedQueue`, `Lib.Mailbox`, `Lib.Spawn` | | restate l.3 | `TwoLocks` only for `lockSig` and `ticketSig` (l.28-29) |
| 25 | open | `open Formula` | | remove | unused (to verify) |
| 31 | variable | `{S : Sig}` | | keep | |
| 37 | def | `sendLock S [L]` | program | keep or move | finding 1 |
| 46 | abbrev | `bitCode d` | code: `d` holds 0 or 1 | merge | `LockClient.cellBody` (`LockClient.lean:31`), which this file has in scope through its import |
| 50 | abbrev | `lockedCell [L] v` | code of a queue element: `v` is a pair (lock, cell) with the lock's handle at `bitCode` | keep | |
| 53 | theorem | `sendLock_spec` | at every lock: returns 0 or 1 | keep or move | 39 lines |
| 95 | theorem | `sendLock_adequate` | closed at `lockSig`: 0 or 1 | keep | README main theorem |
| 99 | theorem | `sendLock_ticket_adequate` | closed at `ticketSig`: 0 or 1 | keep | |
| 106 | def | `answer` | `λ _, #6 * #7` | keep | |
| 110 | def | `sendJoin` | program | keep | |
| 118 | abbrev | `spawnN` | namespace given to `Spawn.spawn_spec` | keep | |
| 121 | abbrev | `joinCode m` | code of a mailbox message: `m` is a location with the join handle of a thread that returns 42 | keep | |
| 124 | theorem | `sendJoin_spec` | returns 0 or 42 | keep | 24 lines |
| 151 | theorem | `sendJoin_adequate` | closed: 0 or 42 | keep | closed at `lockSig` (finding 3) |

**Findings.**

1. **minor (minimality)** — `sendLock_spec` is `LockClient.counterClient_spec` with a queue in
   the middle. The sender's l.62-66 and 71-77 are `LockClient.lean:49-53` and `58-64`; the
   receiver's l.83-93 are `LockClient.lean:66-76` word for word; `bitCode` is `cellBody`. The new
   content is five lines: l.58 (`LockedQueue.newQueue_spec lockedCell`), l.67-70 (push with the
   handle), l.79 (pop gives the handle). "A handle stored by its code" is `NestedLocks`' subject
   too. `sendJoin` is the half that adds something: the join handle owns a token, so it is moved,
   not shared (`SentHandles.lean:137` `wp_smart_apply Mailbox.send_spec $$ [$Hmb Hl] with -`).
   Recommendation: keep `sendJoin` (if the file stays), move `sendLock` to `Tests/Interface/`; or
   keep the file as the one place where four libraries meet and drop `NestedLocks`. Not both.
2. **minor (README)** — README "Main theorems" (`no-step-index/README.md:400-401`) describes
   `sendLock_adequate` as "a lock sent through a queue on a lock, three invariants deep". I count
   two invariants: the queue's lock (`HeapLang/Lib/LockedQueue.lean:60-62`, `isQueue` is one
   `L.isLock`) and the sent lock (l.51). Its resource `bitCode d` is a points-to. Same count as in
   `NestedLocks` finding 1; fix both or say "three levels".
3. **minor** — `sendJoin` has no lock, and is closed at the signature named after the lock:
   `SentHandles.lean:153` `Sig.triple_adequacy (sendJoin_spec (S := lockSig)) σ`. It works because
   the tokens of `Spawn` and of the spin lock are the same resource (`GenMap TokenR`). The names
   `lockSig`, `arraySig`, `queueSig` say who first needed the signature, not what is in it. One
   name by content (`tokenSig`), defined once.
4. **nit** — l.25 `open Formula` (to verify).

**To verify with Lean.** Delete l.25 and build; replace `bitCode` by `LockClient.cellBody` and
build.

**Good.** `sendJoin` is 6 lines of program and 24 of proof, uses four specifications of three
libraries with no glue, and its result is exact when a message arrives (42). `lockedCell` and
`joinCode` show the pattern for "the messages of a library are a family of codes over values".
The comments at l.61, 78, 132, 142 name the threads.

---

## 19. `Examples/LockedCallback.lean` (164 lines)

**Purpose.** The combination of `NestedLocks` and `Callback`: an outer lock protects a cell
that holds a callback with a persistent claim that it runs, together with the handle of an inner
lock that protects a counter. The callback `tick` takes both locks, increments the counter, and
stores itself back into the cell; its claim is proved by coinduction from the outer lock's handle
alone (`tick_known`). Two threads call the cell's callback; the main thread reads the counter.
Closed with the spin lock outside and the ticket lock inside. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 3 | import | `Examples.TwoLocks` | | restate | only for `twoLockSig` (l.26, 157) |
| 23 | open | `open Formula` | | remove | unused (to verify) |
| 28 | variable | `{S : Sig}` | | keep | |
| 34 | abbrev | `tick Lo Li lko lki c d` | the closure: take both locks, increment `d`, store itself in `c`, release | keep | written again inline in `ticks` (l.53-54) |
| 39 | def | `skip` | `λ _, #()` | merge | third copy (`Callback.lean:34`, `LockClient.lean:89`) |
| 42 | def | `call Lo` | read the callback under the outer lock and call it | keep | |
| 47 | def | `ticks S Lo Li` | program, 15 lines | keep | the longest program of the directory |
| 66 | abbrev | `runs f` | claim: `f #()` is safe | move | third copy (cross-file F2) |
| 70 | abbrev | `counterCode d` | code: `d` holds a non-negative integer | merge | `NestedLocks.lean:66`, identical with its docstring |
| 75 | abbrev | `cellCode Li lki c d` | code: `c` holds some `f` with `□ known(runs f)`, and `lki` is a lock of `Li` at `counterCode d` | keep | |
| 80 | theorem | `skip_known` | it is known that `skip` runs | merge | third copy of the 5-line proof |
| 86 | theorem | `tick_known` | from the outer handle, it is known that `tick` runs | keep | the key theorem; 16 lines |
| 105 | theorem | `call_spec` | from the outer handle, `call` is safe | keep | |
| 118 | theorem | `ticks_spec` | at every pair of locks and generated knowledge, the result is a non-negative integer | keep | 33 lines |
| 156 | theorem | `ticks_adequate` | closed: `∃ n, v = #n ∧ 0 ≤ n` | keep | README main theorem |

**Findings.**

1. **minor (minimality)** — Every mechanism of this file is the subject of another: the handle
   in a lock's resource is `NestedLocks`; the callback that stores itself with its claim is
   `Callback` (`tick_known` l.88-103 has the shape of `Callback.exchange_known`, with
   `LockedCallback.lean:102` `iapply hself $$ Hlko` for `Callback.lean:66`); the claim under a
   lock is `LockClient.callbackClient`; self-registration through a library's handle is
   `TaskQueue.Clients.repeatInc_known`. What is new is that they hold together in one resource
   (`LockedCallback.lean:76`
   `code(∃ f : Val, c ↦ f ∗ □ known(runs f) ∗ ∃ γ : Li.name, Li.isLock γ lki (counterCode d))`),
   "nested and impredicative at once" in the docstring's words. That is worth one example, as the
   last one a reader meets; it then should not redefine what the earlier ones define
   (finding 2). If the directory is cut to the minimum, this is the file that can go without
   losing a capability.
2. **minor** — Four declarations are copies: `skip` (l.39), `runs` (l.66-67), `counterCode`
   (l.70-71), `skip_known` (l.80-84), 13 lines with their docstrings, from `Callback.lean` and
   `NestedLocks.lean`. The file imports `Examples.TwoLocks` for a signature but not the files it
   copies from.
3. **minor** — The postcondition is weaker than what the program does:
   `LockedCallback.lean:119` `⌜∃ n : Int, v = hl_val(#n) ∧ 0 ≤ n⌝`. The main thread has itself
   called `tick` before reading (l.57-59), so the counter is at least 1; the inner lock's resource
   records only `0 ≤ n`. The theorem therefore says "safe, and the result is a non-negative
   integer", which `NestedLocks` says more sharply (`0 < n`). Either say so in the README row or
   drop the counter read (the claim is the point, not the count).
4. **nit** — l.23 `open Formula` (to verify). The inner handle need not be in the outer
   resource (the inner lock never changes); it is there so that `tick_known` needs the outer handle
   alone, which the docstring says.

**To verify with Lean.** Delete l.23 and build; replace l.39, 66-67, 80-84 by
`open Examples.Callback (skip runs skip_known)` with `import NoStepIndex.Examples.Callback`.

**Good.** `tick_known` is the strongest single proof in the directory for a reader who knows
Iris: a recursive closure that takes two locks of two implementations, one of whose resources
stores the closure's own specification, in 16 lines, with the self-reference on one line (l.102)
and no later. `call_spec` runs a claim that came out of a lock (`LockedCallback.lean:116`
`wp_smart_apply Sig.known_wp $$ Hf HΦ`). The closing statement names both locks.

<!-- APPEND-HERE -->
