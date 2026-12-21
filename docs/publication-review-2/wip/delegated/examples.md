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
   and `NestedLocks.nestedLocks_adequate` (`NestedLocks.lean:147-151`) and
   `LockedCallback.ticks_adequate` show that same fact with a program that needs it.
   Recommendation: delete `twoLockClient*` (or move it to `Tests/Interface/`), keep l.26-39 as the
   last section of `LockClient.lean`, and README "Main theorems" then lists
   `callbackClient_ticket_adequate` for "the same proof at another lock".
2. **minor** — The file is the home of three signatures that other examples import:
   `ticketSig` (l.29) used by `SentHandles.lean:106`, `twoLockSig` (l.117) used by
   `NestedLocks.lean:148` and `LockedCallback.lean:157`. So three case studies import a fourth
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

<!-- APPEND-HERE -->
