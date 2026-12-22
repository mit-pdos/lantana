# NoStepIndex: Iris without step-index

A higher-order concurrent separation logic with invariants, higher-order ghost state and a
program logic for HeapLang, built with no step index and no later modality, in Lean 4. It uses
Transfinite Iris-Lean, at the revision the repository pins, for its resource algebras, the `BI`
interface, the proof mode, HeapLang and the definition of a language, and none of its
step-indexed models. It proves safety (`Sig.wp_adequacy`), and termination with the total
weakest precondition (`Sig.twp_total`); it has no fairness and no liveness. It has no `sorry` and
no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## A first look

The spin lock, in `HeapLang/Lib/SpinLock.lean`: the body of its invariant, a code, and the
handle.

```lean
/-- The body of the invariant of the lock of the cell `l`: an abbreviation, so that its meaning is
found from that of `R`, and a disjunction, so that `iinv` names each state (Iris-Lean's `∃ b`). -/
abbrev lockInv (γ : GName) (l : Loc) (R : S.Code) : S.Code :=
  code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)

/-- The lock `lk`, of the name `γ`, protects `R`: the invariant of its cell. -/
def isLock (γ : GName) (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∧ inv spinLockN (lockInv γ l R))
```

Taking the lock, in `HeapLang/Lib/SpinLock.lean`:

```lean
theorem acquire_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ isLock γ lk R }} hl(&acquire &lk) @ G ; ⊤ {{ RET hl_val(#()); locked γ ∗ P G }} := by
  wp_start
  iintro %Φ #Hlock HΦ
  wp_cofix as IH
  wp_rec
  wp_apply tryAcquire_spec $$ Hlock with %b Hb
  cases b
  · wp_pure
    iapply IH $$ HΦ
  · wp_pure
    simp only [↓reduceIte]
    iapply HΦ $$ Hb
```

An Iris user sees three differences from Iris-Lean's file of the same name. What an invariant
stores is a code, `S.Code`, which means a proposition at each knowledge `G` (`[R.Means P]`, and
`P G` in the postcondition), and opening it gives that proposition with no `▷`. The loop is
proved by `wp_cofix`, the coinduction of the weakest precondition, where Iris-Lean has `iloeb`.
The proposition `S.iProp` is that of a signature `S : Sig`, which a library takes as its one
parameter and a closed proof chooses, where Iris has `iProp Σ` and `inG`.

## Where to read

1. [`docs/no-step-index-usage.md`](../docs/no-step-index-usage.md): for a user who knows Iris:
   a first proof beside Iris-Lean's, what is the same and what differs, signatures, codes,
   triples, claims, the libraries, how to extend the logic, the tactics, what is not here.
2. [`docs/two-foundations.md`](../docs/two-foundations.md): the theory: the two foundations,
   their combination and the formula layer, what to expect from the Lean files, a glossary.
3. [`docs/consistent-knowledge.md`](../docs/consistent-knowledge.md): consistent knowledge in
   full, with its proofs on paper.
4. [`docs/no-step-index-review-guide.md`](../docs/no-step-index-review-guide.md): for a
   reviewer: the critical path, which is `Model/`, `ProgramLogic/` and `IProp.lean`, in the
   order to read it; what is off the path and need not be read; and every file with what it is
   for in at most two sentences.

## The idea

Each paragraph names the section of `docs/two-foundations.md` that explains it.

**Stratification** (§2): what is stored has a rank. Ghost state of rank `r` stores only
propositions about the world below `r`, so the world is a tower built by recursion on the rank,
and storage is exact: two saved propositions under one name are equal (`savedProp_agree`), and
an invariant opens to its body (`Formula.Code.handle_acc`). A user meets it as the rank of what
an invariant's body mentions, found by instance search (`HasRank`); a signature's rank is `ω` by
default (`heapSig`).

**Consistent knowledge** (§3): a claim about a program that refers to itself. What is known is
consistent with the validity of the claims (`Lattice.known_consistent`), and a claim is
established by coinduction (`Lattice.known_coind`), guarded by a step of its program. A user
meets it as `known(…)`, the claims that a cell or an invariant stores in place of a weakest
precondition under `▷` (`Sig.known_cofix_pure_step`, `Sig.known_wp`). The two foundations meet
in one induction (§4): what is known fits at the rank of what it refers to (`fits_known`).

**The formula syntax** (§5): codes, nodes and asks. A code is a formula of a syntax whose
*nodes* build propositions, each read by an algebra (`Formula.Level.reduce`), and whose *asks*
are kinds of claim, each answered by a validity (`Formula.Level.eval_ofClaim`). The core has the
connectives, handles, calls, total calls and stored updates; a user adds a node, where Iris has a
guarded recursive predicate, or an ask. What is known is one for every library at once
(`Formula.Theory.known_consistent`). The pattern of fragments follows CRIS-lean (see `NOTICE`).

The layers below the interface are general in the world, the decoder of the claims and the call
specification of a program: `Model/` and `ProgramLogic/`, with their tests in `Tests/Model/` and
`Tests/ProgramLogic/`.

## Layout

The critical path, the theory, is `Model/`, `ProgramLogic/` and `IProp.lean`: a file there
imports only files there and `Prelude/`, and the interface rests on each of them. The rest is off
the path; `docs/no-step-index-review-guide.md` says what each part is and why a reviewer of the
theory need not read it. With the files and lines of each directory under `NoStepIndex/`:

| Directory | Files | Lines | What |
|---|---|---|---|
| `Model/Order/` | 2 | 631 | lattices, parameterized coinduction |
| `Model/Logic/` | 3 | 760 | the logic over a world, ownership through a component |
| `Model/Tower/` | 5 | 956 | ranks, the tower of worlds, fitting, `HasRank` |
| `Model/Ghost/` | 5 | 929 | ghost state by name, labels, saved propositions |
| `Model/Inv/` | 10 | 1794 | invariants, masks, bounds, the ordinals as ranks |
| `Model/Knowledge/` | 4 | 313 | validities, what is known |
| `Model/Combined/` | 1 | 98 | where the two foundations meet |
| `Model/Formula/` | 10 | 1677 | nodes, asks, theories, codes and their meaning |
| `IProp.lean` | 1 | 26 | the propositions of the program logic |
| `ProgramLogic/WeakestPre/` | 10 | 2487 | the weakest preconditions, call specifications, adequacy |
| `ProgramLogic/Knowledge/` | 4 | 641 | the rules of claims |
| `ProgramLogic/Formula/` | 4 | 1065 | the calls and the total calls, as asks |
| *off the path:* | | | |
| `Prelude/` | 1 | 140 | facts about Iris-Lean's types |
| `ProofMode/` | 5 | 1012 | namespaces, `iinv`, `code(…)`, `wp_cofix` |
| `Extensions/` | 14 | 1726 | theory the interface does not use: polarity, the floor, levels above, linking, guarded proofs |
| `Lib/` | 5 | 1065 | tokens, ghost variables and maps, monotone numbers; the heap |
| `HeapLang/` | 8 | 2697 | HeapLang: state, arrays, laws, tactics, adequacy |
| `HeapLang/Sig/` | 8 | 2202 | the interface: `Sig`, notation, triples, claims |
| `HeapLang/Lib/` | 19 | 2964 | the verified libraries |
| `Core.lean` | 1 | 138 | the umbrella of all of the above |
| `Examples/` | 19 | 2728 | the case studies |
| `Tests/` | 61 | 10614 | the tests |
| `Limits/` | 11 | 1086 | the witnesses of the limits |

`NoStepIndex.lean` imports every module; the gate's programs are in `scripts/`.

The libraries of `HeapLang/Lib/`, each a port of Iris-Lean's file of the same name in
`Iris/HeapLang/Lib/` unless said: `Arith.lean`, `Array.lean`, `Assert.lean`, `Counter.lean`,
`Diverge.lean`, `LandinsKnot.lean` (recursion through the heap, by triple claims), `Lock.lean` (the
interface of a lock), `NondetBool.lean`, `Par.lean`, `Quicksort.lean`, `RwLock.lean`,
`RwSpinLock.lean`, `Spawn.lean`, `SpinLock.lean`, `TicketLock.lean`, `Unwrap.lean`; and with no
counterpart, `TaskQueue.lean` (an interface whose tasks are stored programs), `LockedQueue.lean` and
`Mailbox.lean` (its two implementations).

The case studies of `Examples/`, each closed from every state:

| File | What |
|---|---|
| `LockClient.lean` | clients of a lock, at every lock; one stores a callback |
| `ReadOnlyCell.lean` | a cell made read-only, `l ↦□ v`, read by two threads |
| `TwoLocks.lean` | the same clients at the ticket lock, and at two locks |
| `CounterClient.lean` | the monotone counter |
| `ParClient.lean` | two threads in parallel on a counter |
| `RwLockClient.lean` | readers and a writer on a reader-writer lock |
| `ArrayClient.lean` | an array made, cloned and read by two threads at halves |
| `Callback.lean` | a callback that stores itself in the cell it calls |
| `StoredTask.lean` | tasks that store themselves, run by a thread |
| `EvenOdd.lean` | two functions that call each other through cells; termination |
| `Reentrant.lean` | a callback that re-enters its caller |
| `LandinsKnot.lean` | the factorial by Landin's knot; termination |
| `Twice.lean` | a specification taken as an argument; a stored function |
| `TaskQueue/Clients.lean`, `TaskQueue/Closed.lean` | tasks that put tasks, at both queues |
| `RecursiveMailbox.lean` | a mailbox of mailboxes: a node of the user |
| `NestedLocks.lean` | a lock in a lock: an inner lock's handle in an outer lock's resource |
| `SentHandles.lean` | a lock sent through a queue on a lock, a join handle through a mailbox |
| `LockedCallback.lean` | a callback under a lock that holds a lock, which re-registers itself |

`Tests/Interface/` tests the interface (its printing, its codes, a user's ghost constructor, a
signature with each kind of extension, the adequacy forms, linking at a signature);
`Tests/Model/`, `Tests/ProgramLogic/` and `Tests/HeapLang/` test the layers below and the
tactics. `Limits/Model/` and `Limits/ProgramLogic/` hold the witnesses of the limits.

## Main theorems

The gate checks every declaration of the package for axioms (step 6 of "How to check"). A main
theorem states what a part of the package establishes, for a reader who does not read its
proofs: a law of a foundation, a rule that the clients of a part build on, the point where two
parts meet, a closed case study, or the witness of a stated limit. For the reader,
`scripts/Axioms.lean` counts two lists, which that check covers like every other declaration:
the closed theorems, the statements about executions, and the main theorems below; the gate
compares the second list with this section.

Ownership through a component and under a name, in `Model/Logic/Own.lean`:

- `ownOf_updateV`: an update of an element of a component is a basic update of its ownership.
- `ownNamed_alloc`: a fresh ghost name for any valid element, which may depend on the name.

Ghost state, labels and saved propositions, in `Model/Ghost/`:

- `not_fits_ownIn`: valid ghost state of rank r that is not below the unit does not fit at r.
- `ReadsNative.read_repr`: an interpretation that reads native labels reads the native label of
  a proposition that fits at r as the proposition itself.
- `storable_nativeOnlyInterp_iff`: with native labels only, a rank stores exactly what fits at it.
- `WithNative.storable_extend_iff`: with native labels beside the labels of a family, a rank
  stores exactly what fits at it and what the interpretation reads the labels of the family as.
- `savedProp_alloc`: a fresh ghost name for any proposition that a rank can store.
- `savedProp_agree`: two saved propositions under one ghost name are equal.
- `savedPred_agree`: two saved predicates under one ghost name are equal.

Invariants and masked updates under a bound, in `Model/Inv/`:

- `fupd_pure_keep`: a pure fact proved under a masked update from a resource is proved with the
  resource kept, by cases on the fact.
- `invAt_alloc_open`: an invariant allocated open, under every bound that contains its rank: its
  handle at once, at the mask without its namespace, and its body only when it is closed.
- `fupd_soundness`: a pure fact under a masked update under a bound, at the full mask, from the
  ownership of a valid base is true.
- `fits_fupd`: a masked update under the bound of the rank b, above the rank zero, at a decoder
  that fits below b, at every mask, of what fits at b fits at b.
- `not_fits_fupd_top`: a masked update under the top, to the false proposition, fits at no rank,
  so what is stored in an invariant is stated under a rank.

What is known, at a cut, its characterization, along a well-founded order, in
`Model/Knowledge/`:

- `Lattice.known_consistent`: what is known is consistent, with no hypothesis.
- `Lattice.known_coind`: what is valid at every generated knowledge that contains it is known.
- `Lattice.same_known`: validities that agree at the knowledges the first generates know the same.
- `Lattice.knownAt_consistent`: what is known at a cut is consistent for the validity itself.
- `Lattice.knownAmong_le_known`: no class closed under meets and the validity knows more.
- `Lattice.knownAmong_generated`: what is known is the greatest robust knowledge for the class
  that the validity generates.
- `Lattice.knownStrat_consistent`: knowledge along a well-founded order, each stratum read at the
  knowledge of the strata below, is consistent at every stratum where it is admissible.

Where the two foundations meet, in `Model/Combined/KnownFits.lean`:

- `fits_known`: if the validity preserves fitting at b, what is known fits at b.
- `fits_knownAt`: so does what is known at a cut that fits at b.
- `same_known_of_fitsAll`: validities that agree at the knowledges that fit know the same, if one
  preserves fitting.
- `storable_and_fits_known`: a body read at what is known, as which the interpretation reads a
  label of rank r at the knowledges that fit at succ r, is stored at r by that label, and it fits
  at succ r, where an interpretation that reads native labels stores it.

The weakest preconditions, in `ProgramLogic/WeakestPre/`:

- `gwp_cofix`: coinduction, in the place of Löb induction: a family of configurations satisfies
  the weakest precondition at a hypothesis if it does at every hypothesis that contains it and
  the family.
- `pwp_adequacy`: a weakest precondition against no call, at the full mask, with a pure
  postcondition, from a premise initial under the bound, is adequate: no reachable thread is
  stuck, and a value that the main thread returns satisfies the postcondition.
- `twp_total`: a total weakest precondition against no call, from an initial premise, makes every
  run terminate.

The closing of a call specification, in `ProgramLogic/WeakestPre/Call.lean`, and linking with a
library that the client does not see, in `ProgramLogic/WeakestPre/Simulation.lean` and
`Extensions/ProgramLogic/WeakestPre/Link.lean`:

- `CallSpec.pwp_close`: a call specification whose calls each take one step against an ambient
  one, into the weakest precondition against their union, is removed from that weakest
  precondition.
- `CallSpec.pwp_close_union`: two call specifications that call each other are removed together,
  when each call of the first takes one step against the ambient one and each call of the second
  one step against the first and the ambient one.
- `gwp_mono_callSpec_persistent`: a persistent proposition moves a weakest precondition to
  another call specification, when with it every call of the first satisfies the second with the
  proposition added to the family that the call is given.
- `CallSpec.pwp_close_frame`: the closing, at a mask that contains a given set of names, of a
  call specification whose calls take their step there from persistent handles, when the ambient
  calls keep the handles above those names.
- `CallSpec.pwp_link`: a client verified against the specification of a library is linked with
  it, under the same bound and at its mask enlarged by the names of the library, without seeing
  its persistent handles or its invariants.

The rules of a known claim, in `ProgramLogic/Knowledge/Claims.lean`:

- `Claims.known_consequence`: a known claim and a resource give the known claim about the same
  expression at a larger mask whose postcondition follows from the resource and its own, after a
  masked update.
- `Claims.known_cofix_map`: coinduction over a family mapped into the claims: parts whose claims
  run each other are known together.
- `Claims.valid_of_fupdLe`: a first step under a bound and decoder that those of the knowledge
  extend, whose calls are calls of the ambient specification or runs of claims from their
  validity, gives the validity of a claim.

The rules of a claim in a position, in `ProgramLogic/Knowledge/Positions.lean`, the predicates that
move along a polarity, in `Extensions/Model/Knowledge/Polarity.lean`, and the replacement of the
knowledge in them, in `Extensions/ProgramLogic/Knowledge/Replacement.lean`:

- `Claims.known_of_plain`: the plain weakest precondition at every generated knowledge gives the
  known claim.
- `Claims.known_of_fupdLe`: so does a weakest precondition under a bound and decoder that those of
  every generated knowledge extend.
- `Claims.plain_known_of_fupdLe`: where the bound and decoder of every generated knowledge extend
  those of what is known, the plain weakest precondition at what is known is the known claim.
- `Claims.mixed_intro`: a wand between known claims, from the validity of its output at every
  generated knowledge.
- `Moves.wand`: a wand moves, its left side along the flipped polarity.
- `Moves.comp`: a predicate that moves, read through predicates that move, moves.
- `Claims.withdraw`: a predicate that moves, at what is known, gives itself at the plain weakest
  preconditions, given bridges at its negative claims.
- `Claims.deposit`: a predicate that moves, at the plain weakest preconditions, gives itself at
  what is known, given bridges at its positive claims.
- `Claims.Generated.positive`: a predicate that moves with no negative claim, at what is known,
  gives itself at every generated knowledge.

The formula layer, in `Model/Formula/`, with the stored updates of `Model/Formula/Updates.lean`:

- `Formula.Level.eval_ofClaim`: an ask reads as the knowledge at its claim, at every knowledge.
- `Formula.Level.fits_eval`: at a knowledge that fits at succ r, a formula reads as what fits
  there.
- `Formula.Level.reduce`: a node reads by the algebra installed for its fragment.
- `Formula.Level.interp_native`: a native leaf of any rank reads as its lift, at every level and
  knowledge.
- `Formula.Theory.valid_inject`: in a theory, the validity at the claim of a local claim is that
  of the validity installed for its fragment.
- `Formula.Theory.known_consistent`: what is known in a theory is valid at what is known, at the
  claims of every library at once.
- `Formula.Theory.fits_known`: when every validity of a theory preserves fitting at succ r, what
  is known fits there.
- `Formula.Theory.restrictLocal_known`: in a signature with one slot, what is known, restricted
  to the local claims, is what the installed validity knows on the local claims.
- `Formula.Level.Above.fupdLe`: the bound and decoder of a level above a level at a knowledge,
  which reads the formulas of the ranks below as the lower level reads them there, extend at every
  knowledge those of the lower level at that knowledge.
- `Formula.Code.handle_acc`: the invariant of a code opens to its meaning at every knowledge.
- `Formula.Code.native_handle`: the handle of the native code of a proposition is the
  invariant with that body, at the same rank, by definition.
- `Formula.Theory.storedUpdate_elim`: a known stored update runs at what is known, from its
  initial mask to its final mask.

The libraries of the calls and of the total calls, in `ProgramLogic/Formula/`:

- `Formula.Theory.known_plain`: a known call claim gives its plain weakest precondition at what is
  known, against the ambient call specification alone.
- `Formula.Theory.known_wp`: the call claim of a family of codes runs with their meanings as its
  postcondition.
- `Formula.Theory.Generated.valid_of_fupdLe`: a first step under a bound and decoder that those of
  a generated knowledge extend, whose calls are calls of the ambient specification or runs of the
  claims known in the theory, gives the validity of a call claim at that knowledge.
- `Formula.Theory.withdraw`: a predicate that moves, at what is known, gives itself with the call
  claims run, given bridges at its negative call claims.
- `Formula.Theory.deposit`: a predicate that moves, with the call claims run, gives itself at
  what is known, given bridges at its positive call claims.
- `Formula.Level.Above.import_plain`: the weakest precondition below of a call claim of codes,
  against an ambient call specification, gives its promoted claim known above, in a theory whose
  calls are installed against a larger one.
- `Formula.Level.Above.import_known`: a call claim known below gives its known claim above, when
  each ambient call below is a call above or a run of a claim known above.
- `Formula.Theory.known_total`: a known total call claim gives its total weakest precondition at
  what is known, by induction on its measure.

The interface at a signature, in `HeapLang/Sig/`:

- `Sig.triple_adequacy`: a triple at what is known, from emp, with a pure postcondition, is
  adequate from every state.
- `Sig.wp_adequacy`: a weakest precondition at what is known with a pure postcondition is
  adequate from every state.
- `Sig.twp_total`: a total weakest precondition at what is known terminates from every state.
- `Sig.total_triple_adequacy`: a total triple at what is known, from emp, with a pure
  postcondition, is adequate and terminates from every state.
- `Sig.inv_alloc`: an invariant is allocated from what its code means.
- `Sig.inv_alloc_self`: an invariant is allocated from what its code means given the invariant
  itself.
- `Sig.inv_acc`: an invariant opens to what its code means, with no later.
- `Sig.storedUpdate_elim`: a known stored update runs at what is known.
- `Sig.known_le`: what is known is in every generated knowledge.
- `Sig.known_wp`: a call claim that a knowledge holds runs at it.
- `Sig.known_wp_triple`: a triple claim that a knowledge holds runs at it, from its precondition.
- `Sig.known_intro_pure_step_triple`: a triple claim is known if its program takes a pure step
  into a program that has the triple at every generated knowledge.
- `Sig.known_cofix_pure_step`: a call claim is known if its program takes a pure step into a
  weakest precondition at every generated knowledge that holds the claim.
- `Sig.known_cofix_map_pure_step_triple`: a family of triple claims is known together if each
  takes a pure step into a program that has its triple at every generated knowledge that holds
  them all.
- `Sig.known_consequence_triple`: a triple claim follows from a known one by consequence.
- `Sig.known_of_twp_triple`: a total triple claim of measure n is known if its program has a total
  weakest precondition at every generated knowledge, given the total claims of smaller measures.
- `Sig.known_twp_triple`: a known total triple claim gives the total weakest precondition at
  what is known.

The libraries, in `HeapLang/Lib/`:

- `HeapLang.SpinLock.acquire_spec`: taking the spin lock gives the token and what the protected
  code means.
- `HeapLang.LandinsKnot.landinsKnot_spec`: the knot of a functional runs as the functional does,
  given the claims of the function it is given.
- `HeapLang.LandinsKnot.landinsKnot_total_spec`: the same for termination, by a measure.
- `HeapLang.Quicksort.sortAndCheck_adequate`: Iris-Lean's quicksort, closed: building, sorting
  and checking a list returns true from every state.

The case studies, closed from every state, in `Examples/`:

- `Examples.LockClient.counterClient_adequate`: a client of a lock, at the spin lock.
- `Examples.TwoLocks.twoLockClient_adequate`: a client of two locks, at a spin lock and a ticket
  lock.
- `Examples.ArrayClient.arrayClient_adequate`: an array made and cloned by the array library, read
  by two threads at half of each array.
- `Examples.Callback.demo_adequate`: a callback that stores itself in the cell it calls.
- `Examples.StoredTask.mainPar_adequate`: tasks that store themselves, beside a thread that runs
  them.
- `Examples.EvenOdd.parity_adequate`: two functions that call each other through two cells.
- `Examples.EvenOdd.parity_terminates`: the same terminates.
- `Examples.Reentrant.step_adequate`: a callback that re-enters its caller.
- `Examples.LandinsKnot.main_adequate`: the factorial by Landin's knot.
- `Examples.LandinsKnot.main_terminates`: the same terminates.
- `Examples.Twice.storedClient_adequate`: a stored function with the claims of a specification
  taken as an argument.
- `Examples.TaskQueue.Closed.application_adequate_mailbox`: tasks that put tasks, at the mailbox.
- `Examples.RecursiveMailbox.mailClient_adequate`: a mailbox of mailboxes, by a node of the user.
- `Examples.NestedLocks.nestedLocks_adequate`: a lock in a lock, the spin lock outside and the
  ticket lock inside.
- `Examples.SentHandles.sendLock_adequate`: a lock sent through a queue on a lock, three
  invariants deep.
- `Examples.LockedCallback.ticks_adequate`: a callback under a lock that holds a lock, whose claim
  takes both locks and re-registers it.

The limits, in `Limits/Model/` and `Limits/ProgramLogic/`:

- `Limits.Model.Diagonal.not_fits_diagonal`: at an interpretation that reads the native labels,
  the diagonal of its decoder at a rank does not fit at the rank.
- `Limits.Model.FloorHandle.floor_invAt`: the floor of the handle of an invariant at the rank of
  its label is false.
- `Limits.Model.NegativeFixpoint.no_negative_fixpoint`: no proposition is equivalent to the
  persistent statement that it entails falsity.
- `Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags`: two formulas that read alike
  have distinct tags.
- `Limits.Model.UpdateLimit.not_storedUpdate_elim_generated`: a stored update is not eliminated at
  every generated knowledge, since the knowledge where every claim is true is generated.
- `Limits.Model.WorldUpdate.not_monotone_worldUpd`: a world-relative update is not monotone in the
  world.
- `Limits.ProgramLogic.LinkingLimit.not_licence_le`: a licence that is closed need not be
  included in the runs of the known claims at the top knowledge.
- `Limits.ProgramLogic.NoSameRankImport.not_fupdLe_top`: no import within one rank: the bound and
  decoder at the top knowledge do not extend those at what is known.
- `Limits.ProgramLogic.PlainNotKnown.not_known_of_plain`: the plain weakest precondition at what is
  known does not give the known claim.
- `Limits.ProgramLogic.PlainNotKnown.not_negative_elim_plain`: what takes the known claim need not
  take the plain weakest precondition.
- `Limits.ProgramLogic.PlainNotKnown.not_known_wand_of_plain_wand`: a wand between plain weakest
  preconditions gives none between the known claims.
- `Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff`: at any theory with the calls
  installed, for a call claim at the full mask and a knowledge whose claim runs, the plain weakest
  precondition gives the claim exactly when the claim holds from nothing.
- `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain`: the plain weakest precondition does
  not give the known claim of a task whose β-redex takes a step on every heap either.
- `Limits.ProgramLogic.PlainNotKnownTask.ne_plain`: in the formula world, no knowledge equals at
  the call claims its plain weakest preconditions.
- `Limits.ProgramLogic.PlainNotKnownTask.ne_valid`: in the formula world, no knowledge equals its
  validity.
- `Limits.ProgramLogic.UnguardedImport.not_unguarded`: without the guard, the import of a weakest
  precondition whose first step may already run the licence is unsound, under every bound and at
  every decoder: a library and its callback would prove a stuck call safe.

## Limits

`docs/two-foundations.md` states each limit of the logic beside what it limits, with the witness
that proves it: in §1, that a meaning that refers to itself has no solution in general; in §2 and
§3, what each foundation cannot do, and in §3 the limits of linking; in §5, those of the formula
layer ("The limits"). What the package does not have is listed once, in its §6, "What you will
not find", and for a user in `docs/no-step-index-usage.md` §12. Each limit has its witness in
`Limits/`; the main theorems above include at least one of each file.

## How to check

From `no-step-index/`: `lake build` builds the package (its dependencies are read from
`../.lake/packages`), and `scripts/check-all.sh` runs nine steps, each of which can fail:

1. the build, with no warning and no `sorry`, so with no finding of the linters that
   `lakefile.toml` switches on;
2. the layering (`scripts/check-layers.py`): the model and the libraries of `Lib/` reach no
   program logic, the model and the program logic no library of `Lib/`, the program logic no
   object language, each directory imports exactly its row of the table, so that the critical
   path imports nothing off it but `Prelude/`, every file of the path is one the interface
   rests on, the theory of knowledge assumes no monotonicity outside its monotone case and the
   comparison of a monotone map with the envelope (`le_env_of_monotone`), the two foundations
   stay apart in the model, the root files import every module, and every file is a module of
   the form of "Conventions", with its module docstring and no line over 100 characters;
3. the citations (`scripts/check-citations.py`): every declaration, module and path cited in a
   comment of the package, in this file, in the four documents of "Where to read" and in
   `docs/total-correctness-calls.md` exists (the names of the environment are dumped by
   `scripts/AllNames.lean`);
4. the review guide lists every file once, the files of the critical path in its section and
   no other there, a file after the files it imports, with its length and what it is for in at
   most two sentences (`scripts/check-guide.py`, whose option `--fix` rewrites the lengths);
5. Batteries' linters report exactly the findings listed in `scripts/LintAll.lean`;
6. no axiom is declared, nothing uses `sorry`, and no declaration of the package depends on an
   axiom other than `propext`, `Classical.choice`, `Quot.sound` (`scripts/Axioms.lean`), whose
   main theorems are those of this file;
7. the naming lint reports exactly the findings of `scripts/naming-allow.txt`, each with its
   reason, and no declaration name contains a part of `scripts/naming-dropped.txt`, a word that
   the terminology does not use (`scripts/naming-lint.sh`);
8. the proofs of the design of total correctness against a call specification
   (`docs/total-correctness-calls.md`), in `../docs/total-correctness-calls/TotalCalls.lean`, a
   file outside the library, elaborate against the built package with no error and no warning,
   and depend on no axiom other than those three;
9. the statements of the closing theorems of the interface unfold to definitions of the
   critical path and, off it, only of the signature, the heap and HeapLang's state
   (`scripts/StatementBase.lean`, which prints them by file), and the review guide gives their
   counts.

## Conventions

- Paths in comments and documents are relative to `NoStepIndex/`, or else to `no-step-index/`; a
  document of `docs/` is named from the repository (`docs/two-foundations.md`).
- Every file is a module: `module`, its imports, each a `public import`, its module docstring,
  and its declarations in one section, `@[expose] public section`, or
  `@[expose] public noncomputable section` in a file whose definitions are noncomputable, closed
  at its last line, so that every declaration is public and every definition unfolds for an
  importer. No line is over 100 characters. Rule R8 of `scripts/check-layers.py` checks the form,
  the module docstring after the imports and the length of the lines; the programs of the gate
  under `scripts/` are plain files, which import each module whole, with the bodies of its
  theorems.
- The package builds under the linters of Iris-Lean: the options of `lakefile.toml` are those of
  `../lakefile.toml`.
- The core declares in `NoStepIndex`, but for `Prelude/`, which declares in the namespaces of
  Iris-Lean's types, and the interface, which declares in `NoStepIndex.Sig`. A library declares
  in `NoStepIndex.HeapLang.<File>`, a case study in `NoStepIndex.Examples.<File>`, a test in
  `NoStepIndex.Tests.<Directory>.<File>` and a limit in `NoStepIndex.Limits.<Directory>.<File>`,
  and the documents cite them so (`Examples.Callback.demo_adequate`). The interfaces of the
  libraries are classes in `NoStepIndex.HeapLang` (`HeapLang.Lock`). Two exceptions: as the
  pattern of a third party's fragment, `Formula.Code.and` (`Tests/ProgramLogic/Formula/Link.lean`),
  and the instances at the naturals, in the namespaces of their classes (`RankLe.nat_zero`,
  `Tests/Model/Ranks/Naturals.lean`).
- Names follow Iris-Lean's conventions, which are Mathlib's (`docs/naming.md`).
- Comments hold only what the code does not say. A module docstring says what its file is for,
  its one idea and its main statements; a definition has a docstring of a line or two (the
  linter asks for it), and a theorem has one only where its name and its statement do not say
  what a reader needs, such as the reason for a hypothesis.

## Provenance

The design comes from notes on ordinal levels
(`ordinal-semantic-levels-for-higher-order-separation-logic.md`), on positive recursion
(`positive-recursion-and-wp-inside-invariants.md`) and on relational tests
(`fixed-points-of-relational-tests.md`), and from the proposals of separate foundations and of a
formula language (`separating-lantana-foundations.md`, `lantana-two-foundations-proposal.md`,
`lantana-cris-syntax.md`), kept as [records](../docs/history/no-step-index/README.md).
