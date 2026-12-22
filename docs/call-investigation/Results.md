# Results of the extended investigation

Outcome of the [plan](Alternatives.md#plan-and-milestones), written on 2026-12-22. The
[evaluation](Evaluation.md) of the guarded-claims study ended in three next steps; all three
were carried out, and the second went further than planned.

| | Milestone | Outcome |
|---|---|---|
| M1 | Evaluation and revised proposal | [Evaluation.md](Evaluation.md), [Alternatives.md](Alternatives.md), revisions in [README.md](README.md) and [Handoff.md](Handoff.md) |
| M2 | Parked proofs | Proved, with adequacy and two machines. A caller's continuation is stored as it is |
| M3 | Adoption into the package | Three extension modules and three tests; the package gate passes |
| M4 | The HeapLang loose end | Closed: the guarded rule is complete for HeapLang |
| P1–P5 | A second round on parked proofs ([Parked.md](Parked.md)) | Parked proofs are a library of the prototype, with no second judgment; they carry data, return values and duplicable tokens; five of their restrictions are proved necessary |

## M2. Parked proofs work

A weakest precondition that can open an invariant cannot be stored in that invariant. The
parked weakest precondition `pkwp` stores it elsewhere: the proof of a suspended continuation
is handed to the adequacy proof at a program step, as the proof of a forked thread is, and an
exclusive first-order token stands for it. The design of
[Alternatives.md](Alternatives.md#parked-proofs) held as written.

**The theory** ([Park.lean](CallStudy/Park.lean), [ParkAdequacy.lean](CallStudy/ParkAdequacy.lean)),
for every language and state interpretation of the package:

| Statement | Meaning |
|---|---|
| `parkPre_monotone` | The step functional is monotone: the recursive occurrence is only positive |
| `pkwp_unfold : pkwp x ⊣⊢ handoff x ∨ parkPre pkwp x` | A parked weakest precondition is a token's handoff or a step that may park |
| `parkPre_park` | **Deposit.** At a step, any `entry W φ = ∀ x, interp φ x -∗ W x` is exchanged for a token `tk.tok n φ` |
| `pkwp_handoff : tk.tok n φ ∗ interp φ x ⊢ pkwp x` | **Withdraw.** A token runs at once, where its contract's condition holds |
| `tok_entry : tk.tok n φ ⊢ entry pkwp φ` | The token entails the wand it was exchanged for |
| `pwp_pkwp : pwp β d ∅ ⊥ E e Φ ⊢ pkwp (E, e, Φ)` | An ordinary weakest precondition is a parked one |
| `resolve` | Between two steps, a chain of handoffs ends in a real step: it is bounded by the unspent entries |
| `pkwp_adequacy` | From an initial premise with an empty table, the program is `Adequate`, for thread pools with forks |

**Two machines**, each verified down to a theorem `safe : Adequate boot (false, true) _` with
no hypothesis, and each with the negative control `bad_flag`: the same program is not adequate
from the bad flag, so the resource captured in the parked proof is what makes it safe.

- [ParkSwitch.lean](CallStudy/ParkSwitch.lean): one hart, a process and a scheduler that
  switch through a slot. `yield_spec` holds for an **arbitrary** family `W` and an
  **arbitrary** entry of the caller, which it parks as given; `yield_wp` is its instance at a
  finished proof. The scheduler's entry is proved once, by coinduction: it parks itself again
  and hands off to the process. The contracts of the two contexts mention each other's token,
  with no recursive definition.
- [ParkMigrate.lean](CallStudy/ParkMigrate.lean): two harts. The token of the suspended
  process is kept in an invariant of **rank zero**, below the bound of the program
  (`fits_tok`, `fits_body`; the decoder accepts a body only if it fits). The hart that polls
  first takes the token out of the invariant and resumes the process (`poll_wp`, `migrates`).

In both, the client's entry captures the exclusive resource `free`, which its contract does
not mention. This is the shape that `Opaque.no_deposit` and `Selected` show the consistent
tables of family A must refuse: a proof made once, at no table, with a private resource in it.

**What this does not show.** The machines have five and six instructions and no registers; the
resume point of a contract is fixed. `pkwp` has no rules for binding, for weakening a mask or
for an update before an immediate handoff, and is not yet relative to a `CallSpec`. Nothing is
proved about liveness of a parked proof. The mechanism is established; a proof of xv6's
`swtch` with it is not.

The [second round](#second-round-how-far-parked-proofs-go) removes the first two of these
limits. Liveness and a real machine remain.

## Second round: how far parked proofs go

[Parked.md](Parked.md) holds the plan, the statements and the limits. In short:

| | Finding | Where |
|---|---|---|
| P1 | **No second judgment.** Parking and handing off are two operations of one call specification, `calls`, and the parked judgment is the package's `gwp` against it. Binding, masks, updates, coinduction, the HeapLang rules and tactics apply unchanged. A token is run at a subexpression and its postcondition returns to the evaluation context. `pkwp` is strictly smaller and is now only the first prototype | `ParkCalls.lean`, `ParkHeap.lean`, `ParkKnown.lean` |
| P2 | **It carries data.** One specification of `swtch` for all saved contexts, program points and contracts, and for an arbitrary entry of the caller. A scheduling library is generic in the type of contracts; a client adds its own. Every process forks a process in every round, and keeps a private cell across unboundedly many switches | `ParkContext.lean` |
| P3 | **Duplicable use.** Recursion through the store (the package's factorial by Landin's knot) needs only an exclusive token that is parked again at each run. Concurrent callers get a persistent token; it is sound as an operation usable at once, provided a persistent entry begins with a step or an exclusive operation | `ParkKnot.lean`, `ParkPersist.lean`, `ParkPersistHeap.lean` |
| P3 | **No new adequacy proof either.** The judgment against the operations is included in the package's weakest precondition of a closed program at a larger state interpretation, which holds the pool (`run_le_pwp`); `pwp_adequacy` does the rest | `ParkPersist.lean` |
| P4 | **A resource that does not mention the judgment needs nothing new.** A pool in the state interpretation holds, for instance, an update at the bound of the program, which fits in no invariant; another thread withdraws and runs it (helping, with no measure) | `ParkStore.lean` |
| P5 | **Limits.** Six restrictions are backed by theorems: for five, a program that gets stuck has a proof without them, or the statement is refuted. The rest are argued or open | [Parked.md](Parked.md#limits) |

**A correction.** The first round's paper remark, and my plan for P3, said that a persistent
token cannot be run at once and can be run after a step. That is not the right line. A
persistent token *can* be run at once if its entry begins with a step or an exclusive
operation (`pcalls_adequacy`). If an entry may be an arbitrary proof, a program that gets
stuck has a proof whether or not the handoff waits for a step (`loose_stuck`,
`loose_stuck_guarded`). The condition belongs on the entry, not on the handoff.

## M3. The package has the guarded rule, the retained knowledge and the exact call rules

Under `no-step-index/NoStepIndex/Extensions/`, with `HeapLang/Sig` untouched:

| Module | Content | Names in the study |
|---|---|---|
| `ProgramLogic/Knowledge/Guarded.lean` | `Claims.obligations`, `guarded`, `valid_of_guarded`, `resume`, `establish`, `cofix_step`, for every `J`; `guarded_eq_valid`, `known_guarded` and `AtRank.fits_known_guarded` when no claim returns, in particular `guarded_eq_valid_of_empty` | `Direct`, `Tail` |
| `Model/Knowledge/Retained.lean`, `Monotone.lean` | `Lattice.retain`, `retained`, `GeneratedRetained`; `retained_consistent`, `known_le_retained`, `GeneratedRetained.build`, `apply_retained_le`, `known_eq_retained` for a monotone validity | `Retain` |
| `ProgramLogic/Knowledge/Retained.lean` | `Lattice.retainedWand` and its rules; `Claims.retained`, `retained_wp`, `retainedWand_of_guarded`, `AtRank.fits_retained` | `Frame` |
| `ProgramLogic/WeakestPre/Exact.lean` | `CallSpec.pwpConf_union_le_iff` (`close_iff`), `pwpConf_le_iff_guarded`, `pwpConf_family_le_iff_wf` (`staged_iff`), `pwpConf_triples_le_iff_target` and the others | `Comparison`, `Rules` |

Tests: `Tests/ProgramLogic/Knowledge/GuardedStored.lean`, `RetainedTask.lean`,
`ExactCalls.lean`. Not ported: `Retain.library` and `registry`, `Rules.auxiliary_iff`, and
the separation `Revival`. No main theorem was added to the package's list.

The retained knowledge is thereby available for the second review's decision D1 with its rule
set and both comparisons. Redefining `known` remains the theory lane's decision.

## M4. The guarded rule is complete for HeapLang

[HeapReturns.lean](CallStudy/HeapReturns.lean) proves more than the plan asked.

- `wf_fill`: a return through an evaluation context `fill Ks` decreases the number of
  constructors outside values, so `Returns` restricted to those contexts is well-founded.
- `context_fill`: **every** function of the semantic class `Context` on HeapLang is some
  `fill Ks`. The proof probes the context with a load from the heap: the context must carry a
  step that reads an arbitrary value `v` and continue with `v ()`, which pins its shape.
- Hence `wf_returns` and `heap_direct_eq_valid : direct A β = valid A β`, for every family of
  claims, with no hypothesis.

The conjecture of the plan that a context outside `fill` might exist was wrong. The result is
not ported to the package.

## What the results change

1. **The opaque continuation can be stored without a step index and without a uniform proof.**
   The evaluation's central negative finding stands for family A and is no longer the end of
   the matter. Depositing a proof costs a program step; withdrawing costs none.
2. **The invariant stores a token of rank zero.** No weakest precondition, no claim and no
   knowledge is in it, so the predicativity of storage is not in the way.
3. **Linearity is not the price.** An exclusive token that is parked again gives sequential
   re-entry, and a persistent token gives concurrent callers; `known` combines with both
   (`ParkKnown.lean`). The price is that a specification of a stored proof is *nominal*: a
   value satisfies a contract because a token for it exists, and the type of contracts is
   fixed once for a closed program.
4. **For HeapLang, proving a claim as a guarded weakest precondition loses nothing.**
5. **Parked proofs are a library, not a change of the logic.** They are a call specification
   whose implementation is an inclusion into the package's judgment at a larger state
   interpretation. What is new against a pool of plain resources is exactly that an entry
   mentions the judgment.

## What to do next

1. Try the two MachCSL pilots of the [handoff](Handoff.md#if-assigned-the-machcsl-pilot) with
   parked proofs: `ProofSwtch` passing `HΦ` unchanged by `swtch_spec`'s shape, then
   `ParkCap`. This is the test that the small machines cannot replace.
2. Move the library into the package under `Extensions/`: `calls` and `pcalls` with their
   rules, adequacy through `run_le_pwp`, and the pool of resources with `supd`. Derive the
   adequacy of `calls` from that of `pcalls` and drop the proof by hand. Three general lemmas
   belong to the model in any case: `initial_choose` next to `initial_ownBase`,
   `not_fits_fupd` in the place of its special case for `False`, and `fresh_wsat` made public.
3. State what a parked proof owes for fairness, and whether the total weakest precondition
   has a parked form.
4. Try a higher-order library in the nominal style (the package's `Twice` or `Callback`), and
   let a contract be a formula of the formula layer, with a node for tokens, so that `interp`
   is the decoder's and the type of contracts is the type of formulas.
5. Restate the derived rules for `callsAt` and store a known claim that parks.
6. Decide D1 with `Lattice.retained` in hand; port `heap_direct_eq_valid` if the guarded form
   is to stand inside `known` for HeapLang.

## Checks

The package gate was run on the tree in which the package changes were merged (`85530df6`);
the later commits, the second round included, change only files of this directory. The study
check was run on the final tree of the second round.

- `no-step-index/scripts/check-all.sh`: all nine steps pass. 471 build jobs, 6,042
  declarations checked for axioms, the 13 expected lint findings, 45 naming findings all in
  the allow-list.
- [check.sh](check.sh): the package builds with warnings fatal, then 57 study modules compile
  with warnings fatal; [Audit.lean](Audit.lean) walks 2,186 declarations. (After the first
  round: 49 modules and 1,517 declarations.)
- Both audits report only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`.
