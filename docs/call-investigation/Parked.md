# Parked proofs: expressiveness and limits

The first round ([Results.md](Results.md#m2-parked-proofs-work)) established the mechanism: a
proof of a suspended continuation is handed to the adequacy proof at a program step, an
exclusive first-order token stands for it, and the token turns back into the wand it stands for
([Alternatives.md](Alternatives.md#parked-proofs)). It was shown on two machines of five and six
instructions. This note plans and records a second round, which asks how far the mechanism
goes and where it stops.

## Questions

| | Question | Why it matters |
|---|---|---|
| Q1 | Is a new judgment needed, or is parking an operation of the existing one? | A second weakest precondition would repeat the rule set, the proof mode and the libraries |
| Q2 | Does it work in a language with return values and evaluation contexts? | The first round covered only whole continuations of a hart |
| Q3 | Does it combine with `known` claims and ambient call specifications? | Parked proofs are linear; duplicable specifications are the business of `known` |
| Q4 | Does it carry data: resume points, several processes, processes created at run time? | xv6's `swtch`, `sched` and `fork` need all three |
| Q5 | Can a parked proof be duplicable, and at what price? | A trap vector or a stored recursive closure is entered many times |
| Q6 | Can something other than a weakest precondition be parked? | Iris stores view shifts in invariants for helping; the prototype's `known` needs a measure there |
| Q7 | Must the type of contracts be fixed for the whole program? | A library should state its switch without knowing its clients' contracts |
| Q8 | What cannot be done, and which restrictions are necessary? | A limit is worth more as a theorem than as a remark |

## Milestones

Study files stay under `CallStudy/` and are added to [check.sh](check.sh) and
[Audit.lean](Audit.lean). Each milestone ends with no `sorry`, no new axiom, and its result
recorded [below](#results).

| | Milestone | Answers | Deliverable |
|---|---|---|---|
| P1 | One judgment | Q1, Q2, Q3 | `ParkCalls.lean`, `ParkHeap.lean` |
| P2 | A machine with data | Q4, Q7 | `ParkContext.lean` |
| P3 | Duplicable tokens | Q5, Q8 | `ParkPersist.lean` |
| P4 | Parked resources | Q6, Q8 | `ParkStore.lean` |
| P5 | Limits | Q8 | This note |

Two subagents. One takes P1 and then P3, which extends the adequacy proof of P1. The other
takes P2 and then P4; both are independent of P1, since P2 uses the judgment of the first
round, which P1 embeds into the new one.

### P1. One judgment

**Conjecture.** Parking and handing off are two operations of a *call specification*, and the
parked weakest precondition is the package's own `gwp` against it:

```lean
def Park.calls (tk) (interp) : CallSpec where
  spec W E e Q := ⌜toVal e = none⌝ ∗ ∃ E₀, ⌜E₀ ⊆ E⌝ ∗
    ((∃ n φ, tk.tok n φ ∗ interp φ (E₀, e, Q))                       -- hand off here
     ∨ (∃ Ψ, parkPre W (E₀, e, Ψ) ∗ ∀ v, Ψ v -∗ Q v))                -- a step that parks
```

A call of the package happens in an evaluation context and returns to it, so a token for a
*subexpression* can be run in the middle of a computation. The contract's condition must be
monotone in the postcondition. What is new is then one theorem: adequacy of
`pwp β d (Park.calls tk interp) ⊥`, in the place of closing the specification by
`pwp_close`. Every rule of `gwp`, the coinduction tactic, the HeapLang rules, a further
ambient library and the licence of a family of claims come with the package.

1. `ParkCalls.lean`: the call specification with its laws; the derived rules for handing off
   and for a step that parks; `pkwp ≤ pwp (Park.calls)`; adequacy.
2. `ParkHeap.lean`: HeapLang. A callback whose proof captures a private resource is stored
   in a cell under an invariant and run once by another thread, through a load and a call in
   an evaluation context, with the package's HeapLang rules.
3. A family of claims over the ambient `Park.calls`: a `known` claim whose proof hands off,
   or a parked proof that runs a `known` claim.

Retreat: if a law of `CallSpec` fails for this specification, say which and why, and prove
the rules for binding, masks and updates for `pkwp` directly.

### P2. A machine with data

`ParkContext.lean`:

1. A machine with a table of saved contexts and one instruction `swtch a b` for all of them.
   A contract carries the context and the saved program point, so the type of contracts is
   infinite.
2. One specification of `swtch`, generic in both contexts, in the program point and in the
   caller's entry.
3. The specification is stated over an arbitrary type of contracts with an embedding of the
   library's own, so that a client adds contracts without touching the library.
4. A scheduler and processes over a run queue under an invariant that holds the tokens. A
   process creates a process at run time. Each process keeps a private resource, which no
   contract mentions, across several switches.
5. Adequacy with no hypothesis, and a negative control.

### P3. Duplicable tokens

*This plan was changed after P1, and its expectation about the limit turned out wrong; see the
[result](#p3-duplicable-use-two-answers-and-a-corrected-limit).*

A persistent entry with a persistent token. The paper argument of the first round says it
cannot be run at once and can be run after a step, so it should be a *guarded hypothesis* of
`gwp`, discharged by the pool.

1. Adequacy with persistent entries.
2. Recursion through the store in HeapLang (Landin's knot), with no step index and no proof
   uniform in a table.
3. The limit: with persistent tokens run at once, a stuck program has a proof.

### P4. Parked resources

A view shift at the bound of the program fits in no invariant below that bound. Can it be
parked?

**Conjecture.** A resource that does not mention the judgment needs nothing new. The state
interpretation is a proposition with no rank, it is defined before the judgment, and a proof
holds it at every step. So a pool of resources with exclusive tokens can live *inside the state
interpretation*, and the unchanged judgment and the unchanged adequacy theorem serve. What is
new in parked proofs is then exactly the dependency of the entry on the judgment.

1. A wrapper of the state interpretation with a pool; deposit and withdrawal at a step.
2. Helping: one thread parks its own update at the bound of the program; another thread
   withdraws it and runs it on its behalf.
3. The limit: an entry of a parked proof cannot be held this way.

### P5. Limits

What the rounds establish as necessary, what is absent by construction, and what stays open:
liveness of a parked proof, total correctness, a condition that mentions the judgment itself,
and modularity of the type of contracts.

## Results

### P1. Parking is an operation of the existing judgment

The conjecture holds with the sketched definition
([ParkCalls.lean](CallStudy/ParkCalls.lean)). `calls β d tk interp` is a call specification
with two operations, a handoff and a step that parks, and its four laws hold by construction.
The parked judgment is `gwp β d J r g` for any `J` above `calls`.

| Statement | Name |
|---|---|
| A token and its contract's condition at `(E₀, e, Ψ)` run the subexpression `e` of `ctx e`; the context continues from `Ψ` | `gwp_handoff` |
| The same, and the continuation may use the guarded hypotheses: a handoff is a guard | `gwp_handoff_guarded` |
| Park an entry at the first step of `e`; the proof of `e` is an ordinary `pwp … ∅ ⊥` whose postcondition receives the token | `gwp_park` |
| The same at an atomic step inside an opened invariant, so that the token goes into the invariant | `gwp_park_atomic` |
| A token turns back into the wand that was parked | `tok_entry` |
| The judgment of the first round is included, if no contract is resumed at a value | `pkwp_le_pwp` |
| Adequacy of `pwp β d (calls β d tk interp) ⊥`, in the shape of the first round's theorem | `pwp_calls_adequacy` |
| Adequacy with a further library closed by `pwp_close` above `calls` | `pwp_calls_adequacy_close` |

So the answer to Q1 is that **no second judgment is needed**. The one new theorem is the
adequacy; binding, masks, updates, coinduction, the HeapLang rules and tactics, and further
libraries are the package's.

**Return values and contexts (Q2).** In [ParkHeap.lean](CallStudy/ParkHeap.lean) a thread
allocates a private location, builds a closure over it and stores the closure in a shared cell.
The proof of the closure owns the private location; it is parked at the atomic step of the
store, and its token goes into the cell's invariant of rank zero (`store_task`, for an
arbitrary closure and an arbitrary proof of its contract). The main thread takes the closure
with `xchg` and evaluates `f #() + #1`: the token hands off the call `f #()` inside the
context `□ + #1`, and the postcondition of the contract flows back to the context
(`run_task`). `main_adequate` has no hypothesis: from every state the program is safe and
returns `43` if it returns. The proofs use `wp_pures`, `wp_load`, `wp_store` and the
invariant rules of the package unchanged.

**With `known` (Q3).** A family of claims takes `calls` as its ambient specification
([ParkKnown.lean](CallStudy/ParkKnown.lean)). A claim whose precondition gives a token is
known by the handoff alone (`known_of_handoff`); a known claim is an entry that can be parked
any number of times (`known_entry`); and the consumer of `ParkHeap.lean` is proved as a known
claim that runs itself through its own knowledge and ends in a handoff (`consume_known`).

**What the first round's judgment was.** It is strictly smaller than the new one
(`not_pwp_le_pkwp`: a token for a stuck subexpression proves `#0 #() + #1` against `calls`,
and `pkwp` cannot hand off below the top of a configuration). It also ran a token at a value,
which a call cannot; `value_of_le` shows that the unconditional inclusion would make every
contract's condition at a value give the postcondition by itself.

**Corrections to the plan.** A contract's condition need not be monotone in the
postcondition: the caller chooses `Ψ`, and the wand `Ψ v -∗ Q v` absorbs the weakening.

### P2. The mechanism carries data

[ParkContext.lean](CallStudy/ParkContext.lean) has one hart, a memory of numbers, saved
contexts and a run queue, and the instructions `sched`, `push`, `swtch`, `fork`, `create`,
`alloc`, `incr` and `loop`. All seven requirements are met.

```lean
theorem swtch_spec {a b n : Nat} {w : Word} {pc ret : Code} {φ ψ : K} :
    cell a w ∗ cell b (.ctx pc) ∗ tk.tok n ψ ∗ entry interp W φ ∗
      (∀ m, tk.tok m φ -∗ cell a (.ctx ret) -∗ cell b (.ctx pc) -∗ interp ψ (at_ pc)) ⊢
    pre tk interp W (at_ (swtch a b ret))
```

This one specification serves every switch of the file: scheduler to process, process to
scheduler, and a direct switch between a worker and its helper. It is stated for every type
`K` of contracts, every `interp`, every family `W` and every entry of the caller.

| Requirement | Where |
|---|---|
| Saved program points are data; contracts `proc c pc` and `back c` form an infinite type | `Sched`, `schedInterp` |
| The scheduling library chooses contracts, so it takes an embedding of `Sched` into `K` with a two-way law | `Embedding`, `yield_spec`, `fork_spec`, `sched_wp` |
| A client adds its own contract and the library is not changed | `Peer`, `Contract := Sched ⊕ Peer`, `transfer_spec` |
| The run queue is under an invariant of rank zero that holds the tokens of the queued contexts, for a queue of any length | `queueInv`, `fits_queueBody` |
| Every process forks a new process in every round | `process_wp`, `fork_spec` |
| A worker's cell and its helper's cell are in no contract and no invariant, and are carried across unboundedly many switches | `running`, `helping` |
| Closed adequacy; two negative controls; a witness that the run is not vacuous | `safe`, `shared_cell`, `empty_context`, `creates` |

**Two rules were missing** and are now in [Park.lean](CallStudy/Park.lean).
`parkPre_park_after` parks an entry that is chosen after the step: the contract of a new
context names its address, which exists only then. `pkwp_coind_reach` is coinduction over
whole rounds of a loop: the hypothesis describes the heads of the loops only, and an entry
parked in the middle of a round may assume it.

**Observations.**

- The embedding asks for little: a map and a two-way law. It need not be injective, since a
  token is never inverted.
- A library's conditions mention tokens over the whole of `K`, so they take the tokens and
  the embedding as parameters. There is no circularity, because the tokens are defined before
  the conditions: mutual reference between contracts is free.
- A context that yields cannot enqueue itself before the switch, because its token does not
  exist until that step. The token goes to the scheduler through the contract `back c`, and
  the scheduler puts it into the queue's invariant. This is the window that xv6 covers by
  holding `p->lock` across `swtch`.
- Parked proofs that capture other tokens need no extra work.

### P3. Duplicable use: two answers, and a corrected limit

**Exclusive tokens already give recursion through the store**
([ParkKnot.lean](CallStudy/ParkKnot.lean)). The program is the package's own
`Examples/LandinsKnot.lean`, the factorial of 5 by Landin's knot. There is no invariant, no
`known` and no persistent token. The proof of the tied function captures the cell of the knot.
Each run loads the cell and, at that step, parks the same proof again with the cell in it, for
a new token; the entry that is parked is the coinduction hypothesis (`knot_entry`). The
contract's postcondition returns a token, so a caller can call again. `main_adequate` returns
`120` from every state. Two rules were added to `ParkCalls.lean` for it: `gwp_park_pure`
(park at a pure step) and `gwp_park_after` (park an entry chosen after an atomic step, from
what the step returns).

What one exclusive token gives is *one entry at a time* (argued in the module comment, not
proved):

- Between the handoff and the step that parks again no token exists. A second caller that
  arrives then has nothing to hand off, even if an invariant normally holds the token.
- What the entry captures is not available to the caller while the function runs.
- If all that the entry captures is persistent, whoever knows the proof can park a copy for
  each call. A persistent token is needed when a caller meets a stored function whose proof it
  does not know and the number of concurrent callers is not bounded.

**Persistent tokens** ([ParkPersist.lean](CallStudy/ParkPersist.lean)). A persistent entry is
parked at a physical step for a persistent token, which any number of threads use at once.

```lean
abbrev pentry … W φ := □ ∀ x, pinterp φ x -∗ wpStep β d (calls β d tk interp) W x
def pcalls β d tk interp pk pinterp :=
  calls β d tk interp ∪ (deposits β d pk (pentry …) _ ∪ phandoffs pk pinterp)

theorem gwp_phandoff (hJ : phandoffs pk pinterp ≤ J) (ctx) [Context ctx] (he) (hE : E₀ ⊆ E) :
    pk.tok n φ ∗ pinterp φ (E₀, e, Ψ) ∗ (∀ v, Ψ v -∗ gwp β d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ
theorem pcalls_adequacy …   -- as pwp_calls_adequacy, with `pk.auth []` and `pcalls`
```

*My design was wrong in one respect, and the proof corrected it.* I had asked for two
conditions: an entry begins with a physical step, and a handoff is allowed only after a
physical step. Only a condition on the **entry** is needed, and it is weaker than mine: the
entry's proof begins with one layer against `calls`, that is with a physical step *or with an
operation of the exclusive tokens*. The handoff then needs no guard at all. It is a third
operation, usable at once, and it counts as progress like any call. A handoff to a persistent
entry ends in the first layer of the entry, so a chain of handoffs is still bounded by the
number of exclusive entries that are not spent.

The token is given *before* the entry is proved (`gwp_deposit_pure`, `gwp_deposit_after`), so
an entry can use its own token through an invariant that is allocated at the same step.

**The example** ([ParkPersistHeap.lean](CallStudy/ParkPersistHeap.lean)). A closure is tied
to its own cell; it calls itself through the cell and increments a shared counter with
`faa`. Two threads load the cell and call its content at the same time, with no lock and no
waiting. The cell's invariant says "some closure with a persistent token", so a caller knows
neither the code nor the proof of what it loads (`call_stored`). `main_adequate` has no
hypothesis. There is no `known` and no exclusive token in the file.

**How adequacy is proved, and what it shows.** `pcalls_adequacy` is not a new proof by
induction on runs. The pool of entries goes into a *larger state interpretation* (`poolG`),
and the judgment against `pcalls` is included in the package's weakest precondition of a
closed program at that state interpretation:

```lean
theorem run_le_pwp (x) : run β d tk interp pk pinterp x ⊢
    @pwpConf … (poolG β d tk interp pk pinterp (run β d tk interp pk pinterp)) β d ∅ ⊥ x
```

The package's `pwp_adequacy` does the rest. Nothing is circular: the pool mentions the
judgment at the *original* state interpretation, which is defined before the pool. So parked
proofs are a **library of the prototype**: a call specification (`calls`, `pcalls`) whose
implementation is not a closing by `pwp_close` in the same state interpretation, but an
inclusion into the judgment at a larger one.

**Storing a claim that parks.** A claim known against `calls` could not be stored at a rank,
for want of `PreservesFits`. `callsAt b` is `calls` with the postconditions of its operations
required to fit at `b`; it is below `calls` (`callsAt_le`), so adequacy carries over, and it
preserves fitting (`preservesFits_callsAt`) when the tokens and the conditions of the
contracts fit at `b`. The derived rules are not restated for `callsAt`, and no example stores
such a claim.

### P4. A resource that does not mention the judgment needs nothing new

The conjecture holds as stated ([ParkStore.lean](CallStudy/ParkStore.lean)). The judgment is
`pwp β d ∅ ⊥` and the adequacy theorem is the package's `pwp_adequacy`.

```lean
def supd (S : State → iProp B GF) (P : iProp B GF) := ∀ σ, S σ -∗ |==> (S σ ∗ P)

theorem pwp_supd (he : toVal e = none) :
    supd stateInterp P ∗ (P -∗ pwp β d ∅ g E e Φ) ⊢ pwp β d ∅ g E e Φ

abbrev withPool S tk res := fun σ => S σ ∗ pool tk res
theorem deposit  : res φ ⊢ supd (withPool S tk res) (∃ n, tk.tok n φ)
theorem withdraw : tk.tok n φ ⊢ supd (withPool S tk res) (res φ)
```

A *state update* `supd` may use the state interpretation, and it runs wherever a proof holds
the state interpretation, that is, at an expression about to take a step (`wpPre_supd`,
`gwp_supd` for a call specification under which the expression is no call). The pool is a
table of contracts with the resources of its unspent entries, and it is a part of the state
interpretation. The state interpretation has no rank, so neither have the contents of the pool.

**Helping.** Thread A owns a key, and an invariant holds `free ∨ key`. A deposits the update
`fupd bound D ⊤ ⊤ free`, whose proof captures the key and opens the invariant, and stores the
token in an invariant of rank zero. Thread B knows neither the key nor the first invariant: it
finds the token, withdraws the update, runs it, and its next instruction is safe only because
of `free`. `not_fits_shift` proves that the update does not fit at rank zero, which is the only
rank below the bound of this program, so no invariant of the program could hold it. `safe` has
no hypothesis; `bad_flag` is the negative control, and `helps` is a run in which B does help.

**What the pool cannot hold**, and what this says about parked proofs:

- *A proof of the judgment.* The judgment is defined from the state interpretation, so a pool
  inside the state interpretation that holds `∀ x, interp φ x -∗ pwp x` would be defined from
  itself, and not monotonically: the state interpretation occurs in a weakest precondition on
  both sides of a wand. This is a remark about the definition and not a theorem. The program's
  judgment therefore cannot *name* such a pool; it names the tokens only, through `calls`.
  The adequacy proof can still keep the entries in a state interpretation, at the judgment
  that is already defined (`run_le_pwp` of P3). **What is new in parked proofs is therefore
  exactly the dependency of an entry on the judgment, and it costs one inclusion between two
  state interpretations.**
- *A use of the pool itself.* `res` is fixed before `supd`. A second pool above the first may
  use the first (`supd_withPool`), so there is a tower of pools, each speaking of those below.
  This is the stratification by ranks again, one level at a time, above the world.

**Further statements.**

| Statement | Name |
|---|---|
| A deposit is no masked update: the state is necessary, and `pwp_supd` fails at a value | `not_deposit_fupd`, `not_supd_fupd` |
| A deposit, its withdrawal and further state updates run before one instruction | `supd_bind` |
| A persistent pool is sound with no guard: `□ res φ` goes in for a persistent token | `persistentDeposit`, `persistentWithdraw` |
| An update at the bound, to any postcondition, fits at no rank below the bound unless it is provable from nothing (the package has this for `False`) | `not_fits_fupd` |
| A ghost name allocated by an update can be fixed before the program logic is set up | `initial_choose` |

The last one answers a usability worry. `ProgramG` is an instance that `pwp_adequacy` fixes
before its own update, so a state interpretation that mentions an allocated ghost name seemed
to need a fixed name in the initial resource. `initial_choose` turns an initial premise that
gives `∃ a, Q a` after a basic update into one for a fixed `a`; it does not depend on parking.

**The contrast in timing.** A parked resource is deposited and withdrawn at the *start* of a
step, any number of times, and withdrawal needs an expression about to step. A parked proof is
deposited at the *end* of a step, and its token runs with no step at all.

## Answers

| | Question | Answer |
|---|---|---|
| Q1 | Is a new judgment needed? | No. Parking and handing off are operations of a call specification, and the judgment is the package's `gwp`. Not even a new adequacy proof is needed: the judgment is included in the package's at a larger state interpretation |
| Q2 | Return values and evaluation contexts? | Yes. A token is run at a subexpression and its postcondition flows back to the context; the HeapLang rules and tactics apply unchanged |
| Q3 | With `known` and ambient call specifications? | Yes. A known claim may end in a handoff, and a known claim is an entry that is parked any number of times. Storing such a claim at a rank needs `callsAt` |
| Q4 | Data, several processes, creation at run time? | Yes, with one specification of `swtch` |
| Q5 | Duplicable parked proofs? | Sequential re-entry needs nothing more than an exclusive token that is parked again. Concurrent callers need a persistent token; its price is that the entry begins with a step or an exclusive operation |
| Q6 | Something other than a weakest precondition? | Yes, and with nothing new: a pool in the state interpretation, for anything that does not mention the judgment |
| Q7 | Must the type of contracts be fixed? | For a closed program, yes: once, at the adequacy theorem. A library is generic in it and asks for an embedding of its own contracts |
| Q8 | Limits | Below |

## Limits

### Restrictions that are necessary

Each is backed by a theorem. Without the restriction a program that gets stuck has a proof,
or the statement in question is refuted; for the restriction on values the theorem derives a
consequence that is false of contracts in general, and is not itself a refutation.

| Restriction | Without it | Name |
|---|---|---|
| An entry is parked at a physical step | An operation that parks with no step is a call, hence progress; parking a trivial entry for ever proves every expression that is not a value | `parkNow_stuck` |
| A persistent entry begins with a step or an exclusive operation | An arbitrary persistent entry is proved by a handoff to itself; `(λ _, #0 #()) #()` has a proof, so no adequacy theorem holds | `loose_stuck`, `not_loose_adequacy` |
| The same, and guarding the handoff is no substitute | With an arbitrary entry and a handoff allowed only after a step, the same program has a proof: an entry is run after a step in any case | `loose_stuck_guarded`, `not_loose_guarded_adequacy` |
| A resource is deposited where the state interpretation is held | A deposit is no masked update | `not_deposit_fupd`, `not_supd_fupd` |
| A contract is not resumed at a value (in `calls`) | A call is not a value; the unconditional inclusion of the first judgment would make every condition at a value give the postcondition | `value_of_le` |
| An update at the bound is kept in a pool, not in an invariant | It fits at no rank below the bound, unless it is provable from nothing | `not_fits_fupd`, `not_fits_shift` |

### Restrictions of the construction

These follow from how the definitions are ordered. They are argued, not proved.

- **Contracts are fixed once per program.** `K`, `interp` and, for resources, `res` are chosen
  at the adequacy theorem. `K` may be infinite and carry values and code, and libraries are
  generic in it, but a closed program names the sum of all its contracts.
- **A specification of a stored proof is nominal.** That a value satisfies a contract is
  expressed by a token for it, and a token exists only if the proof was parked at a step.
  A contract's condition cannot say "this argument has a weakest precondition in the parked
  judgment"; it can say "a token for this argument is here". A higher-order library in this
  style has not been tried; `known` remains available beside it (`ParkKnown.lean`).
- **The decoder is fixed in `calls`.** A family of claims whose decoder depends on its own
  knowledge cannot park inside its own invariants. Handing off does not depend on the decoder,
  and `calls_mono_fupdLe` allows a smaller fixed one.
- **Only a physical step parks.** A call of a library cannot park unless the library is closed
  above `calls` (`pwp_calls_adequacy_close`).
- **One exclusive token is one entry at a time**, with a window between a handoff and the step
  that parks again (P3).
- **A token of a context that yields does not exist before the switch**, so the context cannot
  enqueue itself; the token travels through the contract of the context that is resumed (P2).
- **A pool of resources cannot use itself**; a tower of pools can (P4).

### What is not shown

- **Liveness.** A parked proof need not ever be run: a queued process may starve, and a token
  may be dropped with whatever its entry captured. Everything here is safety. Lantana's
  fairness needs an obligation on tokens, and there is no parked form of the total weakest
  precondition.
- **A real machine.** The machines have no registers and no trap path, and the machine with
  data has one hart. Two harts with a shared run queue under a lock have not been tried,
  though tokens in invariants and forked threads are both covered separately.
- **The rules of `callsAt`** and an example that stores a known claim that parks.
- **One adequacy proof.** `pwp_calls_adequacy` is proved by hand (P1). Up to an empty table of
  persistent tokens it is a special case of `pcalls_adequacy`, which goes through the
  package's theorem (P3); it has not been replaced by that corollary.

