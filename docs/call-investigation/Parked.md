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

To be filled in as the milestones land.
