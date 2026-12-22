# Impredicative proofs without a step index: the alternatives

The prototype and the study in this directory solve one problem in one way. This note states
the problem independently of that way, sorts the known and the conceivable solutions into four
families, and proposes to prototype one that neither branch has tried. It follows the
[evaluation](Evaluation.md). The proposed family has since been prototyped and checked in
Lean; [Results.md](Results.md) records the outcome of the [plan](#plan-and-milestones).
Sections marked **paper argument** are not machine-checked.

## The problem

A program logic is used impredicatively when a proof stores, in shared state, a proposition
that speaks of the logic's own judgments: an invariant that holds a specification of a
closure, or a saved context that holds the proof obligation of the code that will resume from
it. Iris stores such propositions under `▷` and pays with a step index.

Without the index, the prototype's world is a tower of ranks, and a weakest precondition that
can open an invariant of rank `r` does not fit in an invariant of rank `r`
(`not_fits_diagonal`). So the proof of a stored continuation has to live somewhere other than
"in the invariant, as a proposition". **The alternatives differ in where it lives and in when
it is checked.**

## Four families

| | Where the stored proof lives | When it is checked | Accepts a finished weakest precondition? | Price |
|---|---|---|---|---|
| **A. Name and consistent table** | At the meta level, as a proof uniform in a table of meanings | Statically, at every table | No | Every producer must be parametric |
| **B. Lower-rank denotation** | Nowhere: the stored fact is a first-order predicate that characterizes the proof | Statically, by admissible tests | Yes, when such a predicate exists | Needs a complete set of tests |
| **C. Explicit stages** | In the invariant, at the previous stage | At storage time | Yes | Safety only; step-indexing done by hand |
| **D. Outside the world** | In the pool of the weakest precondition, beside the forked threads | At storage time | Yes | A new conjunct in the weakest precondition and its adequacy |

### A. A name and a consistent table

The invariant stores a first-order name; a table gives every name a meaning; the proof of a
name's claim is parametric in the table. This is the prototype (`known`), the study's
retained knowledge `E` and its `μF`, Nola's derivability, the global knowledge of RTS
(Hur et al., POPL 2012), and in assembly-level logics the code-pointer specifications of XCAP
(Ni and Shao, POPL 2006) and their use for context management (Ni, Yu and Shao, TPHOLs 2007).
The prototype's earlier token library (`Lib/Tokens` at `f1673f44`) was the same idea with
ghost handles.

The limit is the one the study proves: `Switch.deposit_iff`, `Opaque.no_deposit` and
`Selected` show that a proof made at one table cannot be stored. Within the family the best
available improvement is `E`, which knows more than `known V` at no change in the rules.

### B. A lower-rank denotation

Do not store the proof; store a predicate of lower rank that holds exactly of the code and
footprint for which the proof exists. The history note
`docs/history/no-step-index/fixed-points-of-relational-tests.md` at `2d95a1e6` characterizes a
contextual weakest precondition as a fixed point of an antitone test operator, in the style of
biorthogonality, and the Rocq proof of concept `xv6-switch-poc.md` there deposits and recovers
an opaque resumption wand through a lower-level record. In this study, `Paired`, `Feedback`,
`Exact` and `Cover` are results of this family.

It accepts opaque proofs when it applies. It applies when the stored proposition is determined
by first-order observations, and fails when state of the upper rank is observable
(`Probe`, `Roles`). It is a research line, not an interface.

### C. Explicit stages

Index the table and the decoder by a counter: the label of a stored continuation is read at
stage `n - 1` in the world of stage `n`, and every step lowers the stage. This is
step-indexing restricted to the labels that need it, written out. It accepts every finished
proof and is certain to work. It restricts the logic to safety, which conflicts with the
fairness results that Lantana is for, and it gives up the reason for the prototype.

Its use here is calibration. `known V` and `E` read every stage uniformly, by a meet over the
stages; a step index reads stage `n` at step `n`. The gap between the two is exactly the
uniformity requirement of family A.

### D. Outside the world: parked proofs

Iris itself keeps some weakest preconditions outside the world: those of forked threads. The
step of the weakest precondition hands them to the adequacy proof, which holds them as a
separating conjunction beside the state interpretation. Nothing has to fit in an invariant,
because nothing is stored in one. **Family D treats a suspended continuation in the same
way.** The proof is handed to the adequacy proof at a step, and the invariant stores a
first-order *token* for it. Neither branch had tried this.

## Parked proofs

**Checked in Lean** by milestone M2: [Park.lean](CallStudy/Park.lean),
[ParkAdequacy.lean](CallStudy/ParkAdequacy.lean), [ParkSwitch.lean](CallStudy/ParkSwitch.lean)
and [ParkMigrate.lean](CallStudy/ParkMigrate.lean). The definitions below are the ones proved,
up to explicit parameters.

**A second round** ([Parked.md](Parked.md)) asked how far this goes. Its main result changes
how the design below should be read: `pkwp` is a first prototype. Parking and handing off are
two operations of a call specification of the package, the judgment is the package's `gwp`
against it, and adequacy follows from the package's own theorem at a larger state
interpretation. The paragraphs below that the second round corrects say so.

### Definitions

Fix a type `K` of *contracts* (first-order data: which context, which saved image) and an
interpretation `interp : K → Conf → iProp`, the condition under which a parked proof may be
resumed at a configuration. Tokens are ghost state over `K` alone:

```lean
structure Tokens (K : Type) where
  auth : List K → iProp                -- the table, held by the adequacy proof
  tok : Nat → K → iProp                -- the n-th entry, held by whoever may resume it
  alloc : auth T ⊢ |==> auth (T ++ [φ]) ∗ tok T.length φ
  lookup : auth T ∗ tok n φ ⊢ ⌜T[n]? = some φ⌝
  excl : tok n φ ∗ tok n ψ ⊢ False
```

`interp` is given after `tok`, so it may mention tokens: a contract can say "and the peer's
token is here" with no recursion in any definition.

```lean
def entry (W) (φ : K) : iProp := ∀ x, interp φ x -∗ W x          -- a parked proof
def handoff (x : Conf) : iProp := ∃ n φ, tk.tok n φ ∗ interp φ x  -- resume entry n here
def next (W) (x : Conf) : iProp := W x ∨ handoff x

def parkPre (W) : Conf → iProp
  | (E, e, Φ) => match toVal e with
    | some v => fupd E E (Φ v)
    | none => ∀ σ, stateInterp σ -∗ fupd E ∅ (⌜Reducible (e, σ)⌝ ∗
        ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
          fupd ∅ ∅ (∃ φs : List K, ([∗list] φ ∈ φs, entry W φ) ∗       -- park
            ∀ ns : List Nat, ([∗list] n;φ ∈ ns;φs, tk.tok n φ) -∗
              fupd ∅ E (stateInterp σ₂ ∗ next W (E, e₂, Φ) ∗            -- hand off
                [∗list] ef ∈ efs, next W (⊤, ef, forkPost))))
```

This is `wpPre` of `ProgramLogic/WeakestPre/Core.lean` with two additions. After the physical
step the prover may **park** a list of entries and receives a fresh token for each. In the
place of the weakest precondition of the next configuration it may **hand off**: give a token
and the contract's condition at that configuration. `W` occurs only positively, so `parkPre`
is monotone. The parked weakest precondition is a greatest fixed point, with the package's
coinduction and no new fixed-point theory:

```lean
def pkwp := Lattice.gfp (fun W x => handoff x ∨ parkPre W x)
```

The first disjunct lets a token run **at once**, with no step before it:

```lean
theorem pkwp_handoff : tk.tok n φ ∗ interp φ x ⊢ pkwp x
theorem tok_entry : tk.tok n φ ⊢ entry pkwp φ
```

So parking turns an arbitrary wand into a first-order token, and the token turns back into the
wand. Depositing needs a physical step; withdrawing needs none.

### Why it is sound

The adequacy proof keeps, for the table `T` of all contracts parked so far,

```lean
stateInterp σ ∗ tk.auth T ∗ ([∗list] e;Φ ∈ es;Φs, pkwp (⊤, e, Φ)) ∗
  [∗list] n ↦ φ ∈ T, (entry pkwp φ ∨ tk.tok n φ)
```

- **Park.** It allocates a token for each new contract, appends the contracts to `T` and the
  entries to the pool. (In the Lean proof the table also marks each entry as spent or not, so
  that the unspent ones can be counted.)
- **Hand off.** Given `tk.tok n φ ∗ interp φ x`, `lookup` gives `T[n]? = some φ`; the pool's
  `n`-th conjunct cannot be the token, by `excl`, so it is the entry; the adequacy proof puts
  the token in its place and applies the entry, which yields `pkwp x`.
- **The guard is the physical step.** An entry is created only at a step. A token is
  exclusive and a handoff spends it, so between two steps a chain of handoffs is no longer
  than the number of unspent entries: `resolve` turns the weakest precondition of a thread
  into a real step by recursion on that number. This is the argument for forked threads, with
  a table added.

An ordinary weakest precondition is a parked one that never parks (`pwp_pkwp`). The adequacy
theorem `pkwp_adequacy` has the conclusion `Adequate` of the package's `pwp_adequacy`, for
thread pools with forks.

**Duplicable tokens.** The tokens above are exclusive. The paper argument that stood here
said that a persistent token cannot be run at once and can be run after a step. The second
round proved a different line ([Parked.md](Parked.md#p3-duplicable-use-two-answers-and-a-corrected-limit)).
A persistent token can be run at once, if its entry begins with a physical step or with an
operation of the exclusive tokens. If an entry may be an arbitrary proof, two entries do run
each other with no step between, and then waiting for a step before the handoff does not
help. The guard on the first step of a claim in the prototype is the same requirement, put
where it belongs: on the proof that is stored.

### What it buys for `swtch`

- **The caller's continuation is accepted as it is.** The generic switch takes
  `HΦ : entry W φ` for the contract `φ` of the saved context, parks it, and stores the token
  where the Iris proof stores `validCtx` under `▷`. No uniformity in a table is asked of the
  caller, so `Opaque.no_deposit` does not apply: a token exists only if an entry was given.
- **The negative recursion disappears.** `validCtx` mentions the peer's `validCtx`. Here the
  contract of one context mentions the peer's *token*, which is ghost state.
- **Private resources stay private.** They are captured in the entry's proof and never appear
  in the contract.

### Limits

The list as it stood after the first round, with what the second round made of each item.
The current list is in [Parked.md](Parked.md#limits).

- A token is linear, and `pkwp` relative to a `CallSpec` is not defined. *Lifted:* the
  judgment is `gwp` against the call specification `calls`; `known` claims are used beside
  tokens; a persistent token is duplicable.
- `pkwp` has no rules for binding, for weakening a mask, or for an update before a handoff.
  *Lifted:* the rules are those of `gwp`.
- Stored *updates* have no physical step to guard them, so they stay with `known` and a
  measure. *Wrong:* an update that does not mention the judgment is kept in a pool inside the
  state interpretation, with no measure and no new theorem.
- Liveness: an entry that is never resumed is never run. *Stands, and is the main open
  point.*
- Handing off the evaluation of a subexpression needs the bind closure of `gwp`. *Lifted.*

### A variant with no change to the logic

Make every kernel context a logical thread of an instrumented semantics in which a switch is a
stutter of one thread and a wake-up of another, and prove that the instrumented machine
simulates the real one. This is thread-local reasoning in the style of CertiKOS's layers. It
needs an erasure theorem per machine and designated switch points; family D needs neither,
which is why D comes first.

The second round found a closer variant that changes neither the logic nor the semantics. The
pool of entries is put into a larger *state interpretation*, and the judgment against the
parking operations is included in the package's weakest precondition of a closed program
there (`run_le_pwp` in [ParkPersist.lean](CallStudy/ParkPersist.lean)). The package's
adequacy theorem then applies as it is.

### Why the prototype cannot already express it

A table of entries in an invariant one rank above the program, with parking and resuming as
operations of a `CallSpec`, fails: `pwp_close` instantiates a callback at the bound of the
closed program, which is above the table, and a table that holds entries able to park needs a
rank above itself. The pool has to be outside the world.

It does not have to be outside the prototype. The state interpretation is outside the world
and has no rank. The second round keeps the pool there and closes the operations by an
inclusion between two state interpretations in the place of `pwp_close`. So the prototype
does express parked proofs, as a library; what it cannot do is keep the pool in an invariant.

## Plan and milestones

All work is on `agent/call-investigation`. Study files stay outside the package and are added
to [check.sh](check.sh) and [Audit.lean](Audit.lean); package files pass
`no-step-index/scripts/check-all.sh`. Every milestone ends with no `sorry`, no new axiom and a
passing check, and with its result recorded in [Results.md](Results.md).

| | Milestone | Deliverable | Done when |
|---|---|---|---|
| M1 | Evaluation and revised proposal | [Evaluation.md](Evaluation.md), this note, the revised [front page](README.md) and [handoff](Handoff.md) | Committed. **Done** |
| M2 | Parked proofs | `CallStudy/Park.lean`, `ParkAdequacy.lean`, `ParkSwitch.lean` | A generic switch accepts an arbitrary caller's entry; a client whose entry captures a private resource is adequate, with no hypothesis left. **Done, and extended (M2d)** |
| M3 | Adoption | Package modules for the guarded rule, the exact call rules and the retained knowledge, with tests | The package gate passes and the study still checks. **Done** |
| M4 | The HeapLang loose end | `CallStudy/HeapReturns.lean` | `Returns` is well-founded over HeapLang's evaluation contexts, with the exact statement of what remains for the semantic class. **Done, with nothing remaining** |

### M2. Parked proofs

1. **M2a, theory** (`Park.lean`). `Tokens`, `entry`, `handoff`, `parkPre` and its
   monotonicity, `pkwp` with unfolding and coinduction, the rules for a step that parks and a
   step that hands off, and `pwp ≤ pkwp`.
2. **M2b, adequacy** (`ParkAdequacy.lean`). The pool, the resolution of a handoff, the
   preservation of the invariant along a step of the thread pool, and `pkwp_adequacy` with
   the conclusion `Adequate` of `Adequacy.lean`.
3. **M2c, a switch** (`ParkSwitch.lean`). A machine with a slot and a flag:
   `boot → loop → check → yield → sched → loop`, where `check` is stuck unless the flag is
   set, `yield` fills the slot and `sched` empties it. Contracts `sched` and `proc`, each of
   whose conditions holds the other's token. A `yield` rule stated for an arbitrary entry of
   the caller; a scheduler entry proved once by coinduction; a client whose entry captures
   the exclusive resource that excludes the bad flag; and adequacy of the whole, from a
   concrete instance of `Tokens`.

Order of retreat if time runs out: M2c with the instance of `Tokens` assumed, then M2b for one
thread. Neither was needed.

4. **M2d, added after M2c** (`Park.lean`, `ParkAdequacy.lean`, `ParkMigrate.lean`). A token
   runs at once (`pkwp_handoff`). A machine with two harts keeps the token of a suspended
   process in an invariant of rank zero; the hart that polls first takes it out and resumes
   the process.

### M3. Adoption into the package

1. **Guarded rule.** `Claims.obligations`, `guarded_body_le`, `valid_of_guarded`, `resume`,
   `establish`, `cofix_step` from the [handoff](Handoff.md#guardedlean), and the equality with
   validity for a language with no value (`Tail.lean`). No new judgment at `Sig`.
2. **Exact call rules.** The equivalences of `Comparison.lean` and `Rules.lean`.
3. **Retained knowledge.** `Retain.lean` over a lattice, then for claims: consistency, the
   comparison with `known`, `build`, running a retained claim, and fitting at a rank.
4. Tests from `Stored.lean` and `Revival.lean`; the review guide, the README and the axiom
   list brought in line.

New modules go under `Extensions/` unless `HeapLang/Sig` comes to depend on them.

### M4. The HeapLang loose end

A measure on HeapLang expressions that a return through an evaluation context built by `fill`
strictly decreases, hence well-foundedness of `Returns` restricted to those contexts, and
`direct = valid` under the hypothesis that every context met is of that form. The note states
what is known about the semantic class `Context` beyond `fill`. M4 has the lowest priority and
is cut first. It was not cut, and it ended stronger than planned: every `Context` of HeapLang is
a `fill`, so nothing remains.

### After the milestones

M2 succeeded and the two-hart machine is done. What follows is in
[Results.md](Results.md#what-to-do-next): the rules of `pkwp` for binding and masks, `pkwp`
relative to a `CallSpec`, and a MachCSL pilot of `swtch` that passes `HΦ` unchanged.
