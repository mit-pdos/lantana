# The task queue and its reentrant client without step-indexing

This note is for the lane that ports Lantana to the step-index-free model on
`agent/no-step-index-port`. It concerns milestones M8 and M9 of
`local-plan/no-step-index-port/PLAN.md`: `Handoff`, `TaskQueue` and the reentrant client
`TaskQueueClient`, with `TaskQueueFlagStableClient` and the Budget variants.

**Summary.**

* These examples can be ported with their programs and the shape of their specifications
  unchanged.
* No `lWP` is stored. An invariant stores the task's resource and a *pure* fact: the task
  belongs to a class of tasks. The class is the greatest fixed point of a monotone operator,
  so it exists by Knaster–Tarski and unfolds exactly, with no later.
* The reentrant client needs no application label, no decoder equation and no anchored fixed
  point. Its Löb induction becomes a proof that the task is in the class.
* There is one restriction, and it is proved: the resource a task carries must fit at the
  rank of the queue, so it cannot contain the queue's handle.

**Status.** The design is mechanized for safety in the prototype package, on branch
`agent/no-step-index-proto` (§8). The Lantana-level definitions and proof steps below are a
design. They are not compiled, because the port's `lWP`, `Flag`, `TicketLock` and `Queue` do
not exist yet. §10 lists what is unchecked.

**Update (2026-12-10).** The prototype's two example files have since been redone with the
weakest precondition against an interface, which removes the class of tasks from the example
(§11), and the queue has become a library that composes with other libraries (§11.2): two
queues whose tasks call each other, and a queue whose tasks take a lock of another library.
The class-based files that §2 to §10 describe are in the history of
`agent/no-step-index-proto`: commit `f560c86` is the last one that contains them. This note
is otherwise unchanged; the design of §2 to §7 stands as written.

## 1. What Lantana stores, and what blocks it

In `Lantana/HeapLang/Examples/Handoff.lean` a task `f a` has a specification that is an `lWP`
triple, and `isTask` hides its resource:

```lean
taskAt ℓt μ P f a K := ∀ lc i G p K' C,
  l{{{ threadExpr i C (f a) ∗ thKids i G ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗
        Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P }}} f a @ i
  l{{{ rv, RET rv; threadExpr i C rv ∗ £ₒ lc ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K' \ K) }}}
isTask ℓ f a K := ∃ ℓt P, ⌜ℓt < ℓ⌝ ∧ (P ∗ ∃ μ, taskAt ℓt μ P f a K)
```

The handoff keeps `P ∗ taskAt …` in its invariant `handoffInv`. The task queue keeps
`isTask ℓ f a B` for every queued task in the resource of its lock
(`taskElem`, inside `Queue.queueLock`).

In `TaskQueueClient.lean` the task `decrReentrant` puts itself back into the queue it is run
from. Its stored triple is proved from the persistent facts `isFlag x k ℓf` and
`isTaskQueue ql γ ℓq`, the second being the handle of the very queue that stores the triple,
and from the Löb hypothesis (`decrReentrant_spec`, `iloeb`). In Iris this circle is closed by
the later.

In the new model two facts block a direct transcription.

* **The handle does not fit.** The lock's resource has some rank `r`, and the queue's handle
  has rank `succ r`. A proposition that entails the handle fits at `r` in no world where it
  holds (`not_fits_of_entails_exists_tag`, `not_fits_isQueue` in the prototype). So the
  stored triple cannot depend on the handle as a resource.
* **A weakest precondition over a cut cannot open the queue.** A stored `lWP` must be over
  the cut at some `b ≤ r` to fit. The invariant that holds the tasks is in a namespace of
  rank `r`, which is not inside that cut (`nspace_not_subset_cut`), so the mask condition
  for opening it fails.

So the plan's mechanism for M8 (an `lWP` over a cut, lifted with `lwp_lift_domain`) can
handle the handoff and tasks that do not use the queue, and not the reentrant client.

## 2. The design

Three decisions remove the problem.

1. **Store a fact, not a triple.** Replace the stored `taskAt …` by the pure proposition
   that the triple is *valid*: `⌜⊢ … -∗ taskAt ℓt μ P f a K⌝`. A pure proposition fits at
   every rank. What a task needs persistently goes into its resource `P`.
2. **Give the task a permission, not the handle.** A reentrant task does not need the
   handle. It needs to call `putTask`. So its contract assumes the *put permission*: the
   triple of `putTask` for the tasks of a class `J`, with no handle in its precondition.
   Whoever runs the task has the handle and derives the permission from it.
3. **Let the class be a greatest fixed point.** "The tasks that may be put" must be "the
   tasks that are stored", which is the class being defined. This is a fixed-point equation,
   and it is a monotone one, because the class occurs only in the precondition of a triple
   that the contract assumes.

In symbols, for a queue `q` of rank `r` (the prototype's names; `wp` is over the full
domain; the prototype's contract has one more hypothesis, for helper tasks, see §7):

    PutSpec q J        := □ ∀ f a P, ⌜J f a P⌝ -∗ P -∗ wp (put q (f, a)) (λ _, True)
    Contract q J f a P := Fits r P ∧ (⊢ PutSpec q J -∗ P -∗ wp (f a) (λ _, True))
    TaskClass q        := the greatest fixed point of Contract q
    taskRes q t        := ∃ f a P, ⌜t = (f, a)⌝ ∗ ⌜TaskClass q f a P⌝ ∗ P

**Monotone.** If `J ⊆ J'` then `PutSpec q J' ⊢ PutSpec q J`: a permission for more tasks is
stronger. `PutSpec` stands to the left of a wand in `Contract`, so `Contract q J ⊆
Contract q J'`. Hence `TaskClass q = Contract q (TaskClass q)` exactly
(`contract_mono`, `taskClass_unfold`).

**Sound, with no side condition.** No step assumes that a task's triple holds.

* *Putting.* `put_spec : isQueue q ⊢ PutSpec q (TaskClass q)` is the ordinary proof of
  `put`: acquire the lock, store the task with its resource and its membership, release.
* *Running.* `runTask` takes a task out and gets `⌜TaskClass q f a P⌝ ∗ P`. It unfolds the
  class, supplies `PutSpec q (TaskClass q)` from its own handle by `put_spec`, and obtains
  the task's `wp`, which it runs after the lock is released.

**Coinduction replaces Löb induction.** A family `X` of tasks is inside the class as soon as
every member satisfies the contract at `X` (`taskClass_coind`). For `decrReentrant` the
family is "the task at every `n`": at `n` it puts the task at `n - 1`, a member, with the
permission for `X`. There is no later and no credit.

**Why this is not the situation of note 3.** In the continuation slot of
`docs/fixed-points-of-relational-tests.md` the stored closures exchange on the cell
themselves, so their contract mentions the invariant, and the operator is neither monotone
nor antitone (`not_monotone_rel`, `not_antitone_rel`). A task uses the queue only through
`putTask`, whose specification has the class in its precondition only. The rule of thumb: a
stored task may assume any specification of the library in which the class occurs only in
preconditions.

## 3. Definitions for the port

Names are suggestions. `taskAt` is unchanged, without its credit (decision D5). The class is
defined once, in `Handoff.lean` next to `taskAt`, relative to a permission `Perm`, so that
the handoff and the queue share it.

```lean
/-- A class of tasks: the layer of the fuel, the resource, the function, the argument, the
obligations. -/
abbrev TaskPred (GF : WorldSig) := Layer → IProp GF → Val → Val → OblIds → Prop

/-- A task of the class `J` below the layer `ℓ`, with its resource. Replaces `isTask`. -/
def isTaskOf (J : TaskPred GF) (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ (ℓt : Layer) (P : IProp GF), ⌜ℓt < ℓ⌝ ∗ ⌜J ℓt P f a K⌝ ∗ P)

/-- The contract of a task for a candidate class `J`: its resource fits at `r`, and its
triple is valid from the permission `Perm μp J`, at a measure that may depend on `μp`. -/
def TaskContract (r : GF.I) (Perm : Measure → TaskPred GF → IProp GF) (J : TaskPred GF) :
    TaskPred GF := fun ℓt P f a K =>
  Fits r P ∧ ∀ μp : Measure, ∃ μ : Measure, ⊢ Perm μp J -∗ taskAt ℓt μ P f a K

/-- The class: the greatest fixed point of the contract, the union of its post-fixed
points. -/
def TaskClass (r : GF.I) (Perm : Measure → TaskPred GF → IProp GF) : TaskPred GF :=
  fun ℓt P f a K => ∃ J : TaskPred GF,
    (∀ ℓt P f a K, J ℓt P f a K → TaskContract r Perm J ℓt P f a K) ∧ J ℓt P f a K
```

The lemmas need one hypothesis on the permission, that it is antitone:
`hPerm : ∀ μp J J', (∀ ℓt P f a K, J ℓt P f a K → J' ℓt P f a K) → Perm μp J' ⊢ Perm μp J`.

| Lemma | Statement | Prototype |
|---|---|---|
| `taskContract_mono` | `J ⊆ J'` gives `TaskContract r Perm J ⊆ TaskContract r Perm J'` | `contract_mono` |
| `TaskClass.contract` | a member satisfies the contract at the class (resumption) | `TaskClass.contract` |
| `taskClass_of_contract` | the contract at the class gives membership (deposit) | `taskClass_of_contract` |
| `taskClass_coind` | a family whose members satisfy the contract at "the family or the class" is in the class | `taskClass_coind` |
| `TaskClass.fits` | the resource of a member fits at `r` | `TaskClass.fits` |
| `taskClass_of_closed` | `Fits r P` and `∃ μ, ⊢ taskAt ℓt μ P f a K` give membership, for every `Perm` | `taskClass_of_wp` |
| `fits_isTaskOf` | if every member's resource fits at `r`, then `Fits r (isTaskOf J ℓ f a K)` | `fits_taskRes` |

Each proof is a few lines; the prototype's proofs transfer as they are. `fits_isTaskOf` is
`Fits.exists` twice and `fits_pure_sep` twice. Instance search does not find this rank,
because it comes from a pure guard, so `HasRank` is given by a manual instance
(`hasRank_queueBody` in the prototype). No subtype `{P // Fits r P}` is needed.

For the handoff the permission is trivial, `Perm := fun _ _ => iprop(True)`. For the queue
it is `putTask_spec` without the handle and with `isTask` at the class `J`:

```lean
/-- The permission to put tasks of the class `J` into the queue `ql`. -/
def putPerm (ql : Val) (ℓ : Layer) (μp : Measure) (J : TaskPred GF) : IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K B : OblIds) (f a : Val)
      (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&putTask) v(&ql) v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 1 μp) ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
          ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ isTaskOf J ℓ f a B }}}
      hl(v(&putTask) v(&ql) v(&f) v(&a)) @ i
    l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
      Par.kids p (K \ B) }}})

/-- The tasks of the queue `ql` at layer `ℓ`, whose resources fit at `r`. -/
abbrev queueTasks (r : GF.I) (ql : Val) (ℓ : Layer) : TaskPred GF :=
  TaskClass r (putPerm ql ℓ)

abbrev taskElem (r : GF.I) (ql : Val) (ℓ : Layer) (v : Val) (B : OblIds) : IProp GF :=
  iprop(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ isTaskOf (queueTasks r ql ℓ) ℓ f a B)

def isTaskQueue (r : GF.I) (ql : Val) (γ : QueueName) (ℓ : Layer) : IProp GF :=
  isQueue ql γ ℓ (taskElem r ql ℓ)
```

`putPerm` is antitone in `J` because `isTaskOf J …` is monotone in `J` and stands in a
precondition. The definitions are not circular: `queueTasks` mentions the program `putTask`
and the value `ql`, not `isTaskQueue`.

**The measures.** Lantana's specifications are of the form `∃ μ, ∀ …`. The measure `μp` of
`putTask_spec` is therefore not a term that a definition can mention, and the measure of a
reentrant task depends on it (`100 + (μs + μp)` in `decrReentrant_spec`). The contract
quantifies `∀ μp, ∃ μ` for this reason. The runner instantiates `μp` with the measure it
obtains from `putTask_spec`, reads the task's `μ` off the pure fact, and buys that much fuel
at the task's layer, as it does today (`Obl.fuel_extend_set … hlt μt`).

## 4. Changes, file by file

| File | Change |
|---|---|
| `Handoff.lean` | Add `TaskPred`, `isTaskOf`, `TaskContract`, `TaskClass` and the lemmas of §3. `handoffTask` stores `⌜Fits r P⌝ ∗ ⌜⊢ taskAt ℓt μ P f a K⌝ ∗ P` in place of `P ∗ taskAt ℓt μ P f a K`; `μ` stays bound by the existential, since the sender pays `μ + 10`. `send_spec` takes `isTaskOf (TaskClass r (fun _ _ => True)) ℓ f a K` and reads `μ` off the fact (at any `μp`). `receive_spec` gets the triple by `ihave #Task := hTask`; its Löb induction becomes `lwp_coind`. `handoffInv` and `isHandoff` gain the rank `r`. |
| `HandoffClient.lean`, `HandoffFlagStableClient.lean` | The task `set x` is closed. Its persistent context (`isFlag x k ℓ`) moves into `P`, and membership is `taskClass_of_closed`. |
| `Queue.lean` | `init_spec` must let the element predicate depend on the queue: `φ : Val → Val → OblIds → IProp GF`, returning `isQueueInit ql γ (φ ql)`. The proof chooses the lock's resource in its last step (`imod Hmk $$ %⊤ %(queueLock φ γq lhptr ltptr)`), after `lhptr`, `ltptr` and `tl` are known, and `TicketLock.init_spec` already returns `∀ E₁ R, R -∗ … isFairLock tl γ R`. The lock's resource needs a rank: require `Fits r (φ v B)` for all `v`, `B`, and give `contents` and `queueLock` their rank by hand (recursion on the list). |
| `TaskQueue.lean` | `taskElem`, `isTaskQueue` as in §3. `putTask_spec` keeps its statement with `isTaskOf (queueTasks r ql ℓ) ℓ f a B` for `isTask ℓ f a B`. New `putPerm_of_isTaskQueue`. `runTask_spec`: two lines change (§5.2). `worker_spec`: `lwp_coind` for `iloeb`. `init_spec`: `φ := fun ql => taskElem r ql ℓ`. |
| `TaskQueueClient.lean`, `TaskQueueFlagStableClient.lean` | The triple of `decrReentrant` is proved once, for every class containing the family, with no induction; membership by coinduction; `decrReentrant_spec` (the direct call in `main`) follows (§5.3). `main_spec` and the adequacy theorems keep their statements, with the rank `r` fixed. |
| `Budget/HeapLang/Examples/…` | The same changes: `taskAt Lt d P f a K`, `isTask ℓ d f a K` and the client have the same shape. |

## 5. The proofs that change

### 5.1 The permission from the handle

```lean
theorem putPerm_of_isTaskQueue : ∃ μ : Measure, ∀ (r : GF.I) (ql : Val) (γ : QueueName)
    (ℓ : Layer), isTaskQueue r ql γ ℓ ⊢ putPerm ql ℓ μ (queueTasks r ql ℓ)
```

This is `putTask_spec` with the persistent handle introduced first. The proof of
`putTask_spec` itself does not change: it passes the task to `Queue.enqueue_spec` as
`taskElem r ql ℓ (f, a) B`.

### 5.2 Running a task

In `runTask_spec`, after the dequeue, today's proof opens the stored triple:

```lean
icases Htask with ⟨%ℓt, %P, %hlt, HP, %μt, #Task⟩
```

With the class, the membership is a Lean hypothesis and the triple is derived from it (a
sketch of the tactic steps):

```lean
-- at the start:  obtain ⟨μp, hput⟩ := putPerm_of_isTaskQueue (GF := GF)
icases Htask with ⟨%ℓt, %P, %hlt, %hJ, HP⟩
obtain ⟨μt, hTask⟩ := hJ.contract.2 μp
ihave #Task := hTask $$ [];  · iapply hput; iexact IQ
```

The rest (`Obl.fuel_extend_set (G.insert g) hlt μt`, `iapply Task`, the discharge of the
container) is unchanged.

### 5.3 The reentrant client

The task's resource takes in the persistent flag, and loses the credit:

```lean
abbrev decrRes (k : OblId) (x : Loc) (n : Int) : IProp GF :=
  iprop(Obl.fuel k ℓf (n.toNat : Measure) ∗ flagTk x k ∗ oblKids k ∅ ∗ isFlag x k ℓf)
```

*Step 1: the triple, for any class that contains the family.* No induction.

```lean
theorem decrReentrant_taskAt (μp : Measure) : ∃ μ : Measure, ∀ (J : TaskPred GF) (ql : Val)
    (hJ : ∀ k x n, J 1 (decrRes k x n) decrReentrant (vArg ql x n) {k}) (k : OblId) (x : Loc)
    (n : Int),
    ⊢ putPerm ql ℓq μp J -∗ taskAt 1 μ (decrRes k x n) decrReentrant (vArg ql x n) {k}
```

The proof is the body of today's `decrReentrant_spec` with `μ := 100 + (μs + μp)`. At the
call of `putTask` it applies the permission instead of `putTask_spec`, and `isTaskOf` is
introduced with `iexists 1, decrRes k x (n - 1)`, the pure facts `ℓq_cond` and
`hJ k x (n - 1)`, and the resources. Everything from `iexists (100 + (μs + μp))` to the end
of the nested triple (the `unfold taskAt`, `lwp_credit_later`, `inext`, `iapply IH` block)
disappears, and so does `iloeb`.

*Step 2: membership.*

```lean
theorem decrReentrant_mem (hr : ∀ k x n, Fits r (decrRes k x n)) (k x n) :
    queueTasks r ql ℓq 1 (decrRes k x n) decrReentrant (vArg ql x n) {k}
```

By `taskClass_coind` with the family of all `(k, x, n)`, using Step 1 at
`J := the family or the class`. Induction on `n.toNat` also works if `hJ` in Step 1 is
weakened to "the task at `n - 1` when `0 < n`" (the prototype has both: `decr_taskClass`,
`decr_taskClass_coind`).

*Step 3: the direct call.* `main` calls `decrReentrant` itself. `decrReentrant_spec` keeps
its statement, with `isTaskQueue r ql γ ℓq` in the precondition: obtain `μp` from
`putPerm_of_isTaskQueue`, apply Step 1 at `J := queueTasks r ql ℓq` with Step 2 as `hJ`.

## 6. Ranks

* The queue is generic in `r`, and `r` is chosen when the queue is created. In a closed
  example it is a numeral.
* `r` must be at least the rank of every resource a task carries. For the reentrant client
  that is the rank of `isFlag x k ℓf` and `flagTk x k`. The port's log puts the flag's
  nested formula at rank `succ (succ _)`, and `isFlag` is a handle on it. The proof of
  `Fits r (decrRes k x n)` is `HasRank.fits_of_le` once the rank instances of `Obl.fuel`,
  `oblKids`, `untilI` and `alwaysI` exist.
* The handle `isTaskQueue r ql γ ℓ` has a rank above `r`. It may be stored in invariants of
  higher rank, as the client's commitment `finallyI flagN kc 1 flagAndQueue` does. With `r`
  fixed in the client, that formula has a definite rank.
* Ranks do not follow the order of creation: `main` creates the queue first and the flag
  second, and the flag has the lower rank.

## 7. What is kept, what changes, what is lost

**Kept.** The programs. The statements of `putTask_spec`, `runTask_spec`, `worker_spec`,
`init_spec`, `decrReentrant_spec`, `main_spec` and the adequacy theorems, up to the items
below. Reentrancy of any depth, including a task that puts itself back for ever
(`forever_taskClass` in the prototype, which needs coinduction). Spatial resources that
travel through the queue (obligations, fuel, tokens, points-to). The liveness argument: each
run of a task is a derivation of the full `lWP` triple, with its fuel accounting.

**Changed.**

* `isTask` is indexed by the class, and for the queue the class depends on the queue value
  and the rank. A closed task is in every class (`taskClass_of_closed`).
* A task's triple is a closed validity. Its persistent context moves into `P`.
* Membership of a reentrant family is proved in Lean (coinduction on the class), not in the
  logic (Löb induction).

**Lost, with proof.** A task's resource fits at the queue's rank
(`TaskClass.fits`), and nothing that gives the queue's handle does
(`not_taskClass_of_entails_isQueue`). So a task cannot carry the handle of its own queue,
nor anything of a rank above `r`. This is the general storage boundary of the model, not a
weakness of this encoding: the handle does not fit in the body in any encoding
(`not_fits_isQueue`).

**Lost, without consequence for Lantana.** A task gets the put permission, not the handle.
It can therefore not open the queue's invariants itself, and it cannot hand the queue to a
third party through an invariant. Lantana's clients do neither.

**Not part of the original either.** A task that calls `runTask` on its own queue is not
provable in Lantana: `runTask_spec` needs `Obl.fuel g ℓ 1` for the children of the thread,
and a task has fuel only at its layer `ℓt < ℓ`. The prototype, which has no layers, supports
such a helper through one more hypothesis in the contract (`RunHyp`, `helper_taskClass`).
The port does not need it.

## 8. What is mechanized

In the prototype package `no-step-index/` on branch `agent/no-step-index-proto` (merge
`a02c529`; worktree `/work/wt/lantana-no-step-index-proto`), with no `sorry` and no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`:

| Lantana | Prototype (`Examples/TaskQueue.lean`, `Examples/TaskQueueClient.lean`) |
|---|---|
| `isTask ℓ f a K` | `taskRes q t`: `P` and `⌜TaskClass q f a P⌝` |
| `isTaskQueue ql γ ℓ` | `isQueue S D r N q`, persistent, of rank `Rank.succ r` |
| `putTask_spec` | `put_spec : isQueue q ⊢ PutSpec q (TaskClass q)` |
| `runTask_spec` | `runTask_spec`, and `task_run` for a direct call |
| `worker_spec`, `init_spec` | `worker_spec`, `init_spec` (the fork included) |
| `decrReentrant_spec` by Löb induction | `decr_wp`, `decr_taskClass`, `decr_taskClass_coind` |
| `main`, `safety_adequacy` | `main_spec`, `main_safe`, from the empty heap |
| (none) | `not_fits_isQueue`, `not_taskClass_of_entails_isQueue` |

The prototype differs from Lantana in what it does not model.

* Safety only: the `wp` is partial and the postconditions are `True`. There are no
  obligations, fuel, layers or measures, and no trace guarantees.
* The queue is a spin lock and a list in one cell, not the fair ticket lock and linked
  cells.
* `decr` carries a private counter cell and the handle of a flag invariant of rank zero, so
  the queue is at a rank above zero (`decr_taskClass (hr : Rank.zero < r)`).

The files are a reference, not something to merge. The port's nested package is now built
from Lean modules, so they would need `module` headers there, and three small lemmas they
use: `pwp_wp`, `pwp_pure_reshape_coind`, `not_fits_of_entails_exists_tag`.

## 9. Consequences for the plan

These are proposals; the plan is the port lane's.

* **M8.** `Handoff` and `TaskQueue` do not need a stored `lWP`, so they need neither
  `lwp_lift_domain` nor the registry split by rank. The class of §3 with the trivial
  permission replaces the bounded `∃ P`. The work of M8a (`ModelGS.cut`, model updates over
  a cut) is not used by these examples; it stays relevant wherever an update or a judgment
  is really stored.
* **M9.** The reentrant client becomes an ordinary port of a client proof (§5.3). No
  application label or decoder is involved, and question 5 of the plan does not arise.
* **D6.** Of the coinduction principles only `lwp_coind` is needed here, for the loops of
  `worker` and `receive`. Contracts parametric in the hypotheses `⟨r, g⟩` are not needed.
* **Risk.** What remains is the ordinary cost of these files: the fair ticket lock, the
  obligation accounting, and the ranks of `Flag`'s formulas.

## 10. Not checked

* The Lantana-level definitions of §3 and the proof steps of §5 are not compiled.
* The rank instances that `decrRes` needs (`untilI`, `alwaysI`, `Obl.fuel`, `oblKids`)
  depend on the port's temporal layer.
* The guarantee of the new `handoffTask` is assumed to be the trivial one, as today: the
  stored fact is pure and has no trace content.
* Two queues whose tasks put into each other are not covered by the class-based design.
  With the programs as they are, the worker of the first queue is forked before the second
  exists, so it cannot supply a permission for it. Lantana has no such example. The
  interface version covers the case (§11.2): the two queues are at the same rank, and both
  invariants are allocated after both queues exist.
* In the class-based prototype a helper may call `runTask` only in tail position, because
  its bind rule takes a judgment without hypotheses inside. The port's `gwp` has a bind rule at any hypotheses, so
  the restriction should disappear there; this is untested. In the interface version (§11)
  the restriction is gone (`helper2_spec`).
* A task that must open the queue's invariant itself is outside this design. Its contract
  would mention the handle, the operator would have mixed variance, and the tool would be
  the sandwich of note 3, family by family.

## 11. The same example by an interface

The class of tasks is a fixed point built for this example. The prototype now has a general
mechanism that makes it unnecessary: the weakest precondition is taken *against an interface*,
the specification of the operations that a program uses and does not implement. The judgment
is `pwp S d J X E e Φ` (`no-step-index/NoStepIndex/Program/WeakestPre.lean`): over the domain
`S` with the decoder `d`, against the interface `J`, with a coinduction hypothesis `X`, which
is `⊥` in a plain specification. The queue is such an interface, given as a specification of
two calls:

    put q (f, a)   from  W (cut r, f a, λ _, True),   returns #()         at any mask
    runTask q                                           returns any value    at a mask ⊇ cut r

`W` is the family of weakest preconditions of the specification. In a client's proof it is
the `pwp` against the client's own interface `J`, which contains the queue's and may contain
the interfaces of other libraries. So a task is specified by

    taskWp J f a  :=  pwp (cut r) (dec D) J ⊥ (cut r) (f a) (λ _, True)

It is a weakest precondition *over the cut at `r`*, below the queue, and it fits at `r`
whenever `J` preserves fitting at `r` (`fits_taskWp`), although the task may call `put` and
`runTask`, whose implementations open the queue's invariant: those calls are operations of the
interface, not steps of the task. The lock invariant stores `taskWp J` as it is.

| Class-based version (§2) | Interface version |
|---|---|
| `taskRes`: `P` and `⌜TaskClass q f a P⌝` | `taskRes`: `taskWp J f a` |
| `PutSpec q J`, a persistent permission | the call `put` of `queueCalls` (`pwp_put`) |
| `RunHyp q X`, a hypothesis of the contract | the call `runTask` of `queueCalls` (`pwp_runTask`) |
| `Contract`, `TaskClass`, `taskClass_unfold`, `taskClass_coind` | none |
| `decr_taskClass` (induction), `decr_taskClass_coind` | `decr_spec`, `decr_spec_coind`: proofs of a `pwp` |
| `forever_taskClass` by `taskClass_coind` | `forever_spec` by the coinduction of `pwp` |
| `helper_taskClass`, call in tail position only | `helper_spec`; `helper2_spec`, any position |
| `Fits r P` asked of each task's resource | `fits_taskWp`, once, for every task |
| `put_spec`, `runTask_spec` from the handle | the same at the host, and `queue_implements` |

### 11.1 Linking

The implementation is verified once, over the host domain `cut r ∪ nspace r N`, for every
interface `J` of the tasks that is composable and preserves fitting at `r`, and for every
residual interface `J'`:

    queue_implements :
      (queueCalls r q).Implements (cut r) (dec D) J (nspace r N) (isQueue D r N q J) J'

An implementation of a specification of calls is one statement per call, with an arbitrary
postcondition and no evaluation context: `put` by `put_spec`; `runTask` by running its code,
where the call `f a` of the task taken out is discharged by handing the stored `taskWp` back
to the linking theorem. The general theorem (`CallSpec.pwp_link_implements`,
`Program/Compose.lean`) turns a `pwp` against the interface over `cut r`, with the handle,
into a `pwp` over the host domain against the residual interface. For one queue and nothing
else it is `queue_link`, with the empty residual interface.

### 11.2 The queue as a library

The client rules `pwp_put` and `pwp_runTask` hold against every interface that contains the
queue's; the containment is found by instance search, so a proof against a union of
interfaces calls each library's rules directly. A specification proved against the queue's
interface alone holds against every larger one (`pwp_sub_iface`; `decr_spec_sub`,
`helper2_spec_sub`, …). Four programs test the composition
(`no-step-index/NoStepIndex/Examples/`):

* **Two queues whose tasks call each other** (`TaskQueueCompose.lean`), the case that §10
  lists as not covered by the class-based design. A task of the first queue puts into the
  second a task that runs a task of the first, outside tail position, and puts a helper back.
  The program is verified once against the union of the two interfaces; both invariants are
  allocated at that union; both implementations are linked at once, each by
  `queue_implements` (`queue_link_union`); `main2_safe` is the closed statement.
* **A queue whose tasks take a lock of another library** (`TaskQueueLock.lean`,
  `Lock.lean`). The lock is a first-order specification of calls, with its own
  implementation (`lock_implements`). The tasks are specified by the lock library's own
  theorem about its client (`pwp_incr`), with no new proof. The same client proof is linked
  in two ways: the queue first, with the lock passing through as the residual interface, then
  the lock (`link_seq`); or both at once (`link_union`). The closed program is lifted to every
  larger cut (`main3_spec_cut`), does not depend on the decoder above the ranks it uses
  (`main3_spec_dec`), and runs in the same world as a saved proposition, at a decoder assembled
  from two label libraries by a sum (`main3_labels`, `main3_safe_labels`).

* **A specification moved between worlds** (`TaskQueueWorlds.lean`). A component is verified
  once, in a small world: over the cut at a rank below the queue's, at one decoder, against
  the lock's interface alone, with an invariant of rank zero of its own (`tick_spec`). One
  application of the monotonicity theorem makes it a task of the queue (`tick_taskWp`, by
  `pwp_weaken_cut_dec`): the domain, the decoder, the interface and the mask all change. In
  the closed program (`main4_safe`) the cuts are at 1 and 2 and the two decoders differ at
  rank 1 (`truncDec_savedLookupGfp_ne`).
* **A queue whose tasks run callbacks under a lock** (`TaskQueueWithLock.lean`,
  `WithLock.lean`). `withLock l f` acquires, runs the callback `f`, releases, and returns the
  callback's result: its implementation runs client code between two pieces of its own. The
  linking theorem for such implementations (`pwp_link_ctx`) has a linked family closed under
  the implementation's evaluation contexts, and the algebra of implementations is stated over
  it. The queue, which stores callbacks, and `withLock`, which runs them under its own
  context, are linked at once from their existing implementations (`link5`, `main5_safe`).

### 11.3 The cost

* A program that creates the queue and then uses it is verified in two parts: the creation at
  the host, the rest against the interface, linked (`main_spec`). `main_safe` is unchanged.
* The invariant of a queue mentions the interface of its tasks, and that interface mentions
  the handles of the libraries the tasks call. So the invariants are allocated after the
  physical state of all the libraries exists: creation is split into a program that only
  allocates (`newQueue_spec`, which returns `queueRaw q`) and a ghost step (`isQueue_alloc`).
  `init`, which forks its worker at creation, is therefore tied to the interface of one queue;
  with several libraries the worker is forked afterwards, as client code (`pwp_worker`).
* The implementation serves clients over the cut at the queue's rank. A client verified over
  a smaller cut is first weakened to it (`pwp_weaken_cut`); a closed program is lifted to a
  larger one after linking. This order is forced: the stored tasks must fit at the rank of
  the queue.
* The queue's interface says nothing about which task `runTask` runs, so a client cannot
  conclude that a task it put has run.

### 11.4 For the port

This is a statement about the prototype. Lantana's `lwp` has no interface parameter, and the
lane's files follow §2 to §7. Whether the port should take the interface is a separate
question, not answered here; what the prototype shows is that the interface handles this
example, its composition with other libraries, and the context switch of the kernels with
the same definitions and theorems.
