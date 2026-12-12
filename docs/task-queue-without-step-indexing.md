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

**Reading the names.** The prototype's names cited in §2 to §10 are those of `f560c86`
(`TaskClass`, `taskClass_unfold`, `taskClass_coind`, `taskClass_of_wp`, `contract_mono`,
`PutSpec`, `RunHyp`, `decr_taskClass`, `decr_taskClass_coind`, `decr_wp`, `forever_taskClass`,
`helper_taskClass`, `fits_taskRes`, `hasRank_queueBody`, `not_taskClass_of_entails_isQueue`,
`pwp_wp`, `lwp_credit_later`): they exist at that commit and not at the tip.
`lwp_lift_domain` is the name the port's plan used for the lift of a judgment over a cut; the
port has it as `lwp_lift_cut`. The names cited in §11 are those of the tip.

**Update (2026-12-10, later).** After §11 was written the prototype gained three more ways
to do what this note is about, and the port was finished and examined; §11.7 lists them with
where to read.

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

| Lantana | Prototype (`Examples/ProgramLogic/Library/TaskQueue.lean`, `Examples/ProgramLogic/Library/TaskQueueClient.lean`) |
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
  static interface covers the case (§11.2, §11.4): the two queues are at the same rank, and
  both are created by `init`.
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
is `pwp S d J X E e Φ` (`no-step-index/NoStepIndex/ProgramLogic/Judgment/WeakestPre.lean`): over the domain
`S` with the decoder `d`, against the interface `J`, with a coinduction hypothesis `X`, which
is `⊥` in a plain specification. In the form that clients write (`ProgramLogic/Level/Level.lean`) the
decoder is the development's (the class `InvGS`, `Model/Tower/Invariants.lean`) and the domain is a cut, so the judgment
shows a level and an interface: `pwpAt b J X E e Φ` is `pwp (cut b) (dec InvGS.interp) J X E e Φ`.
The queue is such an interface, given as a specification of two calls:

    put q (f, a)   from  W (cut r, f a, λ _, True),   returns #()         at any mask
    runTask q                                           returns any value    at a mask ⊇ cut r

`W` is the family of weakest preconditions of the specification. In a client's proof it is
the `pwp` against the client's own interface `J`, which contains the queue's and may contain
the interfaces of other libraries. So a task is specified by

    taskWp r J f a  :=  pwpAt r J ⊥ (cut r) (f a) (λ _, True)

It is a weakest precondition *at the level `r`* (over the cut at `r`), below the queue, and
it fits at `r` whenever `J` preserves fitting at `r` (`fits_taskWp`), although the task may
call `put` and `runTask`, whose implementations open the queue's invariant: those calls are
operations of the interface, not steps of the task. The lock invariant stores `taskWp r J` as
it is.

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
interface `J` of the tasks that preserves fitting at `r`, and for every residual interface
`J'`:

    queue_implements :
      (queueCalls r q).ImplementsAt r J N (isQueue r N q J) J'

An implementation of a specification of calls is one statement per call, with an arbitrary
postcondition and no evaluation context: `put` by `put_spec`; `runTask` by running its code,
where the call `f a` of the task taken out is discharged by handing the stored `taskWp` back
to the linking theorem. The general theorem (`CallSpec.pwp_link_implements`,
`ProgramLogic/Judgment/Compose.lean`) turns a `pwp` against the interface over `cut r`, with the handle,
into a `pwp` over the host domain against the residual interface, with no disjointness
condition between the client's domain and the names of the library. In the level form
(`CallSpec.pwpAt_link`) a client at the level `r` becomes a program at every level above `r`.
For one queue and nothing else it is `queue_link`, with the empty residual interface.

### 11.2 The queue as a library

The client rules `pwp_put` and `pwp_runTask` hold against every interface that contains the
queue's; the containment is found by instance search, so a proof against a union of
interfaces calls each library's rules directly. A specification proved against the queue's
interface alone holds against every larger one (`pwp_sub_iface`; `decr_spec_sub`,
`helper2_spec_sub`, …). Four programs test the composition
(`no-step-index/NoStepIndex/Examples/ProgramLogic/`):

* **Two queues whose tasks call each other** (`TaskQueueCompose.lean`), the case that §10
  lists as not covered by the class-based design. A task of the first queue puts into the
  second a task that runs a task of the first, outside tail position, and puts a helper back.
  The tasks are specified per instance, against the union of the two interfaces (`ping_spec`,
  `pong_spec`), and the two implementations link at once, each by `queue_implements`
  (`queue_link_union`). `init` does not create two such queues per instance: it forks the
  worker of the first, whose tasks are stored against an interface that mentions the second,
  before the second exists. So the closed program is one proof against the static library
  (§11.4), to which the per-instance part is moved by the bridge (`main2_spec`); `main2_safe`
  is the closed statement.
* **A queue whose tasks take a lock of another library** (`TaskQueueLock.lean`,
  `Lock.lean`). The lock is a first-order specification of calls, with its own
  implementation (`Lock.implements`). The tasks are specified by the lock library's own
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
  linked family of the linking theorem (`pwp_link`) is closed under the implementation's
  evaluation contexts (`linked_intro_ctx`), and the algebra of implementations is stated over
  it. The queue, which stores callbacks, and `withLock`, which runs them under its own
  context, are linked at once from their existing implementations (`link5`, `main5_safe`).

### 11.3 The cost of the per-instance interface

The interface `queueIface r q` of §11 to §11.2 mentions the value `q` of one queue, known at run
time. Two costs follow from that, and §11.4 removes both:

* A program that creates the queue and then uses it is verified in two parts: the creation at
  the host, the rest against the interface, linked (`main_spec`).
* The invariant of a queue mentions the interface of its tasks, and that interface mentions
  the handles of the libraries the tasks call. `init` allocates the invariant and forks the
  worker at once, so it creates a queue only when all those libraries exist already
  (`init_spec_of_worker`: the worker is linked at the creation; the tests with a lock create
  the lock first). The order of creation follows the dependencies, and two queues whose tasks
  call each other have no such order.

Two more do not depend on the form of the interface:

* The implementation serves clients at the level of the queue's rank. A client verified at a
  lower level is first raised to it (`pwpAt_mono`); a closed program is raised to a higher one
  after linking. This order is forced: the stored tasks must fit at the rank of the queue.
* The queue's interface says nothing about which task `runTask` runs, so a client cannot
  conclude that a task it put has run.

### 11.4 The static interface: creation is an operation

An interface need not mention run-time values. In the static form
(`Examples/ProgramLogic/Static/TaskQueueStatic.lean`) the queue library has one interface, fixed before the program
runs:

    init #()       at any mask               returns some q, with tok γ q
    put q (f, a)   given tok γ q             as before
    runTask q      given tok γ q             as before

The code of the queue does not change. `init`, with its fork, is the creation operation.
`tok γ q` is a persistent ghost token: "`q` is registered in the registry `γ`"
(`Model/Tokens/RegCam.lean`, `Model/Tokens/Tokens.lean`). It is base ghost state, of rank zero, so it
fits at every rank: a task may hold the tokens of the queues it uses, and nothing about tokens
appears in what a queue stores. The handle of the library is one *master invariant* that holds
the handles `isQueue r N q J` of all registered queues (`queueFam`, an invariant family,
`Model/Tokens/InvFam.lean`). It is allocated before the program starts.

| Iris | here |
|---|---|
| `inv N P`, held by clients | `tok γ q`, a token of rank zero |
| `wsat`, which holds all bodies | the master invariant, which holds all handles |
| allocating an invariant | the call `init`: its implementation allocates the queue's invariant and registers it |
| opening through the handle | a call with the token: the implementation looks the handle up |

Two general theorems carry the per-instance development over, so nothing of §11 to §11.2 is
proved again:

* *Implementations* (`CallSpec.Implements.family`, `ProgramLogic/Knowledge/Licence.lean`). For any family
  `C : H → CallSpec` of call specifications and any token, implementations of the instances and
  a lookup from a token to the handle of its instance implement "a call of `C h`, for some `h`
  whose token is given". For the queue the instances are implemented by `queue_implements`, the
  lookup opens the master invariant (`invFam_lookup`), and creation is proved directly: it runs
  the code of `init`, and its forked worker is a client thread, handed to the linked family
  (`queueLib_implements`).
* *Clients* (`CallSpec.gwp_of_instance`). Under the token of `q`, a judgment against the
  interface of the one queue `q` is a judgment against the library's interface. So the task
  lemmas are moved by one line each (`decr_spec_tok`, `forever_spec_tok`, `helper2_spec_tok`),
  and a client may prove everything after the creation per instance and move once.

The tests (`Examples/ProgramLogic/Static/TaskQueueStaticClient.lean`), each one proof against one interface, linked
once (`queueLib_closed`), safe from the empty heap:

* The original `main`, unchanged, with the closed statement it had (`main_static_spec`,
  `main_static_safe`). The script after the creation is the old one.
* A task that creates a new queue each time it runs and puts itself into it (`mainSpawn_safe`).
  The number of queues and workers is unbounded and not known at linking; with the per-instance
  interface this program has no specification.
* Two queues and a task that bounces between them, holding both tokens (`mainPing_safe`).

What the static form costs: the master invariant is one rank above the handles it holds, so
the library is linked at a level above `Rank.succ r`, one more than a queue alone; the rules of
the library do not determine its rank and registry from the call, so they are written out; and
moving a per-instance judgment needs the ambient interface to frame persistent propositions
(`Iface.PersFrame`, which the interfaces of the queue and of the lock have).

**What is static and what is allocated at run time.** Static, per development, as `Σ` is in
Iris: the libraries, the shape of their specifications, and the tables of propositions that
instances are indexed by. Allocated at run time: the instances; the code passed through a call
(a task), with any specification at the client's level; and specifications that are arbitrary
propositions of rank below the level, through a table of saved predicates. Two more libraries
show the range:

* *Closures* (`Examples/ProgramLogic/Tokens/Closures.lean`). One interface with two operations: the evaluation of
  a closure expression, which registers the closure at an entry of a *specification table*
  from a persistent proof of its body, and the call of a registered closure through its token.
  The body may assume the token of the function itself, so a recursive call goes through the
  token, with no later and no induction. Landin's knot is one proof whose only invariant is
  `∃ f, l ↦ f ∗ fnTok γ f #()`, of rank zero (`knot_safe`). With the table of saved predicates
  the specification of a closure is any pair of predicates of rank below the level, allocated
  at run time (`pwpAt_fn_create_saved`).
* *The lock* (`Examples/ProgramLogic/Static/LockStatic.lean`), whose protected resource is a proposition: an
  instance is a lock and an entry of a table of resources. It is composed with the static
  queue in one program (`Examples/ProgramLogic/Static/TaskQueueLockStatic.lean`).

The context store of the kernels was already in this form: its interface mentions no run-time
value, a deposit parks an arbitrary continuation, and its tokens are ghost cells. A *family*
of stores created at run time would be a family of interfaces that are not specifications of
calls (`Iface.family`), linked by `pwp_link` like any interface; no kernel has been ported to
it.

Not done: registering at run time a specification together with the proof of its
*implementation over the linked world*. The stored proofs above are judgments at the client's
level, which fit at the rank of the master invariant (`fits_pwpAt`); a judgment over the linked
world, which contains the master invariant, is outside that lemma.

### 11.5 Instances indexed by propositions

The interface of one lock, `lockIface l P`, is indexed by the proposition `P` it protects, and
`P` is arbitrary. The static form of §11.4 indexes instances by first-order data, and `P`
comes from a table. Which of the two a client lemma is written against does not have to be
chosen: a lemma is stated per instance, against every interface that contains `lockIface l P`,
and a *handle* removes that interface, whatever way the instance was obtained
(`Examples/ProgramLogic/Static/LockHandle.lean`):

    handle ∗ pwp S d (lockIface l P ∪ J) X E e Φ  ⊢  pwp S d J X E e Φ

| the rank of `P` | handle | created | condition |
|---|---|---|---|
| below the level of the code that uses the lock | the invariant `isLock s N l P` | at run time, by any code of that level, for any `P` | none on `P`; `J` keeps the names of the lock (`pwp_of_isLock`) |
| the level of the code that uses the lock | `isLockAt γ Res l P`, of rank zero | at run time, by a call of the static library | `P` is an entry of the table `Res`, up to equivalence (`InTable`, by instance search) |
| the level of the code that uses the lock | none: the instance is in the interface | before the link | none on `P` |

The first line is Iris's `is_lock`: when the resource is below the code that uses the lock, no
interface is involved. The second is the case that needs a library: the resource holds
judgments of the level of its users (the slot of the test below holds a task of the queue the
users are in). `isLockAt γ Res l P := ∃ x, tok γ (l, x) ∗ ⌜Res x ⊣⊢ P⌝` hides the entry: the
rules for creation, `acquire` and `release` mention `P` only (`pwp_newLock_at`,
`pwp_acquire_at`, `pwp_release_at`), the handle is persistent and fits everywhere, and tables
are composed by sums, with the membership of an entry found by instance search
(`Table.ofLoc`, `Table.sum`). The general form, for any family of call specifications, is
`CallSpec.handle` with `CallSpec.gwp_of_handle` (`ProgramLogic/Knowledge/Licence.lean`).

The tests: one critical section, specified once per instance, is used with a table handle,
with a direct handle and at a link (`crit_spec`, `crit_at`, `crit_isLock`, `crit_linked`). A
task `maker` of the queue creates, each time it runs, a cell and a lock that protects "the
cell holds a runnable task of the queue's level", and gives the handle to two tasks that it
puts into the queue; they take the stored task out under the lock and put it into the queue.
This is one proof, generic in the table, safe from the empty heap (`mainSlot_safe`), and it
holds as it is at the sum of two tables, in a program that also has a counter with a lock
(`mainBoth_safe`).

**What cannot be combined.** A handle created at run time, that fits at the level of its
users, for a proposition of that level that is in no table.

* The table cannot be made large enough: for every table there is a proposition of rank zero
  that is equivalent to none of its entries (`exists_not_entry`,
  `Examples/Model/Tokens/NoUniversalTable.lean`; Cantor's argument on the tokens).
* A handle that carries `P` as data is ghost state that holds `P`, and ghost state of a rank
  holds propositions of lower ranks only. That restriction is what the tower has in place of
  the later. So such a handle sits one rank above `P`, which is the first line of the table.
* In no form may the resource of a lock contain code that uses that lock: with a table or at a
  link the definition would be circular (the table would mention the interface of the library
  over itself). A resource that could do so, with handles created at run time, is the setting
  of the known paradox of invariants without a later. This paradox has not been replayed
  against these interfaces.

A proposition of the level that is in no table can be attached to an instance through a
parameter of the judgment only. The interface of one instance at a link is that. A dynamic
form is conceivable: creation as an operation whose continuation is verified against the
interface extended with the new instance. It is not built, and it would not have modular
rules as the judgment stands: the operation captures the continuation of its thread, so the
interface is not composable (no bind across a creation, and the linking theorem asks for a
composable client interface), and a function that creates an instance would need a
specification in continuation form. It would take an index of the judgment for the instances
in scope.

That form was examined afterwards. No index on the judgment is needed: the instances known
in a scope are a parameter of the *propositions*, and the same judgment is taken in the logic
of propositions that are monotone in the scope (`Model/Scoped/Instance.lean`,
`ProgramLogic/Scoped/Instance.lean`; the lock with instances created in a scope,
`Examples/ProgramLogic/Scoped/LockScoped.lean`).

### 11.6 For the port

This is a statement about the prototype. Lantana's `lwp` has no interface parameter, and the
lane's files follow §2 to §7.

Decided on 2026-12-10: the port takes the interface. What the prototype offers it, in the
order in which the pieces depend on each other: the judgment against an interface with its
linking theorem (`ProgramLogic/Judgment/Link.lean`); the composition layer (`ProgramLogic/Judgment/Compose.lean`); the
level form, in which the decoder is the development's and the domain is a cut, which matches
the port's `InvGS` and `InvDomain.cut` (`ProgramLogic/Level/Level.lean`); the static form of §11.4; and the
handles of §11.5. The
prototype is for safety only: nothing here says how obligations, fuel and fairness pass through
an interface. That was tried on a copy of the port, where the interface is a second judgment
next to `lWP` (`docs/simplifying-the-port.md`, §4).

### 11.7 After this note

The queue of §11 stores the judgment of a task against an interface. The prototype now has
the queue's operations proved once for any element (`Examples/ProgramLogic/Library/LockedQueue.lean`: `put` and
`take` from a callable lock, over an element predicate), and three queues that are its
instances, which differ in what a stored task is:

| a stored task is | file | what must exist before the queue | the task may use |
|---|---|---|---|
| a judgment against an interface (§11) | `Examples/ProgramLogic/Library/TaskQueue.lean` | everything the tasks call | the operations of the interface |
| a floor of a judgment | `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` | nothing | what has a rank at most the queue's |
| a token of a code table, with a first-order precondition | `Examples/ProgramLogic/Tokens/TokenQueue.lean` | nothing (the table is linked before the program runs) | what the proof of the task's body holds when the task is created |

The reason there is a choice at all, and no fourth way that removes the order of creation, is
that a resource cannot hold a judgment that assumes that resource
(`Examples/Model/Basics/NegativeFixpoint.lean`). Two other things changed for the queue. A library that
uses another one is proved from the lower library being *callable*, which a handle or an
interface gives (`CallSpec.Callable`, `ProgramLogic/Judgment/Call.lean`); the queue is the lock library's
client in this way, so the lock is proved once. And the judgment is now up to a closure with
two hypotheses (`gwp`), so the rules of §11 hold at all hypotheses and bind needs no
condition on the interface.

Where to read: the prototype's `README.md` ("How a resource refers to code", "Functions with
their own specification", the bullet "By interface or by handle"), and for the port
`docs/simplifying-the-port.md`.
