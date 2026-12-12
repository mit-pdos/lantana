module

public import NoStepIndex.Examples.ProgramLogic.Library.LockedQueue

/-! # A task queue whose tasks put tasks into it, with no later

Lantana's key example of impredicativity (`Lantana/HeapLang/Examples/TaskQueue.lean` and
`TaskQueueClient.lean`, in the step-indexed logic): a queue whose invariant stores, for every
queued task `(f, a)`, the task's specification; a worker thread takes the tasks out and runs
them; a *reentrant* task, when run, puts a successor into the same queue, so its specification
mentions the queue whose invariant stores it. In Iris this is the guarded fixed point through
the later. Here the handle of the queue's invariant (rank `Rank.succ r`) is not storable in its
body (rank `r`, `not_fits_isQueue`), and a weakest precondition that may open the invariant does
not fit at `r` either.

**The design: the queue is an interface.** The tasks, and every other client, are verified
*below* the queue, at the level `r` (over the cut at `r`), by the weakest precondition against an
interface (`ProgramLogic/Judgment/WeakestPre.lean`, in the form of levels of `ProgramLogic/Level/Level.lean`). The
queue's operations are given as a call specification (`queueCalls r q`, a `CallSpec`), with two
calls:

    put q (f, a)   at any mask,               from  W (cut r, f a, λ _, True),  returns `#()`
    runTask q      at a mask containing `cut r`,                                returns any value

Both are monotone in the mask, as a call specification is (`CallSpec.mask_mono`); `runTask`
runs a stored task, whose weakest precondition is at the mask `cut r`. It is the instance at the
identity and the mask `cut r` of the call specification `queueCallsOf st E₀ q` of a task queue
that stores `st` of a task's weakest precondition at the mask `E₀`, whose rules for clients
(`queueCallsOf.pwp_put`, `queueCallsOf.pwp_runTask`, `queueCallsOf.pwp_worker`) and the branch
`runTask` of whose implementation (`queueCallsOf.runTask_linked`) are proved once; the queue of
`Examples/ProgramLogic/Stored/TaskQueueFloor.lean` is the instance at the floor. Here `W` is the family
of weakest preconditions of the specification: in a client's proof it is the weakest
precondition against the client's *ambient* interface `J`, any interface that
contains the queue's interface `queueIface r q` (`Iface.Sub`, `ProgramLogic/Judgment/Iface.lean`). A task
handed to `put` is specified by

    taskWp r J f a  :=  pwpAt r J ⊥ (cut r) (f a) (λ _, True)

and that task may itself call `put` and `runTask`, and every other operation of `J` (those of
another queue, for instance), in any evaluation context. No handle of the queue appears in it,
and it fits at the rank `r` of the queue as soon as `J` preserves fitting at `r` (`fits_taskWp`,
by `fits_pwpAt`; the queue's call specification preserves fitting at every rank from `r` on,
`queueCalls_fitsAt_of_le`), so the lock invariant stores it as it is.

**Programs**: `putV`, `takeV`, `runTaskV`, `workerV`, `initV` of
`Examples/ProgramLogic/Library/TaskQueueCode.lean`, on a queue `q = (lock, cell)` whose cell holds a functional
list (LIFO) and whose lock is the spin lock of `Examples/ProgramLogic/Library/Lock.lean` (`acquireV`,
`releaseV`).

**The queue is a client of the lock library.** At the rank `r` of the queue (generic: any rank
type `I`, any `r`), in the namespace `N`, at the decoder of the development (`LabelGS`), for an
ambient interface `J` that preserves fitting at `r`, the queue is the queue on a lock of
`Examples/ProgramLogic/Library/LockedQueue.lean` whose elements are tasks with their specifications: the content
of the queue is the resource of a lock of `Examples/ProgramLogic/Library/Lock.lean`, and the handle of the queue
is the lock's handle with the queue's value:

    taskRes r J t        := ∃ f a, ⌜t = (f, a)⌝ ∗ taskWp r J f a
    queueContent r J c   := LockedQueue.content (taskRes r J) c
                          = ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes r J t
    isQueue r N q J      := LockedQueue.isQueue r N q (taskRes r J)
                          = ∃ l c, ⌜q = (#l, #c)⌝ ∗ isLock r N #l (queueContent r J c)

So the lock invariant of the queue is the invariant of the lock over the queue's content
(`queueBody r J l c = lockBody l (queueContent r J c)`), and the queue has no invariant and no
proof about the lock or the list of its own.

The interface of a queue mentions the queue's value, and the invariant of a queue mentions the
ambient interface, which may mention other components. So the invariant is allocated after the
two allocations of `init`, which give `q` with the raw resources (`queueRaw q`: the free lock and
the empty list), by a ghost update, for any ambient interface (`isQueue_alloc`, by
`LockedQueue.isQueue_alloc`); then `init` forks the worker (`LockedQueue.init_spec_of_worker`).
The ambient interface may depend on `q` and on every component created before `init`
(`init_spec_of_worker`), not on those created after it: a program whose queue has tasks that call
a component created after the queue uses the static form of the queue (below; two queues whose
tasks call each other, `Examples/ProgramLogic/Static/TaskQueueCompose.lean`).

**The operations, proved once, from a callable lock.** `put` and `take` are those of the queue on
a lock (`LockedQueue.gwp_put`, `LockedQueue.gwp_take`, which call `acquire` and `release` by the
rules of the lock library), from the hypothesis that the lock's operations are callable
(`CallSpec.Callable`, from a handle `R`, at the masks that contain names `T`), at the element
predicate `taskRes r J`: `put_spec_of_callable` (acquire, push the task with its weakest
precondition, release) and `take_spec_of_callable`. The implementation of the queue's calls
follows from that hypothesis in every linking context (`queue_implements_of_callable`): `put` is
`put_spec_of_callable`; `runTask` runs its code: `take`, then the call `f a` of the task taken
out, which is the task's stored weakest precondition, raised from the mask `cut r` to the mask of
the call (`gwp_mask_mono`) and handed back to the linking theorem in tail position (the linked
family `linked`, `linked_intro`). The lock is callable in two ways, and each is one line:

* **by handle**: from the handle of the lock, with the names of its invariant
  (`Lock.callable`), against every residual interface. Then the queue on its lock is one
  library, whose handle is `isQueue` (`CallSpec.Implements.exists_handle`,
  `CallSpec.Implements.pure_handle`). **The implementation, stated once**, `queue_implements`:
  for every composable `J` that preserves fitting at `r` and every residual interface `J'`, the
  handle `isQueue r N q J` implements the calls of `queueCalls r q` made by clients at the level
  `r` against `J`, with the names `nspace r N`, in every larger linking context
  (`CallSpec.ImplementsAt`). At the host, by the handle of the queue: `put_spec`, `take_spec`,
  over every domain and at every mask that contain the names of the lock invariant, since a call
  may come at any mask and the domain of an implementation is `cut r ∪ T`. Linking one queue
  alone (`queue_link`, `J := queueIface r q`, residual `∅`) is `CallSpec.pwpAt_link`: a client
  at the level `r` is a closed program at every level above `r`; linking two queues whose tasks
  call each other is `Examples/ProgramLogic/Static/TaskQueueCompose.lean`, and a queue with another library
  `Examples/ProgramLogic/Compose/TaskQueueLock.lean`.
* **by interface** (`queue_implements_iface`): the lock in the residual interface, with no names
  and no handle (`CallSpec.Callable.of_sub`). The queue is linked first, in its own world, into a
  client of the lock's interface, and the lock after it (`queue_link_two`). This is the way for
  code that cannot hold the lock's handle.

| Lantana (step-indexed; `Lantana/HeapLang/Examples/TaskQueue.lean`, `Handoff.lean`) | here |
|---|---|
| `isTask ℓ f a K`: a triple `taskAt`, under a later | `taskRes J t`: the task's `pwp`, as it is |
| `isTaskQueue ql γ ℓ` | `isQueue r N q J` (persistent, rank `Rank.succ r`) |
| `putTask_spec` (handle and `isTask`) | the call `put` of `queueCalls`; `put_spec` at the host |
| `runTask_spec` | the call `runTask` of `queueCalls`; `runTask_spec` at the host |
| `worker_spec`, `init_spec` (Löb induction) | `pwp_worker`, `worker_spec`, `init_spec` |
| a task holds `isTaskQueue` (under a later) | a task is verified against the interface, no handle |

## What is shown

* The interface: `queueCalls` (the instance of `queueCallsOf` at the identity), its fitting
  (`queueCalls_fitsAt_of_le`, the instance `queueCalls_fitsAt`), its rules for clients against any
  ambient interface that contains it, over any domain (`pwp_put`, `pwp_runTask`, at any
  coinduction hypothesis, which may hold the task handed to `put`), and the worker as a client
  (`pwp_worker`, by coinduction); each is the rule of `queueCallsOf` at the identity. The
  specification of a task, its fitting and its rank (`taskWp`, `fits_taskWp`, `hasRank_taskWp`)
  are in `Examples/ProgramLogic/Library/TaskQueueCode.lean`; from them instance search ranks the content of a
  queue and the body of its lock invariant. Linking with the queue's implementation
  (`queue_implements`) is for clients at the queue's rank `r`.
* Creation: `isQueue_alloc` (the lock invariant over the empty content, from the raw resources
  `queueRaw`, for any ambient interface).
* The operations on a callable lock, over any domain, against any interface, at any mask that
  contains the lock's names and at all hypotheses: `put_spec_of_callable`,
  `take_spec_of_callable`; at the host, by the handle of the queue, at every decoder:
  `put_spec`, `take_spec`.
* The implementation: `queue_implements_of_callable` (its branch `runTask` is
  `queueCallsOf.runTask_linked`); by handle, `queue_implements`; by interface,
  `queue_implements_iface`.
* `init` in a larger program, at every level above `r`: `init_spec_of_worker` (the invariant at
  an ambient interface that may depend on the new queue, the fork of the worker, whose judgment
  the premise gives from the handle of the queue).
* One queue, at every level above `r`: `queue_link` (one step, by handle), `queue_link_two` (two
  stages, by interface), `runTask_spec` (the client rule `pwp_runTask`, linked), `worker_spec`
  (`pwp_worker`, linked; postcondition `False`: it never returns).
* What a program needs from an implementation of the queue's code (`QueueKit`: a persistent
  handle, `init` with the worker given from the handle, the link of a client), and the creation
  of a queue with its worker from a kit (`QueueKit.init_spec`, the worker linked by the kit). The
  queue is a kit (`queueKit`: `init_spec_of_worker` with tasks against the interface of the queue
  alone, `queue_link`), so `init_spec` creates one queue linked alone.
* The boundary: `not_fits_isQueue` (the handle of a queue `(#l, #c)` in a nonempty namespace does
  not fit at `r`) and `not_fits_of_entails_isQueue`: no satisfiable resource that gives the
  handle fits at `r` (both from `Examples/ProgramLogic/Library/LockedQueue.lean`, for every element predicate).

## What is not shown

* Safety only: `pwp` is partial, the postcondition of a task is `True`, a task returns nothing
  to the worker; nothing about fairness or liveness (Lantana's obligations and fuel).
* A task is verified at the level `r`: what it owns and the invariants it opens are of rank
  below `r`. It cannot hold the handle of its own queue (the boundary), nor of another queue of
  rank `r` or more; it reaches another queue through the ambient interface instead.

## Compared with a closed weakest precondition

A closed weakest precondition would store, per task, a resource and a *pure* fact, membership in
a class of tasks defined as a greatest fixed point (with a contract quantified over a coinduction
hypothesis for `runTask`), a construction specific to this example. Here the general mechanism
does the work:

* no class of tasks, no contract, no fixed point in the example: a task is specified by its
  `pwp`; a self-putting task is verified by the ordinary coinduction of `pwp` (`pwp_pcoind`);
* a task may call `runTask` in any evaluation context (`helper2_spec` in
  `TaskQueueClient.lean`);
* the rank of a stored task is that of `pwpAt`, by the general lemma `fits_pwpAt`.

What it costs: the queue's operations are verified at the host and the clients below, so a
program that creates the queue and then uses it (`main`) is linked after the creation
(the link of the kit, `queue_link`, applied to the rest of the program, in `main_of_kit`).

## The static form

`Examples/ProgramLogic/Static/TaskQueueStatic.lean` gives the queue as a static library: one interface, fixed
before the program runs, in which creation (`init`) is a call that returns a persistent token `tok γ
q`, and the calls of a queue are given its token; one master invariant (an invariant family) holds
the handles `isQueue` of all registered queues. A program that creates queues and uses them is
then one proof, linked once (`Examples/ProgramLogic/Static/TaskQueueStaticClient.lean`). There
the base has the registry of those tokens as a component (`TokenIn Val B`).

## The setting

That of `Examples/ProgramLogic/Library/TaskQueueCode.lean`: the propositions `QProp I B GF` over
any base `B` that has a heap; this file uses no token. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open Lock (lockCalls lockIface lockBody isLock)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The call specification of the queue -/

/-- The call specification of a task queue `q` that stores, for a task `(f, a)` handed to `put`,
the image under the monotone *storage map* `st` of the task's weakest precondition at the mask
`E₀`: `put q (f, a)`, at any mask, takes `st (W (E₀, f a, λ _, True))` (in the family `W`) and
returns `#()`; `runTask q`, at a mask that contains `E₀`, returns any value. The queue of this file
stores the weakest precondition itself, over the cut at its rank (`queueCalls r q`: the identity
at `cut r`); the queue of `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` stores its floor (`queueCallsF r E₀
q`: `floor r` at `E₀`). The rules of the clients (`queueCallsOf.pwp_put`, …) and the branch
`runTask` of an implementation (`queueCallsOf.runTask_linked`) are proved once, here. -/
def queueCallsOf (st : QProp I B GF → QProp I B GF)
    (hst : ∀ {P Q : QProp I B GF}, (P ⊢ Q) → st P ⊢ st Q) (E₀ : NSet (IName I)) (q : Val) :
    CallSpec (QProp I B GF) (IName I) Exp Val where
  spec W E e Q := iprop(
    (∃ f a : Val, ⌜e = hl(v(&putV) v(&q) v((&f, &a)))⌝ ∗
      st (W (E₀, hl(v(&f) v(&a)), fun _ => iprop(True))) ∗ Q hl_val(#())) ∨
    (⌜e = hl(v(&runTaskV) v(&q)) ∧ NSet.Subset E₀ E⌝ ∗ ∀ v, Q v))
  mono := by
    intro W W' h E e Q
    exact or_mono (exists_mono fun f => exists_mono fun a =>
      sep_mono_right (sep_mono_left (hst (h _)))) .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨(⟨%f, %a, %h, HW, HQ⟩ | ⟨%h, HQ⟩), HQQ⟩
    · ileft
      iexists f, a
      isplitr
      · ipureintro; exact h
      isplitl [HW]
      · iexact HW
      · iapply HQQ $$ HQ
    · iright
      isplitr
      · ipureintro; exact h
      · iintro %v
        iapply HQQ
        iapply HQ
  not_value := by
    intro W E e Q
    iintro (⟨%f, %a, %h, -⟩ | ⟨%h, -⟩)
    · ipureintro; rw [h]; rfl
    · ipureintro; rw [h.1]; rfl
  mask_mono := by
    intro W E E' e Q hE
    exact or_mono .rfl (sep_mono_left (pure_mono fun h => ⟨h.1, h.2.trans hE⟩))

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of a task queue with a storage map, unfolded. -/
theorem queueCallsOf_spec {st : QProp I B GF → QProp I B GF}
    {hst : ∀ {P Q : QProp I B GF}, (P ⊢ Q) → st P ⊢ st Q} {E₀ : NSet (IName I)} {q : Val}
    {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp} {Q : Val → QProp I B GF} :
    (queueCallsOf st hst E₀ q).spec W E e Q = iprop(
      (∃ f a : Val, ⌜e = hl(v(&putV) v(&q) v((&f, &a)))⌝ ∗
        st (W (E₀, hl(v(&f) v(&a)), fun _ => iprop(True))) ∗ Q hl_val(#())) ∨
      (⌜e = hl(v(&runTaskV) v(&q)) ∧ NSet.Subset E₀ E⌝ ∗ ∀ v, Q v)) :=
  rfl

/-- The call specification of the queue `q`, for clients over the cut at `r`: `put q (f, a)`, at
any mask, takes the weakest precondition of the task `f a` at the mask `cut r`, in the family
`W`, and returns `#()`; `runTask q`, at a mask that contains `cut r`, returns any value
(`queueCallsOf` with the identity as the storage map, at `cut r`). -/
abbrev queueCalls (r : I) (q : Val) : CallSpec (QProp I B GF) (IName I) Exp Val :=
  queueCallsOf id id (cut r) q

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of the queue, unfolded. -/
theorem queueCalls_spec {r : I} {q : Val} {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)}
    {e : Exp} {Q : Val → QProp I B GF} :
    (queueCalls r q).spec W E e Q = iprop(
      (∃ f a : Val, ⌜e = hl(v(&putV) v(&q) v((&f, &a)))⌝ ∗
        W (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∗ Q hl_val(#())) ∨
      (⌜e = hl(v(&runTaskV) v(&q)) ∧ NSet.Subset (cut r) E⌝ ∗ ∀ v, Q v)) :=
  rfl

/-- The interface of the queue `q`: its calls, in any evaluation context. -/
abbrev queueIface (r : I) (q : Val) : QIface I B GF :=
  (queueCalls r q).iface

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of the queue `q` of rank `r` preserves fitting at every rank `b` from
`r` on: the weakest precondition of a task handed to `put` is at the mask `cut r`, which is
below `b`. -/
theorem queueCalls_fitsAt_of_le {r b : I} {q : Val} (h : r ≤ b) :
    (queueCalls (B := B) (GF := GF) r q).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [queueCalls_spec]
  exact (Fits.exists fun _ => Fits.exists fun _ => (fits_pure _ _).sep
    ((hX _ ⟨cut_mono h, fun _ => fits_true b⟩).sep (hQ _))).or
    ((fits_pure _ _).sep (Fits.forall fun v => hQ v))

/-- The call specification of the queue preserves fitting at its rank `r`. So does its interface,
and every union of such interfaces, by instance search (`Iface.FitsAt.callSpec_iface`,
`Iface.FitsAt.union`). -/
instance queueCalls_fitsAt {r : I} {q : Val} : (queueCalls (B := B) (GF := GF) r q).FitsAt r :=
  queueCalls_fitsAt_of_le Rank.le_rfl

/-- The call specification of the queue frames persistent propositions (`CallSpec.PersFrame`):
the weakest precondition of the task handed to `put` receives the proposition. So a client lemma
against the interface of the queue `q` carries over to a static interface of a family of queues,
given the token of `q` (`CallSpec.gwp_of_instance`; `forever_spec_family`, … in
`Examples/ProgramLogic/Static/TaskQueueStaticClient.lean`). -/
instance persFrame_queueCalls {r : I} {q : Val} :
    (queueCalls (B := B) (GF := GF) r q).PersFrame := by
  refine ⟨fun P _ W E e Q => ?_⟩
  rw [queueCalls_spec, queueCalls_spec]
  iintro ⟨#HP, (⟨%f, %a, %h, HW, HQ⟩ | H)⟩
  · ileft
    iexists f, a
    isplitr
    · ipureintro; exact h
    isplitl [HW]
    · isplitr
      · iexact HP
      · iexact HW
    · iexact HQ
  · iright
    iexact H

/-- The interfaces of two queues of rank `r`, and their union, preserve fitting at `r`. -/
example {r : I} {q₁ q₂ : Val} :
    (queueIface (B := B) (GF := GF) r q₁).FitsAt r ∧
      (queueIface (B := B) (GF := GF) r q₁ ∪ queueIface r q₂).FitsAt r :=
  ⟨inferInstance, inferInstance⟩

/-! ### The rules of the clients, for every storage map -/

namespace queueCallsOf

variable {st : QProp I B GF → QProp I B GF} {hst : ∀ {P Q : QProp I B GF}, (P ⊢ Q) → st P ⊢ st Q}
  {E₀ : NSet (IName I)} {q : Val} {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF}
  {J : QIface I B GF} [Iface.Sub (queueCallsOf st hst E₀ q).iface J]

include st hst

/-- The rule of `put` for the clients of a task queue with the storage map `st`, over any domain,
against an ambient interface that contains the interface of the queue, at any mask and any
coinduction hypothesis `X`: the task is handed over as `st` of its weakest precondition at the
mask `E₀`, which may be in `X`. -/
theorem pwp_put {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {f a : Val}
    {Φ : Val → QProp I B GF} :
    iprop(st iprop(X (E₀, hl(v(&f) v(&a)), fun _ => iprop(True)) ∨
        pwp S d J X E₀ hl(v(&f) v(&a)) (fun _ => iprop(True))) ∗ Φ hl_val(#())) ⊢
      pwp S d J X E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueCallsOf st hst E₀ q))
  rw [queueCallsOf_spec]
  iintro ⟨Hwp, HΦ⟩
  ileft
  iexists f, a
  isplitr
  · ipureintro; rfl
  isplitl [Hwp]
  · iexact Hwp
  · iexact HΦ

/-- The rule of `runTask` for the clients of a task queue with a storage map, over any domain,
against an ambient interface that contains the interface of the queue, at a mask that contains
`E₀` and any coinduction hypothesis. -/
theorem pwp_runTask {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {Φ : Val → QProp I B GF}
    (hE : NSet.Subset E₀ E) :
    iprop(∀ v, Φ v) ⊢ pwp S d J X E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueCallsOf st hst E₀ q))
  rw [queueCallsOf_spec]
  iintro HΦ
  iright
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  · iexact HΦ

/-- The worker is a client of a task queue with a storage map: against an ambient interface that
contains the interface of the queue, at a mask that contains `E₀`, it calls `runTask` for ever
and never returns (postcondition `False`). By coinduction (`gwp_cofix_indexed`): one round, the
call `runTask` and the β-step back to the call of the worker, ends in the guarded hypothesis. -/
theorem pwp_worker {E : NSet (IName I)} (hE : NSet.Subset E₀ E) :
    ⊢ pwp S d J ⊥ E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  refine gwp_cofix_indexed (A := Unit) (I := fun _ => iprop(emp)) (E := fun _ => E)
    (e := fun _ => hl(v(&workerV) v(&q))) (Φ := fun _ _ => iprop(False))
    (fun g' _ hg _ => ?_) ()
  change emp ⊢ pwp S d J g' E hl(v(&workerV) v(&q)) (fun _ => iprop(False))
  iintro -
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply pwp_runTask (st := st) (hst := hst) hE
    iintro %v
    itrivial
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  hl_norm
  iapply hg ()
  itrivial

end queueCallsOf

/-! ### The rules of the clients of the queue -/

section Client

variable {r : I} {q : Val} {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF}
  {J : QIface I B GF}

/-- The rule of `put` for the clients of the queue, over any domain, against an ambient
interface that contains the interface of the queue, at any mask and any coinduction hypothesis
`X`: the task is handed over with its weakest precondition at the mask `cut r`, which may be in
`X` (`queueCallsOf.pwp_put` at the identity). -/
theorem pwp_put [Iface.Sub (queueIface r q) J] {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)}
    {f a : Val} {Φ : Val → QProp I B GF} :
    iprop(X (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∨
        pwp S d J X (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))) ∗ Φ hl_val(#()) ⊢
      pwp S d J X E hl(v(&putV) v(&q) v((&f, &a))) Φ :=
  queueCallsOf.pwp_put (st := id) (hst := id) (E₀ := cut r)

/-- The rule of `runTask` for the clients of the queue, over any domain, against an ambient
interface that contains the interface of the queue, at a mask that contains `cut r` and any
coinduction hypothesis (`queueCallsOf.pwp_runTask`). -/
theorem pwp_runTask [Iface.Sub (queueIface r q) J] {X : Cfg I B GF → QProp I B GF}
    {E : NSet (IName I)} {Φ : Val → QProp I B GF} (hE : NSet.Subset (cut r) E) :
    iprop(∀ v, Φ v) ⊢ pwp S d J X E hl(v(&runTaskV) v(&q)) Φ :=
  queueCallsOf.pwp_runTask (st := id) (hst := id) hE

/-- The worker is a client of the queue: against an ambient interface that contains the
interface of the queue, at a mask that contains `cut r`, it calls `runTask` for ever and never
returns (postcondition `False`; `queueCallsOf.pwp_worker`). -/
theorem pwp_worker [Iface.Sub (queueIface r q) J] {E : NSet (IName I)}
    (hE : NSet.Subset (cut r) E) :
    ⊢ pwp S d J ⊥ E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) :=
  queueCallsOf.pwp_worker (st := id) (hst := id) hE

end Client

/-! ## The content of the queue, and its handle -/

section Inv

variable [LabelGS I B GF U] (r : I)

/-- The resource of a queued task `t` against the ambient interface `J`: `t = (f, a)` with the
specification of the task. -/
abbrev taskRes (J : QIface I B GF) (t : Val) : QProp I B GF :=
  iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ taskWp r J f a)

/-- The content of the queue while the lock is free: the cell `c` holds a list of tasks, each with
its specification against `J` (`LockedQueue.content` at the element predicate `taskRes r J`). It
is the resource of the queue's lock. -/
abbrev queueContent (J : QIface I B GF) (c : Loc) : QProp I B GF :=
  LockedQueue.content (taskRes r J) c

/-- The body of the lock invariant of a queue with the lock `l` and the cell `c`, whose tasks are
specified against `J`: the body of the invariant of the lock `l` of `Examples/ProgramLogic/Library/Lock.lean`
over the content of the queue (the lock is taken, or it is free and the content is in the
invariant). -/
abbrev queueBody (J : QIface I B GF) (l c : Loc) : QProp I B GF :=
  lockBody l (queueContent r J c)

/-- The content of the queue has the rank `r` of the queue, for an ambient interface that
preserves fitting at `r`: found by instance search, from `hasRank_taskWp`. -/
example (J : QIface I B GF) [J.FitsAt r] (c : Loc) : HasRank (queueContent r J c) r :=
  inferInstance

/-- The rank of the body of the lock invariant is the rank `r` of the queue, for an ambient
interface that preserves fitting at `r`: found by instance search (`Lock.hasRank_lockBody`). -/
example (J : QIface I B GF) [J.FitsAt r] (l c : Loc) : HasRank (queueBody r J l c) r :=
  inferInstance

/-- The queue `q` with tasks against the ambient interface `J`: a pair of a lock `#l` and a cell
`#c`, where `#l` is a lock of `Examples/ProgramLogic/Library/Lock.lean` of rank `r` in the namespace `N` that
protects the content of the queue in `c` (`LockedQueue.isQueue` at the element predicate `taskRes r
J`). Persistent, of rank `Rank.succ r`. -/
abbrev isQueue (N : Name → Prop) (q : Val) (J : QIface I B GF) [J.FitsAt r] : QProp I B GF :=
  LockedQueue.isQueue r N q (taskRes r J)

/-- The handle of a queue has the rank `Rank.succ r`. -/
example (N : Name → Prop) (q : Val) (J : QIface I B GF) [J.FitsAt r] :
    HasRank (isQueue r N q J) (Rank.succ r) := inferInstance

end Inv

/-- The raw resources of a new queue `q = (#l, #c)`: the free lock `l` and the cell `c` with the
empty list, with no invariant yet (what the two allocations of `init` give). -/
abbrev queueRaw (q : Val) : QProp I B GF :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ l ↦ hl_val(#false) ∗ c ↦ listVal [])

section Alloc

variable {S : NSet (IName I)} [LabelGS I B GF U] {r : I} {N : Name → Prop} {J : QIface I B GF}
  [J.FitsAt r]

/-- The ghost allocation of a queue: the raw resources of `q` give the handle of the queue with
tasks against any ambient interface `J` that preserves fitting at `r`, over any domain that
contains the names of the lock invariant (`LockedQueue.isQueue_alloc`). -/
theorem isQueue_alloc (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) {E : NSet (IName I)} {q : Val} :
    queueRaw q ⊢ fupd S (dec LabelGS.interp) E E (isQueue r N q J) := by
  iintro ⟨%l, %c, %hq, H⟩
  subst hq
  iapply LockedQueue.isQueue_alloc hN hNS $$ H

end Alloc

/-! ## The operations, from a callable lock

Over every domain `S`, at every decoder `d`, against every interface `J'`, at every mask that
contains the names `T` of the lock, from the handle `R` of the lock: the lock's operations are
callable (`CallSpec.Callable`), by interface or by handle. -/

section Ops

variable [LabelGS I B GF U] {r : I} {J : QIface I B GF} {l c : Loc} {S E T : NSet (IName I)}
  {d : Label I B GF U → QProp I B GF} {J' : QIface I B GF} {R : QProp I B GF} [Persistent R]

/-- `put` on a callable lock, over every domain, against every interface, at every mask that
contains the lock's names `T` and at all hypotheses: from the lock's handle `R`, acquire, push
the task with its specification, release (`LockedQueue.gwp_put` at the element predicate
`taskRes r J`). -/
theorem put_spec_of_callable
    (hL : (lockCalls hl_val(#l) (queueContent r J c)).Callable S d J' T R)
    (hE : NSet.Subset T E) {X Y : Cfg I B GF → QProp I B GF} {f a : Val} {Φ : Val → QProp I B GF} :
    iprop(R ∗ taskWp r J f a ∗ Φ hl_val(#())) ⊢
      gwp S d J' X Y E hl(v(&putV) v(&hl_val((#l, #c))) v((&f, &a))) Φ := by
  iintro ⟨#HR, Hwp, HΦ⟩
  iapply LockedQueue.gwp_put hL hE
  isplitl []
  · iexact HR
  isplitl [Hwp]
  · iexists f, a
    isplitr
    · ipureintro; rfl
    · iexact Hwp
  · iexact HΦ

variable (r J) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its
specification (`LockedQueue.takePost` at `taskRes r J`). -/
abbrev takePost (v : Val) : QProp I B GF :=
  LockedQueue.takePost (taskRes r J) v

/-- `take` on a callable lock, over every domain, against every interface, at every mask that
contains the lock's names `T` and at all hypotheses: from the lock's handle `R`, acquire, pop the
first task if there is one, release (`LockedQueue.gwp_take` at the element predicate
`taskRes r J`). -/
theorem take_spec_of_callable
    (hL : (lockCalls hl_val(#l) (queueContent r J c)).Callable S d J' T R)
    (hE : NSet.Subset T E) {X Y : Cfg I B GF → QProp I B GF} {Φ : Val → QProp I B GF} :
    iprop(R ∗ ∀ v, takePost r J v -∗ Φ v) ⊢
      gwp S d J' X Y E hl(v(&takeV) v(&hl_val((#l, #c)))) Φ :=
  LockedQueue.gwp_take hL hE

end Ops

/-! ## The operations at the host, by the handle of the queue

Over any domain `S` and at any mask `E` that contain the names of the lock invariant, at every
decoder `dec D`, against every interface and at all hypotheses: the lock is callable by its handle
(`Lock.callable`); these are `LockedQueue.put_spec` and `LockedQueue.take_spec` at the
element predicate `taskRes r J`. -/

section Host

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → QProp I B GF}
  [LabelGS I B GF U] {r : I} {N : Name → Prop} {J : QIface I B GF} [J.FitsAt r] {q : Val}
  {J' : QIface I B GF} {X Y : Cfg I B GF → QProp I B GF} {Φ : Val → QProp I B GF}

/-- `put` at the host, from the handle of the queue and the specification of the task, against
every interface and at all hypotheses (`LockedQueue.put_spec`). -/
theorem put_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    {f a : Val} :
    iprop(isQueue r N q J ∗ taskWp r J f a ∗ Φ hl_val(#())) ⊢
      gwp S (dec D) J' X Y E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  iintro ⟨#Hq, Hwp, HΦ⟩
  iapply LockedQueue.put_spec hNS hNE
  isplitl []
  · iexact Hq
  isplitl [Hwp]
  · iexists f, a
    isplitr
    · ipureintro; rfl
    · iexact Hwp
  · iexact HΦ

/-- `take` at the host, from the handle of the queue, against every interface and at all
hypotheses (`LockedQueue.take_spec`). -/
theorem take_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    iprop(isQueue r N q J ∗ ∀ v, takePost r J v -∗ Φ v) ⊢
      gwp S (dec D) J' X Y E hl(v(&takeV) v(&q)) Φ :=
  LockedQueue.take_spec hNS hNE

end Host

/-! ## The implementation of the calls -/

/-- **The branch `runTask` of an implementation**, for a task queue `q` of any storage: if `take`
on `q`, from the handle `R` of the linking context, returns the empty queue or a task `(f, a)`
with `P f a`, and `P f a` gives the weakest precondition of `f a` of a client over `S` against
`J` at the mask `E₀`, then `runTask q` at a mask that contains `E₀` and the names `T` runs: on
the empty queue it returns, otherwise it takes a task and hands its weakest precondition, raised
from `E₀` to the mask of the call (`gwp_mask_mono`), back to the linked family, reached by the
last pure step (`linked_intro`). -/
theorem queueCallsOf.runTask_linked {S T E₀ E : NSet (IName I)}
    {d : Label I B GF U → QProp I B GF} {J J' : QIface I B GF} {R : QProp I B GF} [Persistent R]
    {P : Val → Val → QProp I B GF} {q : Val} {Q : Val → QProp I B GF}
    (htake : ∀ {Φ : Val → QProp I B GF},
      iprop(R ∗ ∀ v, LockedQueue.takePost
          (fun t => iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ P f a)) v -∗ Φ v) ⊢
        pwp (NSet.union S T) d J' ⊥ E hl(v(&takeV) v(&q)) Φ)
    (hP : ∀ f a, P f a ⊢ pwp S d J ⊥ E₀ hl(v(&f) v(&a)) (fun _ => iprop(True)))
    (hE₀ : NSet.Subset E₀ E) (hT : NSet.Subset T E) :
    iprop(R ∗ ∀ v, Q v) ⊢
      pwp (NSet.union S T) d J' (linked S d J T R) E hl(v(&runTaskV) v(&q)) Q := by
  iintro ⟨#HR, HQ⟩
  hl_rec
  hl_bind
  iapply htake
  isplitl []
  · iexact HR
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %x, %ht, Hwp⟩⟩)
  · subst hv
    hl_pures
    hl_value
    iapply HQ
  · subst hv ht
    hl_pure
    hl_pure
    hl_pure
    hl_pure
    iapply pwp_pure_reshape_coind trivial
    iapply linked_intro hT
    isplitr
    · iexact HR
    · iapply gwp_mask_mono hE₀
      iapply pwp_wand
      isplitl [Hwp]
      · iapply hP $$ Hwp
      · iintro %v -
        iapply HQ

section Impl

variable [LabelGS I B GF U] {r : I} {N : Name → Prop} {q : Val}

/-- **The implementation from a callable lock.** If, in every linking context with names
`T ⊇ T₀`, the lock's operations are callable over `cut r ∪ T` against the residual interface `J'`
at the masks that contain `T₀`, from `R₀`, then the calls of the queue `(#l, #c)` whose tasks are
against `J` are implemented with the names `T₀` and the handle `R₀`. `put` is
`put_spec_of_callable`; `runTask` takes a task (`take_spec_of_callable`) and hands its stored
specification, raised from the mask `cut r` to the mask of the call (`gwp_mask_mono`), back to the
linked family, reached by the last pure step (`linked_intro`). The handle `R` of the linking
context gives `R₀` (`CallSpec.Callable.mono`). -/
theorem queue_implements_of_callable {l c : Loc} {J J' : QIface I B GF} {T₀ : NSet (IName I)}
    {R₀ : QProp I B GF}
    (hL : ∀ T, NSet.Subset T₀ T →
      (lockCalls hl_val(#l) (queueContent r J c)).Callable (NSet.union (cut r) T)
        (dec LabelGS.interp) J' T₀ R₀) :
    (queueCalls r hl_val((#l, #c))).Implements (cut r) (dec LabelGS.interp) J T₀ R₀ J' := by
  intro T R hR hT hRR E e Q hE
  have hL' := (hL T hT).mono (NSet.Subset.refl T₀) hRR
  have hE₀ : NSet.Subset T₀ E := hT.trans hE
  rw [queueCalls_spec]
  iintro ⟨#HR, (⟨%f, %a, %h, Hwp, HQ⟩ | ⟨%h, HQ⟩)⟩
  · subst h
    iapply put_spec_of_callable (r := r) (J := J) hL' hE₀
    isplitl []
    · iexact HR
    isplitl [Hwp]
    · iexact Hwp
    · iexact HQ
  · obtain ⟨rfl, hrE⟩ := h
    iapply queueCallsOf.runTask_linked (P := taskWp r J)
      (take_spec_of_callable (r := r) (J := J) hL' hE₀) (fun _ _ => .rfl) hrE hE
    isplitr
    · iexact HR
    · iexact HQ

/-- **The implementation of the queue, stated once.** For every composable ambient interface `J`
that preserves fitting at `r` and every residual interface `J'`, the handle of the queue with
tasks against `J` implements the calls of the queue made by clients at the level `r` against
`J`, with the names of the lock invariant, in every larger linking context: each call satisfies
its specification over `cut r ∪ T` at the mask `E` of the call, which contains `T`, for all names
`T ⊇ nspace r N` and all persistent handles `R` that give the handle of the queue. It is
`queue_implements_of_callable` with the lock callable **by its handle** (`Lock.callable`),
at the components `l`, `c` of the queue (`CallSpec.Implements.exists_handle`,
`CallSpec.Implements.pure_handle`): the queue on its lock is one library. -/
theorem queue_implements {J J' : QIface I B GF} [J.FitsAt r] :
    (queueCalls r q).ImplementsAt r J N (isQueue r N q J) J' :=
  CallSpec.Implements.exists_handle fun _ => CallSpec.Implements.exists_handle fun _ =>
    CallSpec.Implements.pure_handle fun hq => hq ▸
      queue_implements_of_callable fun _ hT =>
        Lock.callable (hT.trans (NSet.subset_union_right _ _))

/-- **The implementation by interface**: `queue_implements_of_callable` with the lock in the
residual interface (`CallSpec.Callable.of_sub`), at all names and handles, in particular none
(`NSet.empty`, `True`). -/
theorem queue_implements_iface {l c : Loc} {J J' : QIface I B GF} {T₀ : NSet (IName I)}
    {R₀ : QProp I B GF} [Iface.Sub (lockIface hl_val(#l) (queueContent r J c)) J'] :
    (queueCalls r hl_val((#l, #c))).Implements (cut r) (dec LabelGS.interp) J T₀ R₀ J' :=
  queue_implements_of_callable fun _ _ => CallSpec.Callable.of_sub

end Impl

/-! ## One queue, linked alone -/

section Link

variable [LabelGS I B GF U] {r b : I} {N : Name → Prop} {q : Val}

/-- **Linking one queue.** A program at the level `r` against the interface of the queue, with
the handle of the queue whose tasks are against that interface, is a judgment at every level `b`
above `r`, against every composable interface and at every hypothesis (a closed program at `∅`
and `⊥`): `CallSpec.pwpAt_link` with `queue_implements`, in one step (the queue and its lock are
one library). -/
theorem queue_link (h : r < b) {J' : QIface I B GF} [J'.Composable]
    {X : Cfg I B GF → QProp I B GF} {e : Exp} {Φ : Val → QProp I B GF} :
    isQueue r N q (queueIface r q) ∗ pwpAt r (queueIface r q) ⊥ (cut r) e Φ ⊢
      pwpAt b J' X (cut b) e Φ :=
  CallSpec.pwpAt_link h queue_implements (union_cut_nspace_subset_cut h)

/-- **Linking by interface, in two stages.** A client at the level `r` against the interface of
the queue `(#l, #c)` is first linked with the queue in its own world, which needs no names and no
handle (`queue_implements_iface`, `CallSpec.pwp_link_implements_same_world`), into a client of
the lock's interface, and then with the lock (`Lock.implements`). -/
theorem queue_link_two (h : r < b) {l c : Loc} {e : Exp} {Φ : Val → QProp I B GF} :
    isLock r N hl_val(#l) (queueContent (B := B) (GF := GF) r (queueIface r hl_val((#l, #c))) c) ∗
        pwpAt r (queueIface r hl_val((#l, #c))) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  refine (sep_mono_right ?_).trans
    (CallSpec.pwpAt_link h Lock.implements (union_cut_nspace_subset_cut h))
  iintro H
  iapply CallSpec.pwp_link_implements_same_world (R := iprop(True)) (T := NSet.empty)
    (queue_implements_iface (r := r) (l := l) (c := c)) (fun _ h => h.elim) (fun _ h => h.elim)
  isplitr
  · ipureintro; trivial
  · iexact H

/-- A task of the queue runs at every level above `r` from its specification and the handle of
the queue, against every composable interface and at every hypothesis (`queue_link`). -/
theorem task_run (h : r < b) {J' : QIface I B GF} [J'.Composable] {X : Cfg I B GF → QProp I B GF}
    {f a : Val} :
    isQueue (B := B) (GF := GF) r N q (queueIface r q) ⊢ taskWp r (queueIface r q) f a -∗
      pwpAt b J' X (cut b) hl(v(&f) v(&a)) (fun _ => iprop(True)) := by
  iintro #Hq Hwp
  iapply queue_link h
  isplitr
  · iexact Hq
  · iexact Hwp

/-- Running a task of the queue is safe at every level above `r`, from the handle alone, against
every composable interface and at every hypothesis: the client rule `pwp_runTask`, linked. -/
theorem runTask_spec (h : r < b) {J' : QIface I B GF} [J'.Composable]
    {X : Cfg I B GF → QProp I B GF} :
    isQueue (B := B) (GF := GF) r N q (queueIface r q) ⊢
      pwpAt b J' X (cut b) hl(v(&runTaskV) v(&q)) (fun _ => iprop(True)) := by
  iintro #Hq
  iapply queue_link h
  isplitr
  · iexact Hq
  · iapply pwp_runTask (NSet.Subset.refl _)
    iintro %v
    itrivial

/-- The worker runs the tasks of the queue for ever at every level above `r`, against every
composable interface and at every hypothesis: it never returns (postcondition `False`) and is
never stuck. The worker as a client (`pwp_worker`), linked. -/
theorem worker_spec (h : r < b) {J' : QIface I B GF} [J'.Composable]
    {X : Cfg I B GF → QProp I B GF} :
    isQueue (B := B) (GF := GF) r N q (queueIface r q) ⊢
      pwpAt b J' X (cut b) hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iintro #Hq
  iapply queue_link h
  isplitr
  · iexact Hq
  · iapply pwp_worker (NSet.Subset.refl _)

/-- **Creating a queue with its worker, in a larger program**, at every level `b` above `r`, at
every mask `E`, against every interface `J₀` (the allocations of `init` are focused by the bind
rule) and at every coinduction hypothesis `X`. `init` allocates the lock (free) and the
cell (the empty list); then the lock invariant is allocated with tasks against the interface
`J q`, which may depend on the value `q` of the queue, known after the two allocations, and on
every component created before; then the worker is forked (`LockedQueue.init_spec_of_worker` at
the element predicates `taskRes r (J q)`). The premise receives the handle of the new queue and
gives the judgment of the forked worker, at the mask `cut b` and the hypothesis `X`, and the
postcondition. The fork is not in tail position (`fork (worker q); q`); `pwp_fork_hyp_reshape`
keeps the forked thread at `X`, where `pwp_bind` would put it at `⊥`. In the examples the
worker is client code (`pwp_worker`), linked with the implementations into a closed judgment
(`J₀ = ∅`, `X = ⊥`); at other `J₀` and `X`, a closed judgment is moved by `pwpAt_mono`. -/
theorem init_spec_of_worker {J : Val → QIface I B GF} [∀ q, (J q).FitsAt r] {J₀ : QIface I B GF}
    {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {Φ : Val → QProp I B GF}
    (h : r < b) (hN : NSet.Infinite N) :
    iprop(∀ q, isQueue (B := B) (GF := GF) r N q (J q) -∗
        pwpAt b J₀ X (cut b) hl(v(&workerV) v(&q)) (fun _ => iprop(True)) ∗ Φ q) ⊢
      pwpAt b J₀ X E hl(v(&initV) #()) Φ := by
  iintro H
  iapply LockedQueue.init_spec_of_worker (T := fun q => taskRes r (J q)) hN
    (nspace_subset_cut h)
  iintro %q #Hq
  ihave ⟨Hw, HΦ⟩ := H $$ %q Hq
  isplitl [Hw]
  · iright
    iexact Hw
  · iexact HΦ

end Link

/-! ## What a program needs from the queue: a kit

The proof of a program that creates a queue and uses it (`main` of
`Examples/ProgramLogic/Library/TaskQueueClient.lean`) uses the queue through three things: a persistent handle,
the creation of a queue with its worker, and the link of a client of the queue's interface. A
`QueueKit` is these three; a proof from a kit never unfolds the handle. The queue is a kit
(`queueKit`), and so is every other implementation of the same code with these three. -/

/-- What the proof of a program needs from an implementation of the queue's code, for clients at
the level `r` and closed programs at the level `b`: a persistent handle of a queue `q` whose tasks
are against the queue's own interface; the creation of a queue with its worker, whose judgment is
given from the handle (the shape of `init_spec_of_worker`); and the link of a client of the
queue's interface, given the handle. -/
structure QueueKit (I : Type) [Rank I] (B : Type) [UCMRA B] [HeapIn Loc (Option Val) B]
    (GF : Type → Type) [∀ X, UCMRA (GF X)] (U : Type → Type) [InvIn GF U] [LabelGS I B GF U]
    (r b : I) where
  /-- The handle of the queue `q`. -/
  handle : Val → QProp I B GF
  /-- The handle is persistent. -/
  persistent : ∀ q, Persistent (handle q)
  /-- `init` creates a queue and forks its worker, whose judgment is given from the handle. -/
  init : ∀ Φ : Val → QProp I B GF,
    iprop(∀ q, handle q -∗
        pwpAt b ∅ ⊥ (cut b) hl(v(&workerV) v(&q)) (fun _ => iprop(True)) ∗ Φ q) ⊢
      pwpAt b ∅ ⊥ (cut b) hl(v(&initV) #()) Φ
  /-- A client at the level `r` against the interface of `q` is linked, given the handle. -/
  link : ∀ q e (Φ : Val → QProp I B GF),
    handle q ∗ pwpAt r (queueIface r q) ⊥ (cut r) e Φ ⊢ pwpAt b ∅ ⊥ (cut b) e Φ

attribute [instance] QueueKit.persistent

section Kit

variable [LabelGS I B GF U] {r b : I} {N : Name → Prop}

/-- Creating a queue with its worker, linked: the worker is a client of the queue
(`pwp_worker`), linked by the kit. -/
theorem QueueKit.init_spec (K : QueueKit I B GF U r b) :
    ⊢ pwpAt b ∅ ⊥ (cut b) hl(v(&initV) #()) K.handle := by
  iapply K.init
  iintro %q #Hq
  isplitl []
  · iapply pwp_wand
    isplitl []
    · iapply K.link
      isplitr
      · iexact Hq
      · iapply pwp_worker (r := r) (q := q) (NSet.Subset.refl _)
    · iintro %v -
      itrivial
  · iexact Hq

/-- The kit of the queue, of rank `r`, in the namespace `N`, for closed programs at a level `b`
above `r`: its handle, `init_spec_of_worker` with tasks against the interface of the queue alone,
and `queue_link`. -/
def queueKit (h : r < b) (hN : NSet.Infinite N) : QueueKit I B GF U r b where
  handle q := isQueue r N q (queueIface r q)
  persistent _ := inferInstance
  init _ := init_spec_of_worker (J := queueIface r) h hN
  link _ _ _ := queue_link h

/-- Creating a queue with its worker, for one queue linked alone, at every level above `r`:
`QueueKit.init_spec` at the kit of the queue (`init_spec_of_worker` with tasks against the
interface of the queue, the worker linked alone). -/
theorem init_spec (h : r < b) (hN : NSet.Infinite N) :
    ⊢ pwpAt b ∅ ⊥ (cut b) hl(v(&initV) #())
      (fun q => isQueue (B := B) (GF := GF) r N q (queueIface r q)) :=
  (queueKit h hN).init_spec

end Kit

/-! ## The boundary: the handle does not fit at the rank of the queue -/

section Boundary

variable [LabelGS I B GF U] {r : I} {N : Name → Prop} {q : Val} {J : QIface I B GF} [J.FitsAt r]

/-- A resource that gives the handle of the queue and holds somewhere does not fit at the rank
`r` of the queue: it is not storable in the lock invariant, and a task is verified without it
(`LockedQueue.not_fits_of_entails_isQueue`). -/
theorem not_fits_of_entails_isQueue {P : QProp I B GF} (hP : P ⊢ isQueue r N q J)
    {w : World I B GF} (hw : P.holds w) : ¬Fits r P :=
  LockedQueue.not_fits_of_entails_isQueue hP hw

/-- The boundary: the handle of a queue (`q = (#l, #c)`, a nonempty namespace) does not fit at
the rank `r` of its invariant (it fits at `Rank.succ r`; `LockedQueue.not_fits_isQueue`). -/
theorem not_fits_isQueue {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits r (isQueue r N hl_val((#l, #c)) J) :=
  LockedQueue.not_fits_isQueue hN

end Boundary

end TaskQueue
end NoStepIndex

end

end
