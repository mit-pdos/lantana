import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Level
import NoStepIndex.Algebra.RegCam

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
interface (`Program/WeakestPre.lean`, in the form of levels of `Tower/Level.lean`). The queue's
operations are given as a call specification (`queueCalls r q`, a `CallSpec`), with two calls:

    put q (f, a)   at any mask,               from  W (cut r, f a, λ _, True),  returns `#()`
    runTask q      at a mask containing `cut r`,                                returns any value

Both are monotone in the mask, as a call specification is (`CallSpec.mask_mono`); `runTask`
runs a stored task, whose weakest precondition is at the mask `cut r`. Here `W` is the family
of weakest preconditions of the specification: in a client's proof it is the weakest
precondition against the client's *ambient* interface `J`, any composable interface that
contains the queue's interface `queueIface r q` (`Iface.Sub`, `Program/Compose.lean`). A task
handed to `put` is specified by

    taskWp r J f a  :=  pwpAt r J ⊥ (cut r) (f a) (λ _, True)

and that task may itself call `put` and `runTask`, and every other operation of `J` (those of
another queue, for instance), in any evaluation context. No handle of the queue appears in it,
and it fits at the rank `r` of the queue as soon as `J` preserves fitting at `r` (`fits_taskWp`,
by `fits_pwpAt`; the queue's call specification preserves fitting at every rank from `r` on,
`queueCalls_fitsAt_of_le`), so the lock invariant stores it as it is.

**Programs** (HeapLang; the queue is `q = (lock, cell)`, the cell holds a functional list, LIFO):

    acquire  := rec loop l := if xchg(l, #true) then loop l else #()           -- spin lock
    release  := λ l, l ← #false
    put      := λ q t, acquire (fst q); snd q ← injr (t, !(snd q)); release (fst q)
    take     := λ q, acquire (fst q);
                  match !(snd q) with
                  | injl _ => release (fst q); injl #()
                  | injr p => snd q ← snd p; release (fst q); injr (fst p)
    runTask  := λ q, match take q with injl _ => #() | injr t => (fst t) (snd t)
    worker   := rec loop q := runTask q; loop q
    init     := λ _, let q := (ref #false, ref (injl #())); fork (worker q); q

(`acquireV`, `releaseV`, `putV`, `takeV`, `runTaskV`, `workerV`, `initV`.)

**The lock invariant**, native, at the rank `r` of the queue (generic: any rank type `I`, any
`r`), in the namespace `N`, at the decoder of the development (`InvGS`), for an ambient interface
`J` that preserves fitting at `r`:

    taskRes r J t        := ∃ f a, ⌜t = (f, a)⌝ ∗ taskWp r J f a
    queueBody r J l c    := l ↦ #true ∨
                            (l ↦ #false ∗ ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes r J t)
    isQueue r N q J      := ∃ l c, ⌜q = (#l, #c)⌝ ∗ invP N (queueBody r J l c)

The interface of a queue mentions the queue's value, and the invariant of a queue mentions the
ambient interface, which may mention other components. So the invariant is allocated after the
two allocations of `init`, which give `q` with the raw resources (`queueRaw q`: the free lock and
the empty list), by a ghost update, for any ambient interface (`isQueue_alloc`); then `init` forks
the worker. The ambient interface may depend on `q` and on every component created before `init`
(`init_spec_of_worker`), not on those created after it: a program whose queue has tasks that call
a component created after the queue uses the static form of the queue (below; two queues whose
tasks call each other, `Examples/TaskQueueCompose.lean`).

**The implementation, stated once.** `queue_implements`: for every composable `J` that
preserves fitting at `r` and every residual interface `J'`, the handle `isQueue r N q J`
implements the calls of `queueCalls r q` made by clients at the level `r` against `J`, with the
names `nspace r N`, in every larger linking context (`CallSpec.ImplementsAt`). `put` is its
host-level specification `put_spec` (acquire, push the task with its weakest precondition,
release); `runTask` runs its code: `take` (`take_spec`), then the call `f a` of the task taken
out, which is the task's stored weakest precondition, raised from the mask `cut r` to the mask
of the call (`pwp_mask_mono`) and handed back to the linking theorem in tail position (the
linked family `linked`, `linked_intro`). The host-side code is closed: it is proved against the
empty interface and moved to `J'` (`pwp_of_empty`). The host-level specifications hold over
every domain and at every mask that contain the names of the lock invariant, since a call may
come at any mask and the domain of an implementation is `cut r ∪ T`. Linking one queue alone
(`queue_link`, `J := queueIface r q`, residual `∅`) is `CallSpec.pwpAt_link`: a client at the
level `r` is a closed program at every level above `r`; linking two queues whose tasks call each
other is `Examples/TaskQueueCompose.lean`.

| Lantana (step-indexed) | here |
|---|---|
| `isTask ℓ f a K`: a triple `taskAt`, under a later | `taskRes J t`: the task's `pwp`, as it is |
| `isTaskQueue ql γ ℓ` | `isQueue r N q J` (persistent, rank `Rank.succ r`) |
| `putTask_spec` (handle and `isTask`) | the call `put` of `queueCalls`; `put_spec` at the host |
| `runTask_spec` | the call `runTask` of `queueCalls`; `runTask_spec` at the host |
| `worker_spec`, `init_spec` (Löb induction) | `pwp_worker`, `worker_spec`, `init_spec` |
| a task holds `isTaskQueue` (under a later) | a task is verified against the interface, no handle |

## What is shown

* The interface: `queueCalls`, its fitting (`queueCalls_fitsAt_of_le`, the instance
  `queueCalls_fitsAt`), its rules for clients against any ambient interface that contains it,
  over any domain (`pwp_put`, `pwp_runTask`, at any coinduction hypothesis, which may hold the
  task handed to `put`), the worker as a client (`pwp_worker`, by coinduction), and
  `fits_taskWp`. Linking with the queue's implementation (`queue_implements`) is for clients at
  the queue's rank `r`.
* Creation: `isQueue_alloc` (the invariant, from the raw resources `queueRaw`, for any ambient
  interface).
* The implementation over any domain and at any mask that contain the names of the invariant:
  `acquire_spec` (by `pwp_pcoind`), `release_spec`, `put_spec`, `take_spec`; and
  `queue_implements`.
* `init` in a larger program, at every level above `r`: `init_spec_of_worker` (the invariant at
  an ambient interface that may depend on the new queue, the fork of the worker, whose judgment
  the premise gives from the handle of the queue).
* One queue, at every level above `r`: `queue_link`, `runTask_spec` (the client rule
  `pwp_runTask`, linked), `worker_spec` (`pwp_worker`, linked; postcondition `False`: it never
  returns) and `init_spec` (`init_spec_of_worker` with the worker linked alone).
* The boundary: `not_fits_isQueue` (the handle of a queue `(#l, #c)` in a nonempty namespace does
  not fit at `r`) and `not_fits_of_entails_isQueue`: no satisfiable resource that gives the
  handle fits at `r`.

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
(`queue_link` applied to the rest of the program, in `main_spec`).

## The static form

`Examples/TaskQueueStatic.lean` gives the queue as a static library: one interface, fixed before
the program runs, in which creation (`init`) is a call that returns a persistent token `tok γ q`,
and the calls of a queue are given its token; one master invariant (an invariant family) holds
the handles `isQueue` of all registered queues. A program that creates queues and uses them is
then one proof, linked once (`Examples/TaskQueueStaticClient.lean`). The ghost slot `RegCam Val`
of `QBase` is the registry of those tokens; it is unused in this file. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-! ## Programs -/

/-- The spin lock's acquire: exchange `#true` in until `#false` comes out. -/
def acquireV : Val := hl_val(rec loop l := if xchg(l, #true) then loop l else #())

/-- The spin lock's release. -/
def releaseV : Val := hl_val(λ l, l ← #false)

/-- Put the task `t` into the queue `q = (lock, cell)`: push it on the list in the cell. -/
def putV : Val :=
  hl_val(λ q t, v(&acquireV) (fst(q)); snd(q) ← injr((t, !snd(q))); v(&releaseV) (fst(q)))

/-- Take a task out of the queue: `injl #()` if it is empty, `injr t` for its first task `t`. -/
def takeV : Val :=
  hl_val(λ q, v(&acquireV) (fst(q));
    match !snd(q) with
    | injl(_) => v(&releaseV) (fst(q)); injl(#())
    | injr(p) => snd(q) ← snd(p); v(&releaseV) (fst(q)); injr(fst(p)))

/-- Run one task of the queue, if there is one: a task `t = (f, a)` is run as `f a`. -/
def runTaskV : Val :=
  hl_val(λ q, match v(&takeV) q with
    | injl(_) => #()
    | injr(t) => (fst(t)) (snd(t)))

/-- The worker: run the tasks of the queue, for ever. -/
def workerV : Val := hl_val(rec loop q := v(&runTaskV) q; loop q)

/-- Create a queue (an unlocked lock and an empty list) and fork a worker on it. -/
def initV : Val :=
  hl_val(λ _, let q := (ref(#false), ref(injl(#()))); fork(v(&workerV) q); q)

/-- The value of a list of tasks: `injl #()` for the empty list, `injr (t, ts)` for `t :: ts`. -/
def listVal : List Val → Val
  | [] => hl_val(injl(#()))
  | t :: ts => hl_val(injr((&t, &(listVal ts))))

/-- The value of the empty list. -/
theorem listVal_nil : listVal [] = hl_val(injl(#())) := rfl

/-- The value of a nonempty list. -/
theorem listVal_cons (t : Val) (ts : List Val) :
    listVal (t :: ts) = hl_val(injr((&t, &(listVal ts)))) := rfl

/-! ## The setting -/

/-- The base algebra: the heap, and the registry of instances whose data are values
(`RegCam Val`, the tokens of `Examples/TaskQueueStatic.lean`; unused in this file). -/
abbrev QBase : Type := HeapCam Loc (Option Val) × RegCam Val

/-- The propositions: the tower at the rank type `I` over the heap, with the application labels
`U` (any: the invariants of this file are native). -/
abbrev QProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I QBase U

variable {I : Type} [Rank I] {U : Type → Type}

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → QProp I U)

/-- An interface of the programs of this file: the operations of the components that a client
uses without implementing them. -/
abbrev QIface (I : Type) [Rank I] (U : Type → Type) : Type :=
  Iface (QProp I U) (IName I) Exp Val

/-! ## The call specification of the queue -/

/-- The call specification of the queue `q`, for clients over the cut at `r`: `put q (f, a)`, at
any mask, takes the weakest precondition of the task `f a` at the mask `cut r`, in the family
`W`, and returns `#()`; `runTask q`, at a mask that contains `cut r`, returns any value. -/
def queueCalls (r : I) (q : Val) : CallSpec (QProp I U) (IName I) Exp Val where
  spec W E e Q := iprop(
    (∃ f a : Val, ⌜e = hl(v(&putV) v(&q) v((&f, &a)))⌝ ∗
      W (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∗ Q hl_val(#())) ∨
    (⌜e = hl(v(&runTaskV) v(&q)) ∧ NSet.Subset (cut r) E⌝ ∗ ∀ v, Q v))
  mono := by
    intro W W' h E e Q
    exact or_mono (exists_mono fun f => exists_mono fun a =>
      sep_mono_right (sep_mono_left (h _))) .rfl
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

/-- The call specification of the queue, unfolded. -/
theorem queueCalls_spec {r : I} {q : Val} {W : Cfg I U → QProp I U} {E : NSet (IName I)}
    {e : Exp} {Q : Val → QProp I U} :
    (queueCalls r q).spec W E e Q = iprop(
      (∃ f a : Val, ⌜e = hl(v(&putV) v(&q) v((&f, &a)))⌝ ∗
        W (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∗ Q hl_val(#())) ∨
      (⌜e = hl(v(&runTaskV) v(&q)) ∧ NSet.Subset (cut r) E⌝ ∗ ∀ v, Q v)) :=
  rfl

/-- The interface of the queue `q`: its calls, in any evaluation context. -/
abbrev queueIface (r : I) (q : Val) : QIface I U :=
  (queueCalls r q).iface

/-- The call specification of the queue `q` of rank `r` preserves fitting at every rank `b` from
`r` on: the weakest precondition of a task handed to `put` is at the mask `cut r`, which is
below `b`. -/
theorem queueCalls_fitsAt_of_le {r b : I} {q : Val} (h : r ≤ b) :
    (queueCalls (U := U) r q).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [queueCalls_spec]
  exact (Fits.exists fun _ => Fits.exists fun _ => (fits_pure _ _).sep
    ((hX _ ⟨cut_mono h, fun _ => fits_true b⟩).sep (hQ _))).or
    ((fits_pure _ _).sep (Fits.forall fun v => hQ v))

/-- The call specification of the queue preserves fitting at its rank `r`. So does its interface,
and every union of such interfaces, by instance search (`Iface.FitsAt.callSpec_iface`,
`Iface.FitsAt.union`). -/
instance queueCalls_fitsAt {r : I} {q : Val} : (queueCalls (U := U) r q).FitsAt r :=
  queueCalls_fitsAt_of_le Rank.le_rfl

/-- The call specification of the queue frames persistent propositions (`CallSpec.PersFrame`):
the weakest precondition of the task handed to `put` receives the proposition. So a client lemma
against the interface of the queue `q` carries over to a static interface of a family of queues,
given the token of `q` (`CallSpec.pwp_of_instance`, `Examples/TaskQueueBridge.lean`). -/
instance persFrame_queueCalls {r : I} {q : Val} : (queueCalls (U := U) r q).PersFrame := by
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
    (queueIface (U := U) r q₁).FitsAt r ∧ (queueIface (U := U) r q₁ ∪ queueIface r q₂).FitsAt r :=
  ⟨inferInstance, inferInstance⟩

section Task

variable [InvGS I QBase U] {r : I} {J : QIface I U}

variable (r) in
/-- The specification of a task `(f, a)` against the ambient interface `J`: the judgment of `f a`
at the level `r`, at the mask `cut r`, against `J`. -/
abbrev taskWp (J : QIface I U) (f a : Val) : QProp I U :=
  pwpAt r J ⊥ (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))

/-- The specification of a task against an ambient interface that preserves fitting at the rank
`r` of the queue fits at `r`: it can be stored in the lock invariant, although the task may call
`put` and `runTask`, whose implementations open that invariant. -/
theorem fits_taskWp [J.FitsAt r] (f a : Val) : Fits r (taskWp r J f a) :=
  fits_pwpAt (fun σ => fits_heapInterp r (heapOf σ)) (fun _ => fits_true r)
    (NSet.Subset.refl _) (fun _ => fits_true r)

end Task

section Client

variable {r : I} {q : Val} {S : NSet (IName I)} {d : Label I QBase U → QProp I U}
  {J : QIface I U}

/-- The rule of `put` for the clients of the queue, over any domain, against an ambient
interface that contains the interface of the queue, at any mask and any coinduction hypothesis
`X`: the task is handed over with its weakest precondition at the mask `cut r`, which may be in
`X`. -/
theorem pwp_put [Iface.Sub (queueIface r q) J] {X : Cfg I U → QProp I U} {E : NSet (IName I)}
    {f a : Val} {Φ : Val → QProp I U} :
    iprop(X (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∨
        pwp S d J X (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))) ∗ Φ hl_val(#()) ⊢
      pwp S d J X E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueCalls r q))
  rw [queueCalls_spec]
  iintro ⟨Hwp, HΦ⟩
  ileft
  iexists f, a
  isplitr
  · ipureintro; rfl
  isplitl [Hwp]
  · iexact Hwp
  · iexact HΦ

/-- The rule of `runTask` for the clients of the queue, over any domain, against an ambient
interface that contains the interface of the queue, at a mask that contains `cut r` and any
coinduction hypothesis. -/
theorem pwp_runTask [Iface.Sub (queueIface r q) J] {X : Cfg I U → QProp I U}
    {E : NSet (IName I)} {Φ : Val → QProp I U} (hE : NSet.Subset (cut r) E) :
    iprop(∀ v, Φ v) ⊢ pwp S d J X E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueCalls r q))
  rw [queueCalls_spec]
  iintro HΦ
  iright
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  · iexact HΦ

variable (q) in
/-- The coinduction hypothesis of the worker as a client: its call at the mask `E`. -/
abbrev workerHyp (E : NSet (IName I)) : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (E, hl(v(&workerV) v(&q)), fun _ => iprop(False))⌝)

/-- One round of the worker as a client: the call `runTask`, then the call of the worker again,
into the coinduction hypothesis. -/
theorem workerHyp_pwp [J.Composable] [Iface.Sub (queueIface r q) J] {E : NSet (IName I)}
    (hE : NSet.Subset (cut r) E) (a : Cfg I U) :
    workerHyp q E a ⊢ pwp S d J (workerHyp q E) a.1 a.2.1 a.2.2 := by
  iintro %ha
  subst ha
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply pwp_runTask hE
    iintro %v
    itrivial
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  ipureintro; rfl

/-- The worker is a client of the queue: against an ambient interface that contains the
interface of the queue, at a mask that contains `cut r`, it calls `runTask` for ever (by the
coinduction of `pwp`) and never returns (postcondition `False`). -/
theorem pwp_worker [J.Composable] [Iface.Sub (queueIface r q) J] {E : NSet (IName I)}
    (hE : NSet.Subset (cut r) E) :
    ⊢ pwp S d J ⊥ E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iapply pwp_pcoind (workerHyp_pwp (S := S) (d := d) (J := J) (r := r) (q := q) hE)
  ipureintro; rfl

end Client

/-! ## The lock invariant -/

section Inv

variable [InvGS I QBase U] (r : I)

/-- The resource of a queued task `t` against the ambient interface `J`: `t = (f, a)` with the
specification of the task. -/
abbrev taskRes (J : QIface I U) (t : Val) : QProp I U :=
  iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ taskWp r J f a)

/-- The content of the queue while the lock is free: the cell `c` holds a list of tasks, each with
its specification against `J`. -/
abbrev queueContent (J : QIface I U) (c : Loc) : QProp I U :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes r J t)

/-- The body of the lock invariant of a queue with the lock `l` and the cell `c`, whose tasks are
specified against `J`: the lock is taken, or it is free and the queue's content is in the
invariant. -/
def queueBody (J : QIface I U) (l c : Loc) : QProp I U :=
  iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent r J c))

/-- The resource of a queued task fits at the rank of the queue (`fits_taskWp`). -/
theorem fits_taskRes (J : QIface I U) [J.FitsAt r] (t : Val) : Fits r (taskRes r J t) :=
  Fits.exists fun _ => Fits.exists fun _ => (fits_pure _ _).sep (fits_taskWp _ _)

/-- The body of the lock invariant fits at the rank of the queue. -/
theorem fits_queueBody (J : QIface I U) [J.FitsAt r] (l c : Loc) :
    Fits r (queueBody r J l c) :=
  (fits_pointsTo r l _).or ((fits_pointsTo r l _).sep (Fits.exists fun _ =>
    (fits_pointsTo r c _).sep (Fits.bigSepL fun _ t => fits_taskRes r J t)))

/-- The rank of the body of the lock invariant is the rank `r` of the queue, for an ambient
interface that preserves fitting at `r`. -/
instance hasRank_queueBody (J : QIface I U) [J.FitsAt r] (l c : Loc) :
    HasRank (queueBody r J l c) r :=
  ⟨fits_queueBody r J l c⟩

/-- The queue `q` with tasks against the ambient interface `J`: a lock `l` and a cell `c`, with
the lock invariant at the rank `r`, in the namespace `N`. Persistent, of rank `Rank.succ r`. -/
abbrev isQueue (N : Name → Prop) (q : Val) (J : QIface I U) [J.FitsAt r] : QProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ invP N (queueBody r J l c))

/-- The handle of a queue has the rank `Rank.succ r`. -/
example (N : Name → Prop) (q : Val) (J : QIface I U) [J.FitsAt r] :
    HasRank (isQueue r N q J) (Rank.succ r) := inferInstance

end Inv

/-- The raw resources of a new queue `q = (#l, #c)`: the free lock `l` and the cell `c` with the
empty list, with no invariant yet (what the two allocations of `init` give). -/
abbrev queueRaw (q : Val) : QProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ l ↦ hl_val(#false) ∗ c ↦ listVal [])

section Acc

variable {S : NSet (IName I)} [InvGS I QBase U] {r : I} {N : Name → Prop} {J : QIface I U}
  [J.FitsAt r] {l c : Loc}

/-- Allocation of the lock invariant, over any domain that contains its names, at the decoder of
the development. -/
theorem queueInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {E : NSet (IName I)} :
    iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent r J c)) ⊢
      fupd S (dec InvGS.interp) E E (invP N (queueBody r J l c)) :=
  invP_alloc (P := queueBody r J l c) hN hNS

/-- The accessor of the lock invariant at a mask `E` that contains its names: opening yields the
body, with no later. -/
theorem queueInv_acc {E : NSet (IName I)} (hNS : NSet.Subset (nspace r N) S)
    (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBody r J l c) ⊢ fupd S (dec InvGS.interp) E (NSet.diff E (nspace r N))
      iprop((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent r J c)) ∗
        ((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent r J c)) -∗
          fupd S (dec InvGS.interp) (NSet.diff E (nspace r N)) E emp)) :=
  invP_acc (P := queueBody r J l c) hNS hNE

/-- The ghost allocation of a queue: the raw resources of `q` give the handle of the queue with
tasks against any ambient interface `J` that preserves fitting at `r`, over any domain that
contains the names of the lock invariant. -/
theorem isQueue_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {E : NSet (IName I)} {q : Val} :
    queueRaw q ⊢ fupd S (dec InvGS.interp) E E (isQueue r N q J) := by
  iintro ⟨%l, %c, %hq, Hl, Hc⟩
  imod queueInv_alloc (r := r) (J := J) (l := l) (c := c) hN hNS $$ [Hl Hc] with #Hinv
  · iright
    isplitl [Hl]
    · iexact Hl
    · iexists []
      isplitl [Hc]
      · iexact Hc
      · iempintro
  imodintro
  iexists l, c
  isplitr
  · ipureintro; exact hq
  · iexact Hinv

end Acc

/-! ## The implementation: the lock, `put` and `take`

Over any domain `S` and at any mask `E` that contain the names of the lock invariant, at the
decoder of the development, against the empty interface. -/

section Ops

variable {S E : NSet (IName I)} [InvGS I QBase U] {r : I} {N : Name → Prop} {J : QIface I U}
  [J.FitsAt r] {l c : Loc} {q : Val}

variable (E r N J l c) in
/-- The coinduction hypothesis of `acquire`: its call at the mask `E`, with the handle of the
lock invariant. -/
abbrev acquireHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (E, hl(v(&acquireV) #l),
    fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent r J c))⌝ ∗
    invP N (queueBody r J l c))

/-- One round of `acquire`: exchange `#true` into the lock; with `#true` out, call `acquire`
again (the hypothesis, after the step of the `if`); with `#false` out, the content is taken. -/
theorem acquireHyp_pwp (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    (a : Cfg I U) :
    acquireHyp E r N J l c a ⊢
      pwp S (dec InvGS.interp) ∅ (acquireHyp E r N J l c) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hinv⟩
  subst ha
  hl_rec
  hl_bind
  imod queueInv_acc hNS hNE $$ Hinv with ⟨(Hl | ⟨Hl, Hcont⟩), Hclose⟩
  · iapply pwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · iapply pwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pures
    hl_value
    isplitr
    · ipureintro; rfl
    · iexact Hcont

/-- `acquire` spins until the lock is free and then holds the content of the queue
(parameterized coinduction, at its call). -/
theorem acquire_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBody r J l c) ⊢ pwp S (dec InvGS.interp) ∅ ⊥ E hl(v(&acquireV) #l)
      (fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent r J c)) := by
  iintro #Hinv
  iapply pwp_pcoind (acquireHyp_pwp (J := J) hNS hNE)
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- `release` puts the content of the queue back and frees the lock. -/
theorem release_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBody r J l c) ⊢ queueContent r J c -∗
      pwp S (dec InvGS.interp) ∅ ⊥ E hl(v(&releaseV) #l) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hinv Hcont
  hl_rec
  imod queueInv_acc hNS hNE $$ Hinv with ⟨(Hl | ⟨Hl, -⟩), Hclose⟩
  · iapply pwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl Hcont]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact Hcont
    imodintro
    ipureintro; rfl
  · iapply pwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl Hcont]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact Hcont
    imodintro
    ipureintro; rfl

/-- `put` at the host, from the handle of the queue and the specification of the task: acquire,
push the task with its specification, release. -/
theorem put_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    {f a : Val} :
    isQueue r N q J ⊢ taskWp r J f a -∗ pwp S (dec InvGS.interp) ∅ ⊥ E
      hl(v(&putV) v(&q) v((&f, &a))) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩ HP
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply acquire_spec (J := J) hNS hNE
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply pwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply release_spec (J := J) hNS hNE $$ Hinv
  iexists hl_val((&f, &a)) :: ts
  isplitl [Hc]
  · rw [listVal_cons]
    iexact Hc
  isplitl [HP]
  · iexists f, a
    isplitr
    · ipureintro; rfl
    · iexact HP
  · iexact Hts

variable (r J) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its
specification. -/
abbrev takePost (v : Val) : QProp I U :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ taskRes r J t)

/-- `take`: acquire, pop the first task if there is one, release. -/
theorem take_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    isQueue r N q J ⊢ pwp S (dec InvGS.interp) ∅ ⊥ E hl(v(&takeV) v(&q)) (takePost r J) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply acquire_spec (J := J) hNS hNE
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    hl_bind
    iapply pwp_wand
    isplitl [Hc Hts]
    · iapply release_spec (J := J) hNS hNE $$ Hinv
      iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      ileft
      ipureintro; rfl
  · rw [listVal_cons]
    icases Hts with ⟨Ht, Hts⟩
    hl_pures
    hl_bind
    iapply pwp_store $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply pwp_wand
    isplitl [Hc Hts]
    · iapply release_spec (J := J) hNS hNE $$ Hinv
      iexists ts
      isplitl [Hc]
      · iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      iright
      iexists t
      isplitr
      · ipureintro; rfl
      · iexact Ht

end Ops

/-! ## The implementation of the calls -/

section Impl

variable [InvGS I QBase U] {r : I} {N : Name → Prop} {q : Val}

/-- **The implementation of the queue, stated once.** For every composable ambient interface `J`
that preserves fitting at `r` and every residual interface `J'`, the handle of the queue with
tasks against `J` implements the calls of the queue made by clients at the level `r` against
`J`, with the names of the lock invariant, in every larger linking context: each call satisfies
its specification over `cut r ∪ T` at the mask `E` of the call, which contains `T`, for all names
`T ⊇ nspace r N` and all persistent handles `R` that give the handle of the queue. `put` is
`put_spec`. `runTask` runs its code: `take`, and then the call of the task taken out, whose
stored specification, at the mask `cut r`, is raised to the mask `E` of the call
(`pwp_mask_mono`) and handed back to the linking theorem in tail position (the linked family
`linked`, reached by the last pure step, `linked_intro`). The code is closed: it is proved
against the empty interface (`pwp_of_empty`). -/
theorem queue_implements {J J' : QIface I U} [J.Composable] [J.FitsAt r] :
    (queueCalls r q).ImplementsAt r J N (isQueue r N q J) J' := by
  intro T R hR hT hRR E e Q hE
  refine Entails.trans ?_ pwp_of_empty
  have hNS : NSet.Subset (nspace r N) (NSet.union (cut r) T) :=
    hT.trans (NSet.subset_union_right _ _)
  have hNE : NSet.Subset (nspace r N) E := hT.trans hE
  have hRq : R ⊢ iprop(R ∗ isQueue r N q J) := persistent_entails_left hRR
  rw [queueCalls_spec]
  refine (sep_mono_left hRq).trans ?_
  iintro ⟨⟨#HR, #Hq⟩, (⟨%f, %a, %h, Hwp, HQ⟩ | ⟨%h, HQ⟩)⟩
  · subst h
    iapply pwp_wand
    isplitl [Hwp]
    · iapply put_spec hNS hNE $$ Hq Hwp
    · iintro %v %hv
      subst hv
      iexact HQ
  · obtain ⟨rfl, hrE⟩ := h
    hl_rec
    hl_bind
    iapply pwp_wand
    isplitl []
    · iapply take_spec hNS hNE
      iexact Hq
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
      iapply linked_intro hE
      isplitr
      · iexact HR
      · iapply pwp_mask_mono hrE
        iapply pwp_wand
        isplitl [Hwp]
        · iexact Hwp
        · iintro %v -
          iapply HQ

end Impl

/-! ## One queue, linked alone -/

section Link

variable [InvGS I QBase U] {r b : I} {N : Name → Prop} {q : Val}

/-- **Linking one queue.** A program at the level `r` against the interface of the queue, with
the handle of the queue whose tasks are against that interface, is a closed program at every
level `b` above `r`: `CallSpec.pwpAt_link` with `queue_implements`. -/
theorem queue_link (h : r < b) {e : Exp} {Φ : Val → QProp I U} :
    isQueue r N q (queueIface r q) ∗ pwpAt r (queueIface r q) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  CallSpec.pwpAt_link h queue_implements (union_cut_nspace_subset_cut h)

/-- A task of the queue runs at every level above `r` from its specification and the handle of
the queue. -/
theorem task_run (h : r < b) {f a : Val} :
    isQueue (U := U) r N q (queueIface r q) ⊢ taskWp r (queueIface r q) f a -∗
      pwpAt b ∅ ⊥ (cut b) hl(v(&f) v(&a)) (fun _ => iprop(True)) := by
  iintro #Hq Hwp
  iapply queue_link h
  isplitr
  · iexact Hq
  · iexact Hwp

/-- Running a task of the queue is safe at every level above `r`, from the handle alone: the
client rule `pwp_runTask`, linked. -/
theorem runTask_spec (h : r < b) :
    isQueue (U := U) r N q (queueIface r q) ⊢
      pwpAt b ∅ ⊥ (cut b) hl(v(&runTaskV) v(&q)) (fun _ => iprop(True)) := by
  iintro #Hq
  iapply queue_link h
  isplitr
  · iexact Hq
  · iapply pwp_runTask (NSet.Subset.refl _)
    iintro %v
    itrivial

/-- The worker runs the tasks of the queue for ever at every level above `r`: it never returns
(postcondition `False`) and is never stuck. The worker as a client (`pwp_worker`), linked. -/
theorem worker_spec (h : r < b) :
    isQueue (U := U) r N q (queueIface r q) ⊢
      pwpAt b ∅ ⊥ (cut b) hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iintro #Hq
  iapply queue_link h
  isplitr
  · iexact Hq
  · iapply pwp_worker (NSet.Subset.refl _)

/-- **Creating a queue with its worker, in a larger program**, at every level `b` above `r`, at
every mask `E`, against every composable interface `J₀` (the allocations of `init` are focused by
the bind rule) and at every coinduction hypothesis `X`. `init` allocates the lock (free) and the
cell (the empty list); then the lock invariant is allocated with tasks against the interface
`J q`, which may depend on the value `q` of the queue, known after the two allocations, and on
every component created before (`isQueue_alloc`); then the worker is forked. The premise receives
the handle of the new queue and gives the judgment of the forked worker, at the mask `cut b` and
the hypothesis `X`, and the postcondition. The fork is not in tail position
(`fork (worker q); q`); `pwp_fork_hyp_reshape` keeps the forked thread at `X`, where the bind rule
would put it at `⊥`. In the examples the worker is client code (`pwp_worker`), linked with the
implementations into a closed judgment (`J₀ = ∅`, `X = ⊥`); at other `J₀` and `X`, a closed
judgment is moved by `pwpAt_mono`. -/
theorem init_spec_of_worker {J : Val → QIface I U} [∀ q, (J q).FitsAt r] {J₀ : QIface I U}
    [J₀.Composable] {X : Cfg I U → QProp I U} {E : NSet (IName I)} {Φ : Val → QProp I U}
    (h : r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    iprop(∀ q, isQueue (U := U) r N q (J q) -∗
        pwpAt b J₀ X (cut b) hl(v(&workerV) v(&q)) (fun _ => iprop(True)) ∗ Φ q) ⊢
      pwpAt b J₀ X E hl(v(&initV) #()) Φ := by
  have hNS : NSet.Subset (nspace r N) (cut b) := nspace_subset_cut h
  iintro H
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_bind
  iapply pwp_alloc
  iintro %l Hl
  hl_pures
  imod isQueue_alloc (q := hl_val((#l, #c))) (J := J hl_val((#l, #c))) hN hNS
    $$ [Hl Hc] with #Hq
  · iexists l, c
    isplitr
    · ipureintro; rfl
    isplitl [Hl]
    · iexact Hl
    · rw [listVal_nil]
      iexact Hc
  ihave ⟨Hw, HΦ⟩ := H $$ %hl_val((#l, #c)) Hq
  iapply pwp_fork_hyp_reshape $$ [Hw]
  · iright
    iexact Hw
  · hl_pures
    hl_value
    iexact HΦ

/-- Creating a queue with its worker, for one queue linked alone, at every level above `r`:
`init_spec_of_worker` with tasks against the interface of the queue, the worker linked alone
(`worker_spec`). -/
theorem init_spec (h : r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    ⊢ pwpAt b ∅ ⊥ (cut b) hl(v(&initV) #())
      (fun q => isQueue (U := U) r N q (queueIface r q)) := by
  iapply init_spec_of_worker (J := queueIface r) h hN
  iintro %q #Hq
  isplitl []
  · iapply pwp_wand
    isplitl []
    · iapply worker_spec h
      iexact Hq
    · iintro %v H
      iexfalso
      iexact H
  · iexact Hq

end Link

/-! ## The boundary: the handle does not fit at the rank of the queue -/

section Boundary

variable [InvGS I QBase U] {r : I} {N : Name → Prop} {q : Val} {J : QIface I U} [J.FitsAt r]

/-- The handle of a queue owns a tag of a name of rank `r`. -/
theorem isQueue_entails_tag :
    isQueue r N q J ⊢ ∃ (k : IName I) (c : Label I QBase U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro ⟨%l, %c, -, Hinv⟩
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- A resource that gives the handle of the queue and holds somewhere does not fit at the rank
`r` of the queue: it is not storable in the lock invariant, and a task is verified without
it. -/
theorem not_fits_of_entails_isQueue {P : QProp I U} (hP : P ⊢ isQueue r N q J)
    {w : World I QBase U} (hw : P.holds w) : ¬Fits r P :=
  not_fits_of_entails_exists_tag (hP.trans isQueue_entails_tag) hw

/-- The handle of a queue holds at the point world of its tag, for a name `i ∈ N`. -/
theorem isQueue_holds_cell {l c : Loc} {i : Name} (hi : N i) :
    (isQueue r N hl_val((#l, #c)) J).holds
      (World.cell r i (Cell.tag (.inl (repr r (queueBody r J l c))))) := by
  refine (?_ : invP N (queueBody r J l c) ⊢ isQueue r N hl_val((#l, #c)) J)
    _ (invP_holds_cell hi)
  iintro #H
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact H

/-- The boundary: the handle of a queue (`q = (#l, #c)`, a nonempty namespace) does not fit at
the rank `r` of its invariant (it fits at `Rank.succ r`). -/
theorem not_fits_isQueue {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits r (isQueue r N hl_val((#l, #c)) J) :=
  let ⟨_, hi⟩ := hN
  not_fits_of_entails_isQueue .rfl (isQueue_holds_cell hi)

end Boundary

end TaskQueue
end NoStepIndex

end
