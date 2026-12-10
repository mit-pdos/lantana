import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Adequacy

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
*below* the queue, over the cut at `r`, by the weakest precondition against the interface of the
queue (`Program/WeakestPre.lean`). The interface is given as a call specification
(`queueCalls r q`, a `CallSpec`), with two calls:

    put q (f, a)   at any mask,               from  W (cut r, f a, λ _, True),  returns `#()`
    runTask q      at a mask containing `cut r`,                                returns any value

Both are monotone in the mask, as a call specification is (`CallSpec.mask_mono`); `runTask`
runs a stored task, whose weakest precondition is at the mask `cut r`. Here `W` is the family
of weakest preconditions of the specification: in a client's proof it is the weakest
precondition against this very interface, so a task handed to `put` is specified by

    taskWp q f a  :=  pwp (cut r) (dec D) (queueIface r q) ⊥ (cut r) (f a) (λ _, True)

and that task may itself call `put` and `runTask`, in any evaluation context. No handle of the
queue appears in it, and it fits at the rank `r` of the queue (`fits_taskWp`, by `fits_pwp_bot`:
the interface preserves fitting), so the lock invariant stores it as it is.

**Programs** (HeapLang; the queue is `q = (lock, cell)`, the cell holds a functional list, LIFO):

    acquire := rec loop l := if xchg(l, #true) then loop l else #()            -- spin lock
    release := λ l, l ← #false
    put     := λ q t, acquire (fst q); snd q ← injr (t, !(snd q)); release (fst q)
    take    := λ q, acquire (fst q);
                 match !(snd q) with
                 | injl _ => release (fst q); injl #()
                 | injr p => snd q ← snd p; release (fst q); injr (fst p)
    runTask := λ q, match take q with injl _ => #() | injr t => (fst t) (snd t)
    worker  := rec loop q := runTask q; loop q
    init    := λ _, let q := (ref #false, ref (injl #())); fork (worker q); q

(`acquireV`, `releaseV`, `putV`, `takeV`, `runTaskV`, `workerV`, `initV`.)

**The lock invariant**, native, at the rank `r` of the queue (generic: any rank type `I`, any
`r`), in the namespace `N`, at any stratified interpretation `D` of the application labels:

    taskRes q t        := ∃ f a, ⌜t = (f, a)⌝ ∗ taskWp q f a
    queueBody l c q    := l ↦ #true ∨
                          (l ↦ #false ∗ ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes q t)
    isQueue N q        := ∃ l c, ⌜q = (#l, #c)⌝ ∗ invP N (queueBody l c q)

The body depends on the value `q`, known after the two cells are allocated and before the
invariant is.

**Linking.** The implementation runs over the *host* domain `hostDom r N = cut r ∪ nspace r N`,
against the empty interface, with the handle `isQueue N q`. `queue_link`:

    isQueue N q ∗ pwp (cut r) (dec D) (queueIface r q) ⊥ (cut r) e Φ
      ⊢ pwp (hostDom r N) (dec D) ∅ ⊥ (hostDom r N) e Φ

by `CallSpec.pwp_link_call`, whose obligation is that each call satisfies its specification
(`queue_hcall`): `put` by its host-level specification `put_spec` (acquire, push the task with
its weakest precondition, release), and `runTask` by running its code: `take` (`take_spec`),
then the call `f a` of the task taken out, which is the task's stored weakest precondition,
raised from the mask `cut r` to the mask of the call (`pwp_mask_mono`), and is handed back to the
linking theorem (the coinduction hypothesis `linked`). The evaluation context of the client's
call does not appear in the obligation. The host-level specifications hold at every mask that
contains the names of the lock invariant, since a call may come at any mask.

| Lantana (step-indexed) | here |
|---|---|
| `isTask ℓ f a K`: a triple `taskAt`, under a later | `taskRes q t`: the task's `pwp`, as it is |
| `isTaskQueue ql γ ℓ` | `isQueue D r N q` (persistent, rank `Rank.succ r`) |
| `putTask_spec` (handle and `isTask`) | the call `put` of `queueCalls`; `put_spec` at the host |
| `runTask_spec` | the call `runTask` of `queueCalls`; `runTask_spec` at the host |
| `worker_spec`, `init_spec` (Löb induction) | `worker_spec`, `init_spec` (`pwp_pcoind`) |
| a task holds `isTaskQueue` (under a later) | a task is verified against the interface, no handle |

## What is shown

* The interface: `queueCalls`, its rules for clients `pwp_put`, `pwp_runTask` (at any
  coinduction hypothesis, which may hold the task handed to `put`), and `fits_taskWp`.
* The implementation over any domain and at any mask that contain the names of the invariant:
  `acquire_spec` (by `pwp_pcoind`), `release_spec`, `put_spec`, `take_spec`.
* Linking: `queue_hcall`, `queue_link`. Hence `runTask_spec` at the host (the client rule
  `pwp_runTask`, linked), `worker_spec` (postcondition `False`: it never returns) and `init_spec`
  (the fork included).
* The boundary: `not_fits_isQueue` (the handle of a queue `(#l, #c)` in a nonempty namespace does
  not fit at `r`) and `not_fits_of_entails_isQueue`: no satisfiable resource that gives the
  handle fits at `r`.

## What is not shown

* Safety only: `pwp` is partial, the postcondition of a task is `True`, a task returns nothing
  to the worker; nothing about fairness or liveness (Lantana's obligations and fuel).
* A task is verified over the cut at `r`: what it owns and the invariants it opens are of rank
  below `r`. It cannot hold the handle of its own queue (the boundary), nor of another queue of
  rank `r` or more; two queues whose tasks put into each other are not covered.

## Compared with the version without an interface

An earlier version of this file kept the closed weakest precondition and stored, per task, a
resource `P` and a *pure* fact, membership in a class of tasks defined as a greatest fixed point
(`TaskClass`, with a contract quantified over a coinduction hypothesis for `runTask`). That
construction was specific to this example. Here the general mechanism does the work:

* no class of tasks, no contract, no fixed point in the example: a task is specified by its
  `pwp`; a self-putting task is verified by the ordinary coinduction of `pwp` (`pwp_pcoind`);
* a task may call `runTask` in any evaluation context (`helper2_spec` in
  `TaskQueueClient.lean`); the earlier version needed the call in tail position;
* the rank of a stored task is that of `pwp`, by the general lemma `fits_pwp_bot`; the earlier
  version asked for `Fits r P` of each task's resource.

What it costs: the queue's operations are verified at the host and the clients below, so a
program that creates the queue and then uses it (`main`) is linked after the creation
(`queue_link` applied to the rest of the program, in `main_spec`). -/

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

/-- The base algebra: the heap, and no further ghost state. -/
abbrev QBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions: the tower at the rank type `I` over the heap, with the application labels
`U` (any: the invariants of this file are native). -/
abbrev QProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I QBase U

variable {I : Type} [Rank I] {U : Type → Type}

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → QProp I U)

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
abbrev queueIface (r : I) (q : Val) : Iface (QProp I U) (IName I) Exp Val :=
  (queueCalls r q).iface

section Client

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I} {q : Val}

variable (D r) in
/-- The specification of a task `(f, a)` of the queue `q`: the weakest precondition of `f a`
over the cut at `r`, against the interface of the queue. -/
abbrev taskWp (q f a : Val) : QProp I U :=
  pwp (cut r) (dec D) (queueIface r q) ⊥ (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))

/-- The rule of `put` for the clients of the queue, at any mask and any coinduction hypothesis
`X`: the task is handed over with its weakest precondition at the mask `cut r`, which may be in
`X`. -/
theorem pwp_put {X : Cfg I U → QProp I U} {E : NSet (IName I)} {f a : Val}
    {Φ : Val → QProp I U} :
    iprop(X (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∨
        pwp (cut r) (dec D) (queueIface r q) X (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))) ∗
      Φ hl_val(#()) ⊢
      pwp (cut r) (dec D) (queueIface r q) X E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call (C := queueCalls r q))
  rw [queueCalls_spec]
  iintro ⟨Hwp, HΦ⟩
  ileft
  iexists f, a
  isplitr
  · ipureintro; rfl
  isplitl [Hwp]
  · iexact Hwp
  · iexact HΦ

/-- The rule of `runTask` for the clients of the queue, at a mask that contains `cut r` and any
coinduction hypothesis. -/
theorem pwp_runTask {X : Cfg I U → QProp I U} {E : NSet (IName I)} {Φ : Val → QProp I U}
    (hE : NSet.Subset (cut r) E) :
    iprop(∀ v, Φ v) ⊢ pwp (cut r) (dec D) (queueIface r q) X E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call (C := queueCalls r q))
  rw [queueCalls_spec]
  iintro HΦ
  iright
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  · iexact HΦ

/-- The interface of the queue preserves fitting at the rank `r` (the hypothesis of
`fits_pwp_bot`). -/
theorem fits_queueIface (X : Cfg I U → QProp I U)
    (hX : ∀ a, (NSet.Subset a.1 (cut r) ∧ ∀ v, Fits r (a.2.2 v)) → Fits r (X a))
    (a : Cfg I U) (ha : NSet.Subset a.1 (cut r) ∧ ∀ v, Fits r (a.2.2 v)) :
    Fits r (queueIface r q X a) := by
  refine fits_callSpec_iface (queueCalls r q) (fun X hX E e Q _ hQ => ?_) X hX a ha
  rw [queueCalls_spec]
  exact (Fits.exists fun _ => Fits.exists fun _ => (fits_pure _ _).sep
    ((hX _ ⟨NSet.Subset.refl _, fun _ => fits_true r⟩).sep (hQ _))).or
    ((fits_pure _ _).sep (Fits.forall fun v => hQ v))

/-- The specification of a task fits at the rank `r` of the queue: it can be stored in the lock
invariant, although the task may call `put` and `runTask`, whose implementations open that
invariant. -/
theorem fits_taskWp [Stratified D] (q f a : Val) : Fits r (taskWp D r q f a) :=
  fits_pwp_bot (fun σ => fits_heapInterp r (heapOf σ)) (fun _ => fits_true r) fits_queueIface
    (NSet.Subset.refl _) (fun _ => fits_true r)

end Client

/-! ## The lock invariant -/

section Inv

variable (D : (r : I) → U (Carrier QBase U r) → QProp I U) [Stratified D] (r : I)

/-- The resource of a queued task `t`: `t = (f, a)` with the specification of the task. -/
abbrev taskRes (q t : Val) : QProp I U :=
  iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ taskWp D r q f a)

/-- The content of the queue while the lock is free: the cell `c` holds a list of tasks, each with
its specification. -/
abbrev queueContent (c : Loc) (q : Val) : QProp I U :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskRes D r q t)

/-- The body of the lock invariant of the queue `q` with the lock `l` and the cell `c`: the lock
is taken, or it is free and the queue's content is in the invariant. -/
def queueBody (l c : Loc) (q : Val) : QProp I U :=
  iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent D r c q))

/-- The resource of a queued task fits at the rank of the queue (`fits_taskWp`). -/
theorem fits_taskRes (q t : Val) : Fits r (taskRes D r q t) :=
  Fits.exists fun _ => Fits.exists fun _ => (fits_pure _ _).sep (fits_taskWp q _ _)

/-- The body of the lock invariant fits at the rank of the queue. -/
theorem fits_queueBody (l c : Loc) (q : Val) : Fits r (queueBody D r l c q) :=
  (fits_pointsTo r l _).or ((fits_pointsTo r l _).sep (Fits.exists fun _ =>
    (fits_pointsTo r c _).sep (Fits.bigSepL fun _ t => fits_taskRes D r q t)))

/-- The rank of the body of the lock invariant is the rank `r` of the queue, given by hand
(instance search finds the rank of a weakest precondition against the empty interface only). -/
instance hasRank_queueBody (l c : Loc) (q : Val) : HasRank (queueBody D r l c q) r :=
  ⟨fits_queueBody D r l c q⟩

/-- The queue `q`: a lock `l` and a cell `c`, with the lock invariant at the rank `r`, in the
namespace `N`. Persistent, of rank `Rank.succ r`. -/
abbrev isQueue (N : Name → Prop) (q : Val) : QProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ invP N (queueBody D r l c q))

/-- The handle of a queue has the rank `Rank.succ r`. -/
example (N : Name → Prop) (q : Val) : HasRank (isQueue D r N q) (Rank.succ r) := inferInstance

end Inv

section Acc

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D]
  {r : I} {N : Name → Prop} {l c : Loc} {q : Val}

/-- Allocation of the lock invariant. -/
theorem queueInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {E : NSet (IName I)} :
    iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent D r c q)) ⊢
      fupd S (dec D) E E (invP N (queueBody D r l c q)) :=
  invP_alloc (D := D) (P := queueBody D r l c q) hN hNS

/-- The accessor of the lock invariant at a mask `E` that contains its names: opening yields the
body, with no later. -/
theorem queueInv_acc {E : NSet (IName I)} (hNS : NSet.Subset (nspace r N) S)
    (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBody D r l c q) ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent D r c q)) ∗
        ((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContent D r c q)) -∗
          fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  invP_acc (D := D) (P := queueBody D r l c q) hNS hNE

end Acc


/-! ## The implementation: the lock, `put` and `take`

Over any domain `S` and at any mask `E` that contain the names of the lock invariant, against
the empty interface. -/

section Ops

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D]
  {r : I} {N : Name → Prop} {l c : Loc} {q : Val}

variable (E D r N l c q) in
/-- The coinduction hypothesis of `acquire`: its call at the mask `E`, with the handle of the
lock invariant. -/
abbrev acquireHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (E, hl(v(&acquireV) #l),
    fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent D r c q))⌝ ∗
    invP N (queueBody D r l c q))

/-- One round of `acquire`: exchange `#true` into the lock; with `#true` out, call `acquire`
again (the hypothesis, after the step of the `if`); with `#false` out, the content is taken. -/
theorem acquireHyp_pwp (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    (a : Cfg I U) :
    acquireHyp E D r N l c q a ⊢ pwp S (dec D) ∅ (acquireHyp E D r N l c q) a.1 a.2.1 a.2.2 := by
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
    invP N (queueBody D r l c q) ⊢ pwp S (dec D) ∅ ⊥ E hl(v(&acquireV) #l)
      (fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContent D r c q)) := by
  iintro #Hinv
  iapply pwp_pcoind (acquireHyp_pwp hNS hNE)
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- `release` puts the content of the queue back and frees the lock. -/
theorem release_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBody D r l c q) ⊢ queueContent D r c q -∗
      pwp S (dec D) ∅ ⊥ E hl(v(&releaseV) #l) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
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
    isQueue D r N q ⊢ taskWp D r q f a -∗
      pwp S (dec D) ∅ ⊥ E hl(v(&putV) v(&q) v((&f, &a))) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩ HP
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply acquire_spec hNS hNE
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
  iapply release_spec hNS hNE $$ Hinv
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

variable (D r q) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its
specification. -/
abbrev takePost (v : Val) : QProp I U :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ taskRes D r q t)

/-- `take`: acquire, pop the first task if there is one, release. -/
theorem take_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    isQueue D r N q ⊢ pwp S (dec D) ∅ ⊥ E hl(v(&takeV) v(&q)) (takePost D r q) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply acquire_spec hNS hNE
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
    · iapply release_spec hNS hNE $$ Hinv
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
    · iapply release_spec hNS hNE $$ Hinv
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

/-! ## Linking the clients with the implementation -/

/-- The domain of the implementation of a queue of rank `r` in the namespace `N`: the cut at `r`,
where its clients live, and the names of its lock invariant. -/
abbrev hostDom (r : I) (N : Name → Prop) : NSet (IName I) := NSet.union (cut r) (nspace r N)

section Link

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D] {r : I}
  {N : Name → Prop} {q : Val}

/-- Every call of the queue satisfies its specification at the host, at the mask `E ∪ nspace r N`
of the call: the obligation of `CallSpec.pwp_link_call`. `put` is `put_spec`. `runTask` runs its
code: `take`, and then the call of the task taken out, whose stored specification, at the mask
`cut r`, is raised to the mask `E` of the call (`pwp_mask_mono`) and handed back to the linking
theorem (the coinduction hypothesis `linked`, reached by the last pure step). -/
theorem queue_hcall (E : NSet (IName I)) (e : Exp) (Q : Val → QProp I U)
    (hE : NSet.Disjoint E (nspace r N)) :
    isQueue D r N q ∗
      (queueCalls r q).spec (fun a => pwp (cut r) (dec D) (queueIface r q) ⊥ a.1 a.2.1 a.2.2)
        E e Q ⊢
      pwp (hostDom r N) (dec D) ∅
        (linked (cut r) (dec D) (queueIface r q) (nspace r N) (isQueue D r N q))
        (NSet.union E (nspace r N)) e Q := by
  have hNS : NSet.Subset (nspace r N) (hostDom r N) := NSet.subset_union_right _ _
  have hNE : NSet.Subset (nspace r N) (NSet.union E (nspace r N)) :=
    NSet.subset_union_right _ _
  rw [queueCalls_spec]
  iintro ⟨#Hq, (⟨%f, %a, %h, Hwp, HQ⟩ | ⟨%h, HQ⟩)⟩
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
      · iexact Hq
      · iapply pwp_mask_mono hrE
        iapply pwp_wand
        isplitl [Hwp]
        · iexact Hwp
        · iintro %v -
          iapply HQ

/-- **Linking.** A program verified over the cut at `r` against the interface of the queue,
with the handle of the queue, is a closed program over the host domain. -/
theorem queue_link {e : Exp} {Φ : Val → QProp I U} :
    isQueue D r N q ∗ pwp (cut r) (dec D) (queueIface r q) ⊥ (cut r) e Φ ⊢
      pwp (hostDom r N) (dec D) ∅ ⊥ (hostDom r N) e Φ :=
  CallSpec.pwp_link_call (C := queueCalls r q) (cut_disjoint_nspace r N) queue_hcall
    (cut_disjoint_nspace r N)

/-- A task of the queue runs at the host from its specification and the handle of the queue. -/
theorem task_run {f a : Val} :
    isQueue D r N q ⊢ taskWp D r q f a -∗
      pwp (hostDom r N) (dec D) ∅ ⊥ (hostDom r N) hl(v(&f) v(&a)) (fun _ => iprop(True)) := by
  iintro #Hq Hwp
  iapply queue_link
  isplitr
  · iexact Hq
  · iexact Hwp

/-- Running a task of the queue is safe at the host, from the handle alone: the client rule
`pwp_runTask`, linked. -/
theorem runTask_spec :
    isQueue D r N q ⊢
      pwp (hostDom r N) (dec D) ∅ ⊥ (hostDom r N) hl(v(&runTaskV) v(&q))
        (fun _ => iprop(True)) := by
  iintro #Hq
  iapply queue_link
  isplitr
  · iexact Hq
  · iapply pwp_runTask (NSet.Subset.refl _)
    iintro %v
    itrivial

variable (D r N q) in
/-- The coinduction hypothesis of the worker: its call, with the handle of the queue. -/
abbrev workerHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (hostDom r N, hl(v(&workerV) v(&q)), fun _ => iprop(False))⌝ ∗ isQueue D r N q)

/-- One round of the worker: run a task (`runTask_spec`), then call the worker again. -/
theorem workerHyp_pwp (a : Cfg I U) :
    workerHyp D r N q a ⊢ pwp (hostDom r N) (dec D) ∅ (workerHyp D r N q) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hq⟩
  subst ha
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply runTask_spec
    iexact Hq
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  isplitr
  · ipureintro; rfl
  · iexact Hq

/-- The worker runs the tasks of the queue for ever: it never returns (postcondition `False`)
and is never stuck. -/
theorem worker_spec :
    isQueue D r N q ⊢
      pwp (hostDom r N) (dec D) ∅ ⊥ (hostDom r N) hl(v(&workerV) v(&q))
        (fun _ => iprop(False)) := by
  iintro #Hq
  iapply pwp_pcoind workerHyp_pwp
  isplitr
  · ipureintro; rfl
  · iexact Hq

/-- Creating a queue: allocate the lock (free) and the cell (the empty list), allocate the lock
invariant (the body depends on the value `q` of the queue, known after the two allocations),
and fork a worker. -/
theorem init_spec (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    ⊢ pwp (hostDom r N) (dec D) ∅ ⊥ (hostDom r N) hl(v(&initV) #()) (fun q => isQueue D r N q) := by
  have hNS : NSet.Subset (nspace r N) (hostDom r N) := NSet.subset_union_right _ _
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_bind
  iapply pwp_alloc
  iintro %l Hl
  hl_pures
  imod queueInv_alloc (D := D) (r := r) (l := l) (c := c) (q := hl_val((#l, #c))) hN hNS
    $$ [Hl Hc] with #Hinv
  · iright
    isplitl [Hl]
    · iexact Hl
    · iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iempintro
  hl_bind
  iapply pwp_fork
  · iapply pwp_wand
    isplitl []
    · iapply worker_spec
      iexists l, c
      isplitr
      · ipureintro; rfl
      · iexact Hinv
    · iintro %v H
      iexfalso
      iexact H
  · hl_pures
    hl_value
    iexists l, c
    isplitr
    · ipureintro; rfl
    · iexact Hinv

end Link

/-! ## The boundary: the handle does not fit at the rank of the queue -/

section Boundary

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D] {r : I}
  {N : Name → Prop} {q : Val}

/-- The handle of a queue owns a tag of a name of rank `r`. -/
theorem isQueue_entails_tag :
    isQueue D r N q ⊢ ∃ (k : IName I) (c : Label I QBase U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro ⟨%l, %c, -, Hinv⟩
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- A resource that gives the handle of the queue and holds somewhere does not fit at the rank
`r` of the queue: it is not storable in the lock invariant, and a task is verified without
it. -/
theorem not_fits_of_entails_isQueue {P : QProp I U} (hP : P ⊢ isQueue D r N q)
    {w : World I QBase U} (hw : P.holds w) : ¬Fits r P :=
  not_fits_of_entails_exists_tag (hP.trans isQueue_entails_tag) hw

/-- The handle of a queue holds at the point world of its tag, for a name `i ∈ N`. -/
theorem isQueue_holds_cell {l c : Loc} {i : Name} (hi : N i) :
    (isQueue D r N hl_val((#l, #c))).holds
      (World.cell r i (Cell.tag (.inl (repr r (queueBody D r l c hl_val((#l, #c))))))) := by
  refine (?_ : invP N (queueBody D r l c hl_val((#l, #c))) ⊢ isQueue D r N hl_val((#l, #c)))
    _ (invP_holds_cell hi)
  iintro #H
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact H

/-- The boundary: the handle of a queue (`q = (#l, #c)`, a nonempty namespace) does not fit at
the rank `r` of its invariant (it fits at `Rank.succ r`). -/
theorem not_fits_isQueue {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits r (isQueue D r N hl_val((#l, #c))) :=
  let ⟨_, hi⟩ := hN
  not_fits_of_entails_isQueue .rfl (isQueue_holds_cell hi)

end Boundary

end TaskQueue
end NoStepIndex

end
