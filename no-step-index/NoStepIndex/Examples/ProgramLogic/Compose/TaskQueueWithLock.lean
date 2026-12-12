module

public import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueLock
public import NoStepIndex.Examples.ProgramLogic.Library.WithLock

/-! # A queue whose tasks run callbacks under a lock

A test that a library that stores callbacks and a library that runs callbacks under its own
evaluation context compose in the algebra of implementations
(`NoStepIndex/ProgramLogic/Judgment/Implements.lean`). The task queue of `Examples/ProgramLogic/Library/TaskQueue.lean`
stores weakest preconditions of tasks in its invariant and runs them in tail position; `withLock` of
`Examples/ProgramLogic/Library/WithLock.lean` runs a callback between `acquire` and `release`, under the
evaluation context of its own code. A counter cell `c`, a lock `l` that protects `counterRes c = ∃
n, c ↦ #n`, a queue `q`, and the callback `incrCb c = λ _, c ← !c + #1`:

    main5 := λ _, let c := ref #0; let l := newLock #(); let q := init #();
               put q (lockedTask, (l, incrCb c)); runTask q; withLock l (incrCb c);
               acquire l; let n := !c; release l; n

where the task `lockedTask (l, f) = withLock l f` runs its callback with the lock held
(`lockedTaskV`, `main5V`). The client part, once the three components exist, is
`client5E q l c`; its interface is

    lockLib l c      :=  lockCalls l (counterRes c) ∪ withLockCalls l (counterRes c)
    qwIface r q l c  :=  queueIface r q ∪ (lockLib l c).iface

The setting is that of `Examples/ProgramLogic/Library/TaskQueueCode.lean`: the propositions
`QProp I B GF` over any base `B` that has a heap. The closed-world statement fixes the base
`QBase`.

## What each part tests

* **A stored task that calls `withLock`.** The task's weakest precondition
  `taskWp r J lockedTask (l, incrCb c)` (`lockedTask_taskWp`) is the client rule of `withLock`
  (`pwp_withLock`) with the callback of `Examples/ProgramLogic/Library/WithLock.lean` (`pwp_incrCb`), against
  every interface that contains the interface of `withLock`. It is stored in the queue's
  invariant at the union interface, which preserves fitting at the rank `r` of the queue because
  the call specification of `withLock` does (`withLockCalls_fitsAt`, the property of the result
  of a callback being pure).
* **One client, three libraries.** The client (`client5_spec`) is verified once, at the level
  `r` against `qwIface r q l c`: it puts the task, runs a task of the queue (`runTask`, in
  non-tail position), calls `withLock` itself, and reads the counter between `acquire` and
  `release`. Every call is focused by the bind rule against the union.
* **Simultaneous linking from the three implementations**, with no new proof about any library's
  code (`link5`): `queue_implements`, `Lock.implements` and `WithLock.implements`. The lock and
  `withLock` share the handle `isLock r Nl l (counterRes c)` and the names `nspace r Nl`: their
  implementations are one implementation of the union of the two call specifications with that
  handle and those names (`CallSpec.Implements.union_shared`). That one and the queue's are joined
  by `CallSpec.pwpAt_link_union`, with the handles `isQueue … ∗ isLock …` and the names
  `nspace r Nq ∪ nspace r Nl`: a closed judgment at every level `b` above `r`. When `runTask` runs
  the stored task at the host, the task calls `withLock`, whose implementation runs the task's
  callback under its own evaluation context.
* **The queue created last, with its worker** (`main5_spec`): the counter and the lock cell by
  programs, and the lock invariant; then the queue by `init` (`init_spec_of_worker`), which
  allocates the queue invariant at the union interface at the new queue and forks the worker, a
  client against the union (`pwp_worker`), linked by `link5` as the rest of the program is.
* **Adequacy** (`main5_safe`, at the base `QBase`): from the empty heap, no thread of a reachable
  configuration is stuck (the main thread, the worker and the tasks it runs), and a value returned
  by the main thread is an integer.

## What is not shown

The value read is not shown to be `2`: the queue's interface says nothing of which task, if any,
`runTask` runs. Safety only (partial `pwp`): `acquire` may spin for ever. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TaskQueueWithLock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV putV runTaskV initV queueIface taskWp
  isQueue pwp_put pwp_runTask pwp_worker init_spec_of_worker queue_implements)
open Lock (newLockV lockCalls isLock counterRes fits_counterRes pwp_acquire pwp_release
  newLock_spec isLock_alloc)
open WithLock (withLockV withLockCalls withLockIface incrCbV pwp_withLock pwp_incrCb)
open TaskQueueLock (result3)

/-! ## The program -/

/-- The task: on `(l, f)`, run the callback `f` with the lock `l` held. -/
def lockedTaskV : Val := hl_val(λ p, v(&withLockV) (fst(p)) (snd(p)))

/-- The main program: allocate the counter `c`, the lock `l` that protects it and the queue `q`
(with its worker); put a task that increments the counter through `withLock`; run a task of the
queue; increment the counter through `withLock`; then read the counter under the lock and return
what it read. -/
def main5V : Val := hl_val(λ _,
  let c := ref(#0);
  let l := v(&newLockV) #();
  let q := v(&initV) #();
  v(&putV) q (v(&lockedTaskV), (l, λ _, c ← !c + #1));
  v(&runTaskV) q;
  v(&withLockV) l (λ _, c ← !c + #1);
  v(&acquireV) l;
  let n := !c;
  v(&releaseV) l;
  n)

/-- The client part of the main program, once the counter `c`, the lock `l` and the queue `q`
exist. -/
abbrev client5E (q l : Val) (c : Loc) : Exp := hl(
  v(&putV) v(&q) (v(&lockedTaskV), (v(&l), λ _, #c ← !#c + #1));
  v(&runTaskV) v(&q);
  v(&withLockV) v(&l) (λ _, #c ← !#c + #1);
  v(&acquireV) v(&l);
  let n := !#c;
  v(&releaseV) v(&l);
  n)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-- The library of the lock `l` that protects the counter `c`: its first-order calls and
`withLock`, which share the lock invariant. -/
abbrev lockLib (l : Val) (c : Loc) : CallSpec (QProp I B GF) (IName I) Exp Val :=
  lockCalls l (counterRes c) ∪ withLockCalls l (counterRes c)

/-- The interface of the program: the calls of the queue `q` of rank `r` and those of the library
of the lock `l` that protects the counter `c`. -/
abbrev qwIface (r : I) (q l : Val) (c : Loc) : QIface I B GF :=
  queueIface r q ∪ (lockLib l c).iface

/-- The interface of the program preserves fitting at the rank `r` of the queue, for a counter
whose resource has rank `r`: so a task against it can be stored in the queue's invariant. -/
example {r : I} {q l : Val} {c : Loc} [HasRank (counterRes (B := B) (GF := GF) c) r] :
    (qwIface (B := B) (GF := GF) r q l c).FitsAt r :=
  inferInstance

/-! ## The task and the client, against the union of the interfaces -/

section Client

variable [LabelGS I B GF U] {r : I} {q l : Val} {c : Loc}

/-- The task `lockedTask (l, incrCb c)` against every interface that contains the
interface of `withLock`: the client rule `pwp_withLock` with the callback `pwp_incrCb` of
`Examples/ProgramLogic/Library/WithLock.lean`, with no new proof about the callback. -/
theorem lockedTask_taskWp {J : QIface I B GF}
    [Iface.Sub (withLockIface l (counterRes c)) J] :
    ⊢ taskWp r J lockedTaskV hl_val((&l, &(incrCbV c))) := by
  hl_rec
  hl_pures
  iapply pwp_withLock (P := counterRes c) (NSet.Subset.refl _) (Ψ := fun v => v = hl_val(#()))
  isplitl []
  · iintro HP
    iapply pwp_incrCb $$ HP
  · iintro %v -
    itrivial

/-- The client part of the main program, at the level `r` against the union of the interfaces of
the queue and the library of the lock: it puts the task `lockedTask (l, incrCb c)`
(`lockedTask_taskWp`, at the union), runs a task of the queue, increments the counter through
`withLock`, and reads the counter between `acquire` and `release`, every call in non-tail
position. -/
theorem client5_spec :
    ⊢ pwpAt r (qwIface (B := B) (GF := GF) r q l c) ⊥ (cut r) (client5E q l c)
      (fun v => iprop(⌜result3 v⌝)) := by
  hl_pures
  iapply pwp_seq
  iapply pwp_put (r := r) (q := q) (f := lockedTaskV) (a := hl_val((&l, &(incrCbV c))))
  isplitl []
  · iright
    iapply lockedTask_taskWp
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask (r := r) (q := q) (NSet.Subset.refl _)
  iintro %v
  hl_pures
  iapply pwp_seq
  iapply pwp_withLock (P := counterRes c) (NSet.Subset.refl _) (Ψ := fun v => v = hl_val(#()))
  isplitl []
  · iintro HP
    iapply pwp_incrCb $$ HP
  iintro %v -
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire (P := counterRes c)
  iintro ⟨%n, Hc⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_release (P := counterRes c)
  isplitl [Hc]
  · iexists n
    iexact Hc
  hl_pures
  hl_value
  ipureintro
  exact ⟨n, rfl⟩

end Client

/-! ## Linking the three implementations at once -/

section Link

variable [LabelGS I B GF U] {r b : I} {Nq Nl : Name → Prop} {q l : Val} {c : Loc}
  [HasRank (counterRes (B := B) (GF := GF) c) r]

/-- The implementation of the library of the lock at the level `r`: the lock (`Lock.implements`)
and `withLock` (`WithLock.implements`), with the same handle and the same names
(`CallSpec.Implements.union_shared`), for clients against every interface (here that of the
program) and with every residual interface (here the empty one). -/
theorem lockLib_implements {J J' : QIface I B GF} :
    (lockLib (B := B) (GF := GF) l c).ImplementsAt r J Nl (isLock r Nl l (counterRes c)) J' :=
  Lock.implements.union_shared WithLock.implements

/-- **Simultaneous linking.** The queue (`queue_implements`) and the library of the lock
(`lockLib_implements`) at once, both for clients against the interface of the program:
`CallSpec.pwpAt_link_union`, with the handles of the queue and the lock and the names of both
invariants, into a judgment at every level `b` above `r`, against every composable interface and
at every hypothesis. -/
theorem link5 (h : r < b) {J' : QIface I B GF} [J'.Composable] {X : Cfg I B GF → QProp I B GF}
    {e : Exp} {Φ : Val → QProp I B GF} :
    iprop(isQueue r Nq q (qwIface r q l c) ∗ isLock r Nl l (counterRes c)) ∗
      pwpAt r (qwIface r q l c) ⊥ (cut r) e Φ ⊢ pwpAt b J' X (cut b) e Φ :=
  CallSpec.pwpAt_link_union h queue_implements lockLib_implements
    (union_cut_nspace_subset_cut h)

end Link

/-! ## The main program, closed -/

section Main

variable [LabelGS I B GF U] {r b : I} {Nq Nl : Name → Prop}

/-- **The main program, linked simultaneously.** A closed judgment at every level `b` above the
rank `r` of the queue and the lock. The counter and the lock cell are created by programs and the
lock invariant is allocated; then `init` creates the queue (`init_spec_of_worker`), with its
invariant whose tasks are against the interface of the program at the new queue, and forks the
worker, a client (`pwp_worker`); the worker and the rest of the program (`client5_spec`) are each
linked with the three implementations at once (`link5`). -/
theorem main5_spec (hrb : r < b) (hNq : NSet.Infinite Nq)
    (hNl : NSet.Infinite Nl) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&main5V) #()) (fun v => iprop(⌜result3 v⌝)) := by
  have hNlH : NSet.Subset (nspace r Nl) (cut b) := nspace_subset_cut hrb
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply newLock_spec
  iintro %lc Hl
  haveI : HasRank (counterRes (B := B) (GF := GF) c) r := ⟨fits_counterRes r c⟩
  imod isLock_alloc (D := LabelGS.interp) (r := r) (N := Nl) (P := counterRes c) (c := lc) hNl
    hNlH $$ [Hl Hc] with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists 0
      iexact Hc
  hl_pures
  hl_bind
  iapply init_spec_of_worker (N := Nq) (J := fun q => qwIface r q hl_val(#lc) c) hrb hNq
  iintro %q #HQ
  isplitl []
  · iapply link5 (q := q) (l := hl_val(#lc)) (c := c) (Nq := Nq) (Nl := Nl) hrb
    isplitr
    · isplitl
      · iexact HQ
      · iexact Hlock
    iapply pwp_wand
    isplitl []
    · iapply pwp_worker (r := r) (q := q) (NSet.Subset.refl _)
    · iintro %v H
      iexfalso
      iexact H
  hl_pure
  hl_pure
  iapply link5 (q := q) (l := hl_val(#lc)) (c := c) (Nq := Nq) (Nl := Nl) hrb
  isplitr
  · isplitl
    · iexact HQ
    · iexact Hlock
  iapply client5_spec

end Main

/-! ## The closed world -/

/-- The closed-world statement: from the empty heap, no thread of `main5 #()` is ever stuck (the
main thread, the worker of the queue and the tasks it runs), and if the main thread returns, it
returns an integer (`pwpAt_adequacy_noLabels` at the base `QBase`, in the world
`Over NoLabels RegF`, at the ranks `Nat`, with no names, from `main5_spec` at the level `1`, the
queue and the lock both at rank `0`, the queue in the even local names and the lock in the odd
ones). -/
theorem main5_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main5V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → result3 v) :=
  pwpAt_adequacy_noLabels (I := Nat) (b := 1) (φ := result3) (GF := Over NoLabels RegF)
    (main5_spec (B := QBase) (r := 0) Nat.zero_lt_one NSet.infinite_even NSet.infinite_odd) es' σ'
    hsteps

end TaskQueueWithLock
end NoStepIndex

end

end
