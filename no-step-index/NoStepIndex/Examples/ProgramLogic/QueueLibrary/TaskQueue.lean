module

public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.LockedQueue

/-! # A task queue whose tasks own the handle of their queue

The task queue of `Examples/ProgramLogic/QueueLibrary/Programs.lean`, on the lock of
`Examples/ProgramLogic/QueueLibrary/Lock.lean`, at a decoder `d` and a task predicate
`T`: an element is a task `(f, a)` with `T f a`, and the handle of the queue is `invAt N r x` at a
label `x` of rank `r` that `d` reads as the lock invariant over the content (`Layout`), so a task
can own the handle of its own queue. The specifications hold under every bound `β` that contains
the rank `r` (`RankIn r β`, found by instance search). A task is put with its predicate, at every
mask that contains the namespace `N` (`Layout.putAt`); given that every task runs at the full mask,
a task is run (`Layout.runAt`) and the worker runs the queue for ever (`Layout.worker_spec`), at
the full mask, and `init` creates a queue and forks its worker, at every mask (`init_spec`). A
client chooses the decoder and the tasks at a knowledge (`Examples/ProgramLogic/Modules/Queue.lean`,
`docs/two-foundations.md` §5). Safety only (partial `pwp`). -/

@[expose] public section

namespace NoStepIndex
namespace QueueLibrary.TaskQueue
open Iris
open Iris.HeapLang (Loc Exp Val)
open QueueLibrary.Programs (put take runTask worker init listVal)
open QueueLibrary.Lock (lockBody)
open QueueLibrary.LockedQueue (content takePost)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {β : Bound I} {r : I} {x : LabelAt B GF U r} {E N : NSet Name} {l c : Loc}
  {d : Label I B GF U → IProp I B GF} {T : Val → Val → IProp I B GF}
  {J : CallSpec (IProp I B GF) Name Exp Val}
  {X Y : Conf (IProp I B GF) Name Exp Val → IProp I B GF} {Φ : Val → IProp I B GF}

/-! ## Tasks -/

/-- An element of the queue whose tasks are `T`: a task `(f, a)` with `T f a`. -/
abbrev element (T : Val → Val → IProp I B GF) (t : Val) : IProp I B GF :=
  iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ T f a)

/-- A layout of the queue `(#l, #c)` at the decoder `d` for the tasks `T`: `d` reads the label `x`
of rank `r` as the lock invariant of the queue whose elements are tasks. -/
structure Layout (d : Label I B GF U → IProp I B GF) (T : Val → Val → IProp I B GF) (r : I)
    (x : LabelAt B GF U r) (l c : Loc) : Prop where
  /-- The label `x` reads as the lock invariant of the queue. -/
  read : d ⟨r, x⟩ = lockBody l (content (element T) c)

namespace Layout

variable (h : Layout d T r x l c) [RankIn r β]
include h

/-- Putting a task, at every mask that contains the namespace of the queue. -/
theorem putAt (hNE : N ⊆ E) {f a : Val} :
    iprop(invAt N r x ∗ T f a ∗ Φ hl_val(#())) ⊢
      gwp (below β) d J X Y E hl(v(&put) v(&hl_val((#l, #c))) v((&f, &a))) Φ := by
  iintro ⟨#Hq, Ht, HΦ⟩
  iapply LockedQueue.gwp_put (Lock.Access.of_invAt h.read) hNE
  iframe Hq HΦ
  iexists f, a
  iframe Ht
  ipureintro; rfl

/-- Running a task, at the full mask, against a call specification at which every task runs
there: the lock is released before the task runs. -/
theorem runAt
    (hrun : ∀ f a, T f a ⊢ pwp (below β) d J ⊥ NSet.univ hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    invAt N r x ⊢ pwp (below β) d J ⊥ NSet.univ hl(v(&runTask) v(&hl_val((#l, #c))))
      (fun _ => iprop(True)) := by
  iintro #Hq
  hl_rec
  hl_bind
  iapply LockedQueue.gwp_take (Lock.Access.of_invAt h.read) (NSet.subset_univ N)
  iframe Hq
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %a, %ht, Hwp⟩⟩)
  · subst hv
    hl_pures
    hl_value
    itrivial
  · subst hv ht
    hl_pures
    iapply hrun $$ Hwp

/-- The worker runs the tasks of the queue for ever, at the full mask, where a forked thread
runs, by the coinduction of the weakest precondition (`gwp_cofix_map`), independent of how the
tasks run. -/
theorem worker_spec
    (hrun : ∀ f a, T f a ⊢ pwp (below β) d J ⊥ NSet.univ hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    invAt N r x ⊢
      pwp (below β) d J ⊥ NSet.univ hl(v(&worker) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  refine gwp_cofix_map (α := Unit) (P := fun _ => invAt N r x) (E := fun _ => NSet.univ)
    (e := fun _ => hl(v(&worker) v(&hl_val((#l, #c))))) (Φ := fun _ _ => iprop(True))
    (fun g _ hg _ => ?_) ()
  change invAt N r x ⊢
    pwp (below β) d J g NSet.univ hl(v(&worker) v(&hl_val((#l, #c)))) (fun _ => iprop(True))
  iintro #Hq
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply h.runAt hrun $$ Hq
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  hl_norm
  iapply hg () $$ Hq

end Layout

/-! ## Creating a queue -/

variable {mk : Loc → Loc → LabelAt B GF U r}

/-- `init`, for a layout of every pair of cells at a decoder at which every task runs, at every
mask: the invariant is allocated at the mask of the caller, and the worker is forked at the full
mask. The label of the invariant `mk l c` depends on the cells. -/
theorem init_spec (layouts : ∀ l c, Layout d T r (mk l c) l c) [RankIn r β]
    (hN : PredInfinite (· ∈ N))
    (hrun : ∀ f a, T f a ⊢ pwp (below β) d J ⊥ NSet.univ hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    iprop(∀ l : Loc, ∀ c : Loc, invAt N r (mk l c) -∗ Φ hl_val((#l, #c))) ⊢
      pwp (below β) d J ⊥ E hl(v(&init) #()) Φ := by
  iintro H
  hl_rec
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod Lock.lockInvAt_alloc (layouts l c).read hN $$ [Hl Hc] with #Hq
  · iframe Hl
    iexists []
    rw [Programs.listVal_nil]
    iframe Hc
    iempintro
  iapply pwp_fork_hyp_reshape $$ []
  · iright
    iapply (layouts l c).worker_spec hrun $$ Hq
  hl_pures
  hl_value
  iapply H $$ Hq

end QueueLibrary.TaskQueue
end NoStepIndex

end
