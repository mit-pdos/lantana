module

public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.LockedQueue

/-! # A task queue whose tasks own the handle of their queue

The task queue of `Examples/ProgramLogic/Modules/QueueLibrary/Programs.lean`, on the lock of
`Examples/ProgramLogic/Modules/QueueLibrary/Lock.lean`, at a decoder `d` and a task predicate
`T`: an element is a task `(f, a)` with `T f a`, and the handle of the queue is `invAt N r x` at a
label `x` that `d` reads as the lock invariant over the content (`Layout`), so a task can own the
handle of its own queue. A task is put with its predicate (`Layout.putAt`); given that every task
runs, a task is run (`Layout.runAt`), the worker runs the queue for ever (`Layout.worker_spec`),
and `init` creates a queue (`init_spec`). A client chooses the decoder and the tasks at a knowledge
(`Examples/ProgramLogic/Modules/Queue.lean`, `docs/two-foundations.md` §5). Safety only (partial
`pwp`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace QueueLibrary.TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open QueueLibrary.Programs (Cfg Spec put take runTask worker init listVal)
open QueueLibrary.Lock (lockBody)
open QueueLibrary.LockedQueue (content takePost)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {S E : NSet (IName I)} {r : I} {x : LabelAt B GF U r} {N : Name → Prop} {l c : Loc}

/-! ## The queue on a lock in the invariant of a label -/

section Label

variable {d : Label I B GF U → IProp I B GF} {T : Val → IProp I B GF} {J : Spec I B GF}
  {X Y : Cfg I B GF → IProp I B GF} {Φ : Val → IProp I B GF}

/-- `put` by the handle `invAt N r x`, at a decoder that reads `x` as the lock invariant of the
queue (`LockedQueue.gwp_put`, at the accessor `Lock.Access.of_invAt`). -/
theorem put_spec (he : d ⟨r, x⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) {t : Val} :
    iprop(invAt N r x ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp S d J X Y E hl(v(&put) v(&hl_val((#l, #c))) v(&t)) Φ :=
  LockedQueue.gwp_put (Lock.Access.of_invAt he hNS) hNE

theorem take_spec (he : d ⟨r, x⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    iprop(invAt N r x ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp S d J X Y E hl(v(&take) v(&hl_val((#l, #c)))) Φ :=
  LockedQueue.gwp_take (Lock.Access.of_invAt he hNS) hNE

/-- The allocation of the handle, from the free lock cell and the cell of the empty list, whatever
the elements. -/
theorem queue_alloc (he : d ⟨r, x⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) :
    iprop(l ↦ hl_val(#false) ∗ c ↦ listVal []) ⊢ fupd S d E E (invAt N r x) := by
  iintro ⟨Hl, Hc⟩
  iapply Lock.lockInvAt_alloc he hN hNS
  isplitl [Hl]
  · iexact Hl
  · iexists []
    isplitl [Hc]
    · iexact Hc
    · iempintro

end Label

/-! ## Tasks -/

variable {d : Label I B GF U → IProp I B GF} {T : Val → Val → IProp I B GF}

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

variable (h : Layout d T r x l c)
include h

theorem alloc (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) :
    iprop(l ↦ hl_val(#false) ∗ c ↦ listVal []) ⊢ fupd S d E E (invAt N r x) :=
  queue_alloc h.read hNS hN

theorem putAt (hNS : NSet.Subset (nspace r N) S) {J : Spec I B GF}
    {X Y : Cfg I B GF → IProp I B GF} {f a : Val} {Φ : Val → IProp I B GF} :
    iprop(invAt N r x ∗ T f a ∗ Φ hl_val(#())) ⊢
      gwp S d J X Y S hl(v(&put) v(&hl_val((#l, #c))) v((&f, &a))) Φ := by
  iintro ⟨#Hq, Ht, HΦ⟩
  iapply put_spec h.read hNS hNS
  isplitl []
  · iexact Hq
  isplitr [HΦ]
  · iexists f, a
    isplitr
    · ipureintro; rfl
    · iexact Ht
  · iexact HΦ

/-- Running a task, against a call specification at which every task runs: the lock is released
before the task runs. -/
theorem runAt (hNS : NSet.Subset (nspace r N) S) {J : Spec I B GF}
    (hrun : ∀ f a, T f a ⊢ pwp S d J ⊥ S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    invAt N r x ⊢
      pwp S d J ⊥ S hl(v(&runTask) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  iintro #Hq
  hl_rec
  hl_bind
  iapply take_spec h.read hNS hNS
  isplitl []
  · iexact Hq
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %a, %ht, Hwp⟩⟩)
  · subst hv
    hl_pures
    hl_value
    itrivial
  · subst hv ht
    hl_pures
    iapply hrun $$ Hwp

/-- The worker runs the tasks of the queue for ever, by the coinduction of the weakest
precondition (`gwp_cofix_map`), independent of how the tasks run. -/
theorem worker_spec (hNS : NSet.Subset (nspace r N) S) {J : Spec I B GF}
    (hrun : ∀ f a, T f a ⊢ pwp S d J ⊥ S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    invAt N r x ⊢
      pwp S d J ⊥ S hl(v(&worker) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  refine gwp_cofix_map (α := Unit) (P := fun _ => invAt N r x) (E := fun _ => S)
    (e := fun _ => hl(v(&worker) v(&hl_val((#l, #c))))) (Φ := fun _ _ => iprop(True))
    (fun g _ hg _ => ?_) ()
  change invAt N r x ⊢ pwp S d J g S hl(v(&worker) v(&hl_val((#l, #c)))) (fun _ => iprop(True))
  iintro #Hq
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply h.runAt hNS hrun $$ Hq
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  hl_norm
  iapply hg ()
  iexact Hq

end Layout

/-! ## Creating a queue -/

variable {mk : Loc → Loc → LabelAt B GF U r}

/-- `init`, for a layout of every pair of cells at a decoder at which every task runs: the label of
the invariant `mk l c` depends on the cells. -/
theorem init_spec (layouts : ∀ l c, Layout d T r (mk l c) l c)
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) {J : Spec I B GF}
    (hrun : ∀ f a, T f a ⊢ pwp S d J ⊥ S hl(v(&f) v(&a)) (fun _ => iprop(True)))
    {Φ : Val → IProp I B GF} :
    iprop(∀ l : Loc, ∀ c : Loc, invAt N r (mk l c) -∗ Φ hl_val((#l, #c))) ⊢
      pwp S d J ⊥ S hl(v(&init) #()) Φ := by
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
  have h := layouts l c
  imod h.alloc (E := S) hNS hN $$ [Hl Hc] with #Hq
  · isplitl [Hl]
    · iexact Hl
    · rw [Programs.listVal_nil]
      iexact Hc
  iapply pwp_fork_hyp_reshape $$ []
  · iright
    iapply h.worker_spec hNS hrun $$ Hq
  hl_pures
  hl_value
  iapply H $$ Hq

end QueueLibrary.TaskQueue
end NoStepIndex

end
