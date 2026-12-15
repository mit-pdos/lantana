import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.LockedQueue
import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # A task queue whose tasks are known claims

The task queue of `Examples/ProgramLogic/Modules/QueueLibrary/Code.lean`, on the lock of
`Examples/ProgramLogic/Modules/QueueLibrary/Lock.lean`, for any family of claims `A`
(`ProgramLogic/Knowledge/Claims.lean`): an element is a task `(f, a)` with a claim of the
knowledge about the call `f a`, so a task can own the handle of its own queue. A *layout*
(`Layout A S r u l c key`) of the queue `(#l, #c)` says that the claim `key f a` is about `f a`,
at the mask `S` and the postcondition `True`, and that at every global knowledge `G` the decoder
reads the name `u` of rank `r` as the body of the lock invariant over the content of the queue:

    element G key t      :=  ∃ f a, ⌜t = (f, a)⌝ ∗ G (key f a)
    A.dec G ⟨r, .inr u⟩  =  lockBody l (content (element G key) c)

The handle of the queue is `invU N r u`, an accessor of the lock at each such decoder
(`Lock.Access.of_invU`), so `put` and `take` are those of the queue on a lock (`put_spec`,
`take_spec`), and it is allocated from the two cells (`queue_alloc`). At a global knowledge a task
is put with its claim (`Layout.submitG`) and run by any rule that runs the claims
(`Layout.runG`); at what is known a known claim runs (`Layout.run`, by `Claims.known_pwp`), the
worker runs the queue for ever (`Layout.worker`), and `init` creates a queue (`init`).
`Examples/ProgramLogic/Modules/Queue.lean` is an instance (`docs/two-foundations.md`, §5).
Safety only (partial `pwp`). -/

noncomputable section

namespace NoStepIndex
namespace QueueLibrary.TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open QueueLibrary.Code (QProp Cfg QIface putV takeV runTaskV workerV initV listVal)
open QueueLibrary.Lock (lockBody)
open QueueLibrary.LockedQueue (content takePost)

universe u w

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {S E : NSet (IName I)} {r : I} {u : U (Carrier B GF r)} {N : Name → Prop} {l c : Loc}

/-! ## The queue on a lock in the invariant of a name -/

section Name

variable {d : Label I B GF U → QProp I B GF} {T : Val → QProp I B GF} {J : QIface I B GF}
  {X Y : Cfg I B GF → QProp I B GF} {Φ : Val → QProp I B GF}

/-- **`put`** by the handle `invU N r u`, at a decoder that reads `u` as the lock invariant of the
queue `(#l, #c)` whose elements satisfy `T`, over every domain and at every mask that contain its
names, against every interface and at all hypotheses (`LockedQueue.gwp_put`, at the accessor
`Lock.Access.of_invU`). -/
theorem put_spec (he : d ⟨r, .inr u⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) {t : Val} :
    iprop(invU N r u ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp S d J X Y E hl(v(&putV) v(&hl_val((#l, #c))) v(&t)) Φ :=
  LockedQueue.gwp_put (Lock.Access.of_invU he hNS) hNE

/-- **`take`** by the handle `invU N r u`, at a decoder that reads `u` as the lock invariant of
the queue (`LockedQueue.gwp_take`). -/
theorem take_spec (he : d ⟨r, .inr u⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    iprop(invU N r u ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp S d J X Y E hl(v(&takeV) v(&hl_val((#l, #c)))) Φ :=
  LockedQueue.gwp_take (Lock.Access.of_invU he hNS) hNE

/-- **The allocation** of the handle `invU N r u`, at a decoder that reads `u` as the lock
invariant of the queue: from the free lock cell and the cell of the empty list, whatever the
elements (`Lock.lockInvU_alloc` over the empty content). -/
theorem queue_alloc (he : d ⟨r, .inr u⟩ = lockBody l (content T c))
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) :
    iprop(l ↦ hl_val(#false) ∗ c ↦ listVal []) ⊢ fupd S d E E (invU N r u) := by
  iintro ⟨Hl, Hc⟩
  iapply Lock.lockInvU_alloc he hN hNS
  isplitl [Hl]
  · iexact Hl
  · iexists []
    isplitl [Hc]
    · iexact Hc
    · iempintro

end Name

/-! ## Tasks as known claims -/

variable {C : Type w} {A : Claims (QProp I B GF) (IName I) (Label I B GF U) Exp Val C}
  {key : Val → Val → C}

/-- An element of the queue at the knowledge `G`: a task `(f, a)` with the claim `key f a` of
`G`. -/
abbrev element (G : C → QProp I B GF) (key : Val → Val → C) (t : Val) : QProp I B GF :=
  iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ G (key f a))

/-- A *layout* of the queue `(#l, #c)` for the family of claims `A` over the domain `S`: the claim
`key f a` is about `f a`, at the mask `S` and the postcondition `True`, and at every global
knowledge `G` the decoder reads the name `u` of rank `r` as the lock invariant of the queue whose
elements are the claims of `G`. -/
structure Layout (A : Claims (QProp I B GF) (IName I) (Label I B GF U) Exp Val C)
    (S : NSet (IName I)) (r : I) (u : U (Carrier B GF r)) (l c : Loc)
    (key : Val → Val → C) : Prop where
  /-- The mask of a task's claim is the domain. -/
  mask : ∀ f a, A.mask (key f a) = S
  /-- The claim of the task `(f, a)` is about the call `f a`. -/
  expr : ∀ f a, A.expr (key f a) = hl(v(&f) v(&a))
  /-- The postcondition of a task's claim is `True`. -/
  post : ∀ G f a, A.post G (key f a) = fun _ => iprop(True)
  /-- At every global knowledge, the name `u` reads as the lock invariant of the queue. -/
  read : ∀ G, A.Global S ∅ G →
    A.dec G ⟨r, .inr u⟩ = lockBody l (content (element G key) c)

namespace Layout

variable (h : Layout A S r u l c key)
include h

/-- The handle of the queue, allocated at what is known (`queue_alloc`). -/
theorem alloc (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N) :
    iprop(l ↦ hl_val(#false) ∗ c ↦ listVal []) ⊢
      fupd S (A.dec (A.known S ∅)) E E (invU N r u) :=
  queue_alloc (h.read _ Claims.global_known) hNS hN

/-- **Putting a task**, at every global knowledge `G`, against every interface and at all
hypotheses: the handle, the claim of `G` of the task, and the postcondition. -/
theorem submitG {G : C → QProp I B GF} (hG : A.Global S ∅ G)
    (hNS : NSet.Subset (nspace r N) S)
    {J : QIface I B GF} {X Y : Cfg I B GF → QProp I B GF}
    {f a : Val} {Φ : Val → QProp I B GF} :
    iprop(invU N r u ∗ G (key f a) ∗ Φ hl_val(#())) ⊢
      gwp S (A.dec G) J X Y S hl(v(&putV) v(&hl_val((#l, #c))) v((&f, &a))) Φ := by
  iintro ⟨#Hq, Ht, HΦ⟩
  iapply put_spec (h.read G hG) hNS hNS
  isplitl []
  · iexact Hq
  isplitr [HΦ]
  · iexists f, a
    isplitr
    · ipureintro; rfl
    · iexact Ht
  · iexact HΦ

/-- **Running a task**, at every global knowledge `G`, against an interface `J` at which every
claim of `G` of a task runs (`hrun`): take a task out (the lock is released before it runs) and
run its claim. -/
theorem runG {G : C → QProp I B GF} (hG : A.Global S ∅ G)
    (hNS : NSet.Subset (nspace r N) S) {J : QIface I B GF}
    (hrun : ∀ f a, G (key f a) ⊢
      pwp S (A.dec G) J ⊥ S hl(v(&f) v(&a)) (fun _ => iprop(True))) :
    invU N r u ⊢ pwp S (A.dec G) J ⊥ S hl(v(&runTaskV) v(&hl_val((#l, #c))))
      (fun _ => iprop(True)) := by
  iintro #Hq
  hl_rec
  hl_bind
  iapply take_spec (h.read G hG) hNS hNS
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

/-- **Running a task at what is known**, against the empty interface: a known claim is a weakest
precondition (`Claims.known_pwp`). -/
theorem run (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ pwp S (A.dec (A.known S ∅)) ∅ ⊥ S
      hl(v(&runTaskV) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  refine h.runG Claims.global_known hNS fun f a => ?_
  have ht := Claims.known_pwp (A := A) (S := S) (J := ∅) (c := key f a)
  rw [Claims.plain, h.mask, h.expr, h.post] at ht
  exact ht

/-- **The worker** at what is known, against the empty interface: it runs the tasks of the queue
for ever (coinduction of the judgment, `gwp_cofix_indexed`, independent of the coinductions of
the claims). -/
theorem worker (hNS : NSet.Subset (nspace r N) S) :
    invU N r u ⊢ pwp S (A.dec (A.known S ∅)) ∅ ⊥ S
      hl(v(&workerV) v(&hl_val((#l, #c)))) (fun _ => iprop(True)) := by
  refine gwp_cofix_indexed (A := Unit) (I := fun _ => invU N r u) (E := fun _ => S)
    (e := fun _ => hl(v(&workerV) v(&hl_val((#l, #c))))) (Φ := fun _ _ => iprop(True))
    (fun g' _ hg _ => ?_) ()
  show invU N r u ⊢ pwp S (A.dec (A.known S ∅)) ∅ g' S
    hl(v(&workerV) v(&hl_val((#l, #c)))) (fun _ => iprop(True))
  iintro #Hq
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply h.run hNS $$ Hq
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  hl_norm
  iapply hg ()
  iexact Hq

end Layout

/-! ## Creating a queue -/

variable {mk : Loc → Loc → U (Carrier B GF r)}

/-- **`init`** at what is known, for a layout of every pair of cells (the name of the invariant
`mk l c` depends on the cells): allocate the two cells, then the handle (`Layout.alloc`), fork the
worker (`Layout.worker`) and return the queue with its handle. -/
theorem init (layouts : ∀ l c, Layout A S r (mk l c) l c key)
    (hNS : NSet.Subset (nspace r N) S) (hN : NSet.Infinite N)
    {Φ : Val → QProp I B GF} :
    iprop(∀ l : Loc, ∀ c : Loc, invU N r (mk l c) -∗ Φ hl_val((#l, #c))) ⊢
      pwp S (A.dec (A.known S ∅)) ∅ ⊥ S hl(v(&initV) #()) Φ := by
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
    · rw [Code.listVal_nil]
      iexact Hc
  iapply pwp_fork_hyp_reshape $$ []
  · iright
    iapply h.worker hNS $$ Hq
  hl_pures
  hl_value
  iapply H $$ Hq

end QueueLibrary.TaskQueue
end NoStepIndex

end
