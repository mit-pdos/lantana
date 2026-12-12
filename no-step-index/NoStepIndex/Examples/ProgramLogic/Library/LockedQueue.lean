import NoStepIndex.Examples.ProgramLogic.Library.Lock

/-! # The queue on a lock, over any element predicate

The programs `put` and `take` of `Examples/ProgramLogic/Library/TaskQueueCode.lean` (`putV`, `takeV`, on a queue
`q = (lock, cell)` whose cell holds a functional list) never look at an element: the queue is a
first-order container. So they are proved here once, for an arbitrary element predicate
`T : Val → QProp I QBase GF`, and the queues of the examples are instances, which differ only in what a
stored element is:

| queue | an element | element predicate |
|---|---|---|
| `Examples/ProgramLogic/Library/TaskQueue.lean` | a judgment | `TaskQueue.taskRes r J` |
| `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` | a floor of a judgment | `TaskQueueFloor.taskResF r b E₀ J` |
| `Examples/ProgramLogic/Tokens/TokenQueue.lean` | a token with its precondition | `TokenQueue.taskTok γ Pre` |

**The content** of a queue whose elements satisfy `T`, while its lock is free, is the resource of
the lock of `Examples/ProgramLogic/Library/Lock.lean`:

    content T c   :=  ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t

It has the rank of the elements (`hasRank_content`, by instance search).

**The operations, from a callable lock** (`CallSpec.Callable`, by interface or by handle; the
rules `Lock.gwp_acquire` and `Lock.gwp_release`): `gwp_put` (acquire, push the element, release)
and `gwp_take` (acquire, pop the first element if there is one, release; the postcondition
`takePost T`: the queue was empty, or an element comes out with `T`). Each holds over every
domain, at every decoder, against every interface, at every mask that contains the names of the
lock, and at all hypotheses (`gwp … X Y`): the code calls no interface but the lock's, and the
proof uses no hypothesis.

**The handle** of a queue is the lock's handle with the queue's value:

    isQueue r N q T  :=  ∃ l c, ⌜q = (#l, #c)⌝ ∗ isLock r N #l (content T c)

With the lock callable by its handle (`Lock.callable`), the operations hold from the handle
of the queue (`put_spec`, `take_spec`), at every decoder `dec D` and over every domain and at
every mask that contain the names of the lock. The handle is allocated by a ghost step from the
free lock and the empty list (`isQueue_alloc`, by `Lock.isLock_alloc`), with no element.

**Creation.** `init` (`initV`) allocates the two cells, then the handle (`isQueue_alloc`), forks
the worker and returns the queue (`init_spec_of_worker`). The worker runs the elements as tasks,
which the queue does not know about, so its judgment is not proved here: the premise gives it from
the handle. The elements may depend on the value `q` of the new queue (`T q`), which is known
after the two allocations: the elements of the task queue are against an interface that mentions
the queue.

**The boundary.** The handle owns the tag of its lock invariant, a name of rank `r`
(`isQueue_entails_tag`), so it does not fit at the rank `r` of the elements (`not_fits_isQueue`,
for a queue `(#l, #c)` in a nonempty namespace; `not_fits_of_entails_isQueue` for every
satisfiable resource that gives it), and its floor at `r` is `False` (`floor_isQueue`): an element
of a queue cannot hold the handle of a queue of its own rank. The queues of the examples are
instances (`TaskQueue.not_fits_isQueue`, `TaskQueueFloor.not_fits_isQueueF`,
`TaskQueueFloor.floor_isQueueF`, `TokenQueue.not_fits_isTQ`). -/

noncomputable section

namespace NoStepIndex
namespace LockedQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface putV takeV workerV initV listVal listVal_nil listVal_cons)
open Lock (lockCalls isLock gwp_acquire gwp_release)

variable {I : Type} [Rank I] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The content -/

/-- The content of a queue whose elements satisfy `T`, while its lock is free: the cell `c` holds
the list value of a list of elements, each with `T`. It is the resource of the queue's lock. -/
abbrev content (T : Val → QProp I QBase GF) (c : Loc) : QProp I QBase GF :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t)

/-- The content has the rank found for the elements: the points-to has every rank. -/
instance hasRank_content {T : Val → QProp I QBase GF} {r : I} [∀ t, HasRank (T t) r] (c : Loc) :
    HasRank (content T c) r :=
  inferInstance

/-- The postcondition of `take`: the queue was empty, or an element `t` comes out with `T t`. -/
abbrev takePost (T : Val → QProp I QBase GF) (v : Val) : QProp I QBase GF :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ T t)

/-! ## The operations, from a callable lock -/

section Ops

variable {S E M : NSet (IName I)} {d : Label I QBase GF U → QProp I QBase GF} {J : QIface I QBase GF}
  {R : QProp I QBase GF} [Persistent R] {T : Val → QProp I QBase GF} {l c : Loc} {X Y : Cfg I QBase GF → QProp I QBase GF}
  {Φ : Val → QProp I QBase GF}

/-- **`put`** on a callable lock, over every domain, at every decoder, against every interface,
at every mask that contains the lock's names `M` and at all hypotheses: from the lock's handle
`R`, acquire (`Lock.gwp_acquire`), push the element `t` with `T t` onto the list in the cell,
release (`Lock.gwp_release`). Every rule of the proof holds at all hypotheses: the heap rules
(`gwp_load`, `gwp_store`), sequencing (`gwp_seq`), and the β-step of the call, after which the
guarded hypothesis `Y` is usable at once (`hl_rec`, `gwp_rec_reshape`). -/
theorem gwp_put (hL : (lockCalls hl_val(#l) (content T c)).Callable S d J M R)
    (hE : NSet.Subset M E) {t : Val} :
    iprop(R ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp S d J X Y E hl(v(&putV) v(&hl_val((#l, #c))) v(&t)) Φ := by
  iintro ⟨#HR, Ht, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire hL hE
  isplitl []
  · iexact HR
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply gwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply gwp_release hL hE
  isplitl []
  · iexact HR
  isplitr [HΦ]
  · iexists t :: ts
    isplitl [Hc]
    · rw [listVal_cons]
      iexact Hc
    isplitl [Ht]
    · iexact Ht
    · iexact Hts
  · iexact HΦ

/-- **`take`** on a callable lock, over every domain, at every decoder, against every interface,
at every mask that contains the lock's names `M` and at all hypotheses: from the lock's handle
`R`, acquire, pop the first element with its `T` if there is one, release; the continuation
receives `takePost T`. -/
theorem gwp_take (hL : (lockCalls hl_val(#l) (content T c)).Callable S d J M R)
    (hE : NSet.Subset M E) :
    iprop(R ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp S d J X Y E hl(v(&takeV) v(&hl_val((#l, #c)))) Φ := by
  iintro ⟨#HR, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire hL hE
  isplitl []
  · iexact HR
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    iapply gwp_seq
    iapply gwp_release hL hE
    isplitl []
    · iexact HR
    isplitl [Hc Hts]
    · iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iexact Hts
    hl_pures
    hl_value
    iapply HΦ
    ileft
    ipureintro; rfl
  · rw [listVal_cons]
    icases Hts with ⟨Ht, Hts⟩
    hl_pures
    hl_bind
    iapply gwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply gwp_seq
    iapply gwp_release hL hE
    isplitl []
    · iexact HR
    isplitl [Hc Hts]
    · iexists ts
      isplitl [Hc]
      · iexact Hc
      · iexact Hts
    hl_pures
    hl_value
    iapply HΦ
    iright
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

end Ops

/-! ## The handle of a queue -/

section Handle

variable (r : I) (N : Name → Prop)

/-- The queue `q` of rank `r` in the namespace `N` whose elements satisfy `T` (of rank `r`): a
pair of a lock `#l` and a cell `#c`, where `#l` is a lock of `Examples/ProgramLogic/Library/Lock.lean` of rank
`r` in the namespace `N` that protects the content of the queue in `c`. Persistent, of rank
`Rank.succ r`. -/
abbrev isQueue (q : Val) (T : Val → QProp I QBase GF) [∀ t, HasRank (T t) r] : QProp I QBase GF :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ isLock r N hl_val(#l) (content T c))

/-- The handle of a queue has the rank `Rank.succ r`. -/
example (q : Val) (T : Val → QProp I QBase GF) [∀ t, HasRank (T t) r] :
    HasRank (isQueue r N q T) (Rank.succ r) := inferInstance

variable {r N} {S E : NSet (IName I)} {D : (r : I) → U (Carrier QBase GF r) → QProp I QBase GF}
  {T : Val → QProp I QBase GF} [∀ t, HasRank (T t) r] {q : Val} {J : QIface I QBase GF}
  {X Y : Cfg I QBase GF → QProp I QBase GF} {Φ : Val → QProp I QBase GF}

/-- **The allocation** of a queue, a ghost step: the free lock cell `l` and the cell `c` with the
empty list give the handle of the queue `(#l, #c)`, whatever its elements, over every domain that
contains the names of the lock (`Lock.isLock_alloc` over the empty content). -/
theorem isQueue_alloc (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) {l c : Loc} :
    iprop(l ↦ hl_val(#false) ∗ c ↦ listVal []) ⊢
      fupd S (dec D) E E (isQueue r N hl_val((#l, #c)) T) := by
  iintro ⟨Hl, Hc⟩
  imod Lock.isLock_alloc (D := D) (E := E) (c := l) (P := content T c) hN hNS $$ [Hl Hc]
    with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists []
      isplitl [Hc]
      · iexact Hc
      · iempintro
  imodintro
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact Hlock

/-- **`put`** by the handle of the queue, against every interface and at all hypotheses, over
every domain and at every mask that contain the names of the lock: `gwp_put` with the lock
callable by its handle (`Lock.callable`). -/
theorem put_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    {t : Val} :
    iprop(isQueue r N q T ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp S (dec D) J X Y E hl(v(&putV) v(&q) v(&t)) Φ := by
  iintro ⟨⟨%l, %c, %hq, #Hl⟩, Ht, HΦ⟩
  subst hq
  iapply gwp_put (Lock.callable hNS) hNE
  isplitl []
  · iexact Hl
  isplitl [Ht]
  · iexact Ht
  · iexact HΦ

/-- **`take`** by the handle of the queue, against every interface and at all hypotheses, over
every domain and at every mask that contain the names of the lock: `gwp_take` with the lock
callable by its handle. -/
theorem take_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    iprop(isQueue r N q T ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp S (dec D) J X Y E hl(v(&takeV) v(&q)) Φ := by
  iintro ⟨⟨%l, %c, %hq, #Hl⟩, HΦ⟩
  subst hq
  iapply gwp_take (Lock.callable hNS) hNE
  isplitl []
  · iexact Hl
  · iexact HΦ

end Handle

/-! ## Creating a queue -/

section Init

variable {r : I} {N : Name → Prop} {S E : NSet (IName I)}
  {D : (r : I) → U (Carrier QBase GF r) → QProp I QBase GF} {J : QIface I QBase GF} {X : Cfg I QBase GF → QProp I QBase GF}
  {Φ : Val → QProp I QBase GF}

/-- **`init`** with the worker given from the handle, over every domain `S` that contains the
names of the lock, at every mask, against every interface and at every coinduction hypothesis
`X`: allocate the cell of the list and the lock cell, allocate the handle of the queue
(`isQueue_alloc`), fork the worker, return the queue. The elements `T q` may depend on the value
`q` of the queue, known after the two allocations. The premise receives the handle of the new
queue and gives the judgment of the forked worker (at the mask `S` and the hypothesis `X`, or in
`X`) and the postcondition. The fork is not in tail position (`fork (worker q); q`):
`pwp_fork_hyp_reshape` keeps the forked thread at `X`. -/
theorem init_spec_of_worker {T : Val → Val → QProp I QBase GF} [∀ q t, HasRank (T q t) r]
    (hN : NSet.Infinite N) (hNS : NSet.Subset (nspace r N) S) :
    iprop(∀ q, isQueue r N q (T q) -∗
        (X (S, hl(v(&workerV) v(&q)), fun _ => iprop(True)) ∨
          pwp S (dec D) J X S hl(v(&workerV) v(&q)) (fun _ => iprop(True))) ∗ Φ q) ⊢
      pwp S (dec D) J X E hl(v(&initV) #()) Φ := by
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
  imod isQueue_alloc (D := D) (E := E) (T := T hl_val((#l, #c))) (l := l) (c := c) hN hNS
    $$ [Hl Hc] with #Hq
  · isplitl [Hl]
    · iexact Hl
    · rw [listVal_nil]
      iexact Hc
  ihave ⟨Hw, HΦ⟩ := H $$ %hl_val((#l, #c)) Hq
  iapply pwp_fork_hyp_reshape $$ Hw
  hl_pures
  hl_value
  iexact HΦ

end Init

/-! ## The boundary: the handle does not fit at the rank of the queue -/

section Boundary

variable {r : I} {N : Name → Prop} {T : Val → QProp I QBase GF} [∀ t, HasRank (T t) r] {q : Val}

/-- The handle of a queue owns a tag of a name of rank `r`: that of its lock invariant. -/
theorem isQueue_entails_tag :
    isQueue r N q T ⊢ ∃ (k : IName I) (c : Label I QBase GF U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro ⟨%l, %c, -, %l', -, Hinv⟩
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- The handle of a queue `(#l, #c)` holds at the point world of the tag of its lock invariant,
for a name `i ∈ N`. -/
theorem isQueue_holds_cell {l c : Loc} {i : Name} (hi : N i) :
    (isQueue r N hl_val((#l, #c)) T).holds
      (World.tagPoint r i (.inl (repr r (Lock.lockBody l (content T c))))) := by
  refine (?_ : invP N (Lock.lockBody l (content T c)) ⊢ isQueue r N hl_val((#l, #c)) T)
    _ (invP_holds_cell hi)
  iintro #H
  iexists l, c
  isplitr
  · ipureintro; rfl
  iexists l
  isplitr
  · ipureintro; rfl
  · iexact H

/-- A resource that gives the handle of the queue and holds somewhere does not fit at the rank
`r` of the queue (`not_fits_of_entails_exists_tag`): it is not storable as an element. -/
theorem not_fits_of_entails_isQueue {P : QProp I QBase GF} (hP : P ⊢ isQueue r N q T)
    {w : World I QBase GF} (hw : P.holds w) : ¬Fits r P :=
  not_fits_of_entails_exists_tag (hP.trans isQueue_entails_tag) hw

/-- **The boundary.** The handle of a queue (`q = (#l, #c)`, a nonempty namespace) does not fit at
the rank `r` of its elements (it fits at `Rank.succ r`), whatever the elements. -/
theorem not_fits_isQueue {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits r (isQueue r N hl_val((#l, #c)) T) :=
  let ⟨_, hi⟩ := hN
  not_fits_of_entails_isQueue .rfl (isQueue_holds_cell hi)

/-- Storing the handle as a floor is possible but useless: the floor of the handle at `r` is
`False` (the truncation below `r` erases the tag of rank `r`; `floor_of_entails_exists_tag`). -/
theorem floor_isQueue : floor r (isQueue r N q T) ⊢ iprop(False) :=
  floor_of_entails_exists_tag isQueue_entails_tag

end Boundary

end LockedQueue
end NoStepIndex

end
