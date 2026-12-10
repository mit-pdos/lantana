import NoStepIndex.Examples.TaskQueueClient
import NoStepIndex.Examples.TaskQueueLock

/-! # The task queue on a lock: a library built on another, by interface or by handle

The code of the task queue of `Examples/TaskQueue.lean`, unchanged, verified as a client of the
lock library of `Examples/Lock.lean`: the queue's content (`queueContent`, the list in the cell
`c` with the specifications of its tasks) is the resource of a lock `#l`, and the queue
`(#l, #c)` has no invariant of its own.

**The operations, proved once.** `put` and `take` call `acquire` and `release` of the lock by the
rules `Lock.gwp_acquire`, `Lock.gwp_release`, from the hypothesis that the lock's operations are
callable (`CallSpec.Callable`, from a handle `R`, at the masks that contain names `T`):
`put_spec`, `take_spec`. The implementation of the queue's calls (`queue_implements_of`) follows
from that hypothesis in every linking context, with the lock's names and handle. The lock is
callable in two ways, and each is one line:

* **by interface** (`queue_implements_iface`): the lock is in the residual interface, with no
  names and no handle (`CallSpec.Callable.of_sub`); the queue is linked first, in its own world,
  and the lock after it (`lqueue_link_two`). This is the way for code that cannot hold the
  lock's handle;
* **by handle** (`queue_implements_handle`): the handle of the lock, with the names of its
  invariant (`Lock.lock_callable`); the residual interface is any. Then the queue on the lock is
  one library, whose handle is the lock's handle with the queue's value (`isLQueueAt`, by
  `CallSpec.Implements.exists_handle` and `CallSpec.Implements.pure_handle`:
  `queue_implements_lqueue`), linked in one step (`lqueue_link_one`), and at once with another
  library (`link3_one`, with the counter's lock of `Examples/TaskQueueLock.lean`).

**Creation.** The invariant of the queue of `Examples/TaskQueue.lean` is the lock invariant over
the queue's content, so its handle gives the handle of the queue on the lock
(`isLQueueAt_of_isQueue`), and `TaskQueue.init_spec_of_worker` creates a queue on a lock.

**Closed programs, with no new client proof.** The queue on the lock is a `QueueKit`
(`queueKit`), so `main` of `Examples/TaskQueueClient.lean`, proved once for every kit
(`main_of_kit`), is closed through the one-step link (`main_spec`, `main_safe`); `main3` of
`Examples/TaskQueueLock.lean`, proved once for every link (`TaskQueueLock.main3_of_link`), is
closed through the one-step link of the two libraries (`main3_spec`, `main3_safe`). -/

noncomputable section

namespace NoStepIndex
namespace LayeredQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface putV takeV initV mainV listVal_nil listVal_cons
  queueCalls queueCalls_spec queueIface taskWp queueContent takePost isQueue init_spec_of_worker
  QueueKit main_of_kit NoLabels noLabelDec exists_not_mem_even exists_not_mem_odd)
open Lock (lockCalls lockIface isLock gwp_acquire gwp_release lock_callable lock_implements
  counterRes)
open TaskQueueLock (main3V result3 qlIface main3_of_link)

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## The operations, from a callable lock -/

section Ops

variable [InvGS I QBase U] {r : I} {J : QIface I U} {l c : Loc} {S E T : NSet (IName I)}
  {d : Label I QBase U → QProp I U} {J' : QIface I U} {R : QProp I U} [Persistent R]

/-- `put` on a callable lock, over every domain, against every interface, at every mask that
contains the lock's names `T` and every coinduction hypothesis: from the lock's handle `R`,
acquire, push the task with its specification, release. -/
theorem put_spec (hL : (lockCalls hl_val(#l) (queueContent r J c)).Callable S d J' T R)
    (hE : NSet.Subset T E) {X : Cfg I U → QProp I U} {f a : Val} {Φ : Val → QProp I U} :
    iprop(R ∗ taskWp r J f a ∗ Φ hl_val(#())) ⊢
      pwp S d J' X E hl(v(&putV) v(&hl_val((#l, #c))) v((&f, &a))) Φ := by
  iintro ⟨#HR, Hwp, HΦ⟩
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply gwp_acquire hL hE
  isplitl []
  · iexact HR
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply pwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply gwp_release hL hE
  isplitl []
  · iexact HR
  isplitr [HΦ]
  · iexists hl_val((&f, &a)) :: ts
    isplitl [Hc]
    · rw [listVal_cons]
      iexact Hc
    isplitl [Hwp]
    · iexists f, a
      isplitr
      · ipureintro; rfl
      · iexact Hwp
    · iexact Hts
  · iexact HΦ

/-- `take` on a callable lock, over every domain, against every interface, at every mask that
contains the lock's names `T`: from the lock's handle `R`, acquire, pop the first task if there
is one, release. -/
theorem take_spec (hL : (lockCalls hl_val(#l) (queueContent r J c)).Callable S d J' T R)
    (hE : NSet.Subset T E) :
    R ⊢ pwp S d J' ⊥ E hl(v(&takeV) v(&hl_val((#l, #c)))) (takePost r J) := by
  iintro #HR
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply gwp_acquire hL hE
  isplitl []
  · iexact HR
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    iapply pwp_seq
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
    ileft
    ipureintro; rfl
  · rw [listVal_cons]
    icases Hts with ⟨Ht, Hts⟩
    hl_pures
    hl_bind
    iapply pwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply pwp_seq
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
    iright
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

end Ops

/-! ## The implementation, stated once -/

section Impl

variable [InvGS I QBase U] {r : I} {N : Name → Prop} {l c : Loc}

/-- **The implementation from a callable lock.** If, in every linking context with names
`T ⊇ T₀`, the lock's operations are callable over `cut r ∪ T` against the residual interface `J'`
at the masks that contain `T₀`, from `R₀`, then the calls of the queue `(#l, #c)` whose tasks are
against `J` are implemented with the names `T₀` and the handle `R₀`. `put` is `put_spec`;
`runTask` takes a task (`take_spec`) and hands its stored specification, raised from the mask
`cut r` to the mask of the call (`gwp_mask_mono`), back to the linked family, reached by the last
pure step (`linked_intro`). The handle `R` of the linking context gives `R₀`
(`CallSpec.Callable.mono`). -/
theorem queue_implements_of {J J' : QIface I U} {T₀ : NSet (IName I)} {R₀ : QProp I U}
    (hL : ∀ T, NSet.Subset T₀ T →
      (lockCalls hl_val(#l) (queueContent r J c)).Callable (NSet.union (cut r) T)
        (dec InvGS.interp) J' T₀ R₀) :
    (queueCalls r hl_val((#l, #c))).Implements (cut r) (dec InvGS.interp) J T₀ R₀ J' := by
  intro T R hR hT hRR E e Q hE
  have hL' := (hL T hT).mono (NSet.Subset.refl T₀) hRR
  have hE₀ : NSet.Subset T₀ E := hT.trans hE
  rw [queueCalls_spec]
  iintro ⟨#HR, (⟨%f, %a, %h, Hwp, HQ⟩ | ⟨%h, HQ⟩)⟩
  · subst h
    iapply put_spec (r := r) (J := J) hL' hE₀
    isplitl []
    · iexact HR
    isplitl [Hwp]
    · iexact Hwp
    · iexact HQ
  · obtain ⟨rfl, hrE⟩ := h
    hl_rec
    hl_bind
    iapply pwp_wand
    isplitl []
    · iapply take_spec (r := r) (J := J) hL' hE₀
      iexact HR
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
      · iapply gwp_mask_mono hrE
        iapply pwp_wand
        isplitl [Hwp]
        · iexact Hwp
        · iintro %v -
          iapply HQ

/-- **By interface**: the lock in the residual interface (`CallSpec.Callable.of_sub`), at all
names and handles, in particular none (`NSet.empty`, `True`). -/
theorem queue_implements_iface {J J' : QIface I U} {T₀ : NSet (IName I)} {R₀ : QProp I U}
    [Iface.Sub (lockIface hl_val(#l) (queueContent r J c)) J'] :
    (queueCalls r hl_val((#l, #c))).Implements (cut r) (dec InvGS.interp) J T₀ R₀ J' :=
  queue_implements_of fun _ _ => CallSpec.Callable.of_sub

/-- **By handle**: the handle of the lock implements the queue, with the names of the lock
invariant, against every residual interface (`Lock.lock_callable`). -/
theorem queue_implements_handle {J J' : QIface I U} [J.FitsAt r] :
    (queueCalls r hl_val((#l, #c))).ImplementsAt r J N
      (isLock r N hl_val(#l) (queueContent r J c)) J' :=
  queue_implements_of fun _ hT => lock_callable (hT.trans (NSet.subset_union_right _ _))

variable (r N) in
/-- The handle of the queue `q` on a lock, whose tasks are against `J`: `q` is a pair `(#l, #c)`
and `#l` is a lock of rank `r` in the namespace `N` that protects the queue's content in `c`.
Persistent, of rank `Rank.succ r`. -/
abbrev isLQueueAt (q : Val) (J : QIface I U) [J.FitsAt r] : QProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ isLock r N hl_val(#l) (queueContent r J c))

/-- **The queue on a lock, by its handle**: the handle of the queue `q` implements its calls,
with the names of the lock invariant, against every residual interface. `queue_implements_handle`
at the components of `q` (`CallSpec.Implements.exists_handle`,
`CallSpec.Implements.pure_handle`). -/
theorem queue_implements_lqueue {q : Val} {J J' : QIface I U} [J.FitsAt r] :
    (queueCalls r q).ImplementsAt r J N (isLQueueAt r N q J) J' :=
  CallSpec.Implements.exists_handle fun _ => CallSpec.Implements.exists_handle fun _ =>
    CallSpec.Implements.pure_handle fun hq => hq ▸ queue_implements_handle

/-- The handle of a queue of `Examples/TaskQueue.lean` is the handle of a queue on a lock: its
invariant is the lock invariant over the queue's content (`TaskQueue.queueBody` is
`Lock.lockBody` at `queueContent`). -/
theorem isLQueueAt_of_isQueue {q : Val} {J : QIface I U} [J.FitsAt r] :
    isQueue r N q J ⊢ isLQueueAt r N q J := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  iexists l, c
  isplitr
  · ipureintro; exact hq
  iexists l
  isplitr
  · ipureintro; rfl
  · iapply (show invP N (TaskQueue.queueBody r J l c) ⊢
      invP N (Lock.lockBody l (queueContent r J c)) from .rfl)
    iexact Hinv

end Impl

/-! ## Linking -/

section Link

variable [InvGS I QBase U] {r b : I} {N Nq Nl : Name → Prop}

/-- **Linking by interface, in two stages.** A client at the level `r` against the interface of
the queue `(#l, #c)` is first linked with the queue in its own world, which needs no names and no
handle (`queue_implements_iface`, `CallSpec.pwp_link_implements_same_world`), into a client of
the lock's interface, and then with the lock (`Lock.lock_implements`). -/
theorem lqueue_link_two (h : r < b) {l c : Loc} {e : Exp} {Φ : Val → QProp I U} :
    isLock r N hl_val(#l) (queueContent (U := U) r (queueIface r hl_val((#l, #c))) c) ∗
        pwpAt r (queueIface r hl_val((#l, #c))) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  refine (sep_mono_right ?_).trans
    (CallSpec.pwpAt_link h lock_implements (union_cut_nspace_subset_cut h))
  iintro H
  iapply CallSpec.pwp_link_implements_same_world (R := iprop(True)) (T := NSet.empty)
    (queue_implements_iface (r := r) (l := l) (c := c)) (fun _ h => h.elim) (fun _ h => h.elim)
  isplitr
  · ipureintro; trivial
  · iexact H

/-- **Linking by handle, in one step.** A client at the level `r` against the interface of a
queue on a lock, with its handle, is a closed program at every level `b` above `r`:
`CallSpec.pwpAt_link` with `queue_implements_lqueue`. -/
theorem lqueue_link_one (h : r < b) {q : Val} {e : Exp} {Φ : Val → QProp I U} :
    isLQueueAt r N q (queueIface r q) ∗ pwpAt r (queueIface r q) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  CallSpec.pwpAt_link h queue_implements_lqueue (union_cut_nspace_subset_cut h)

/-- **Linking with another library, in one step.** The queue on a lock and the counter's lock of
`Examples/TaskQueueLock.lean`, linked at once (`CallSpec.pwpAt_link_union`), the stored tasks
against the union `qlIface` of their interfaces. -/
theorem link3_one (h : r < b) {q l : Val} {c : Loc} [HasRank (counterRes (U := U) c) r]
    {e : Exp} {Φ : Val → QProp I U} :
    iprop(isLQueueAt r Nq q (qlIface r q l c) ∗ isLock r Nl l (counterRes c)) ∗
        pwpAt r (qlIface r q l c) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  CallSpec.pwpAt_link_union h queue_implements_lqueue lock_implements
    (union_cut_nspace_subset_cut h)

/-- The queue on a lock, of rank `r`, in the namespace `N`, for closed programs at a level `b`
above `r`, as a `QueueKit`: created by `TaskQueue.init_spec_of_worker` (`isLQueueAt_of_isQueue`),
linked in one step (`lqueue_link_one`). -/
def queueKit (h : r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) : QueueKit I U r b where
  handle q := isLQueueAt r N q (queueIface r q)
  persistent _ := inferInstance
  init _ := (forall_mono fun _ => wand_mono isLQueueAt_of_isQueue .rfl).trans
    (init_spec_of_worker (J := queueIface r) h hN)
  link _ _ _ := lqueue_link_one h

end Link

/-! ## Closed programs -/

section Main

variable [InvGS I QBase U] {r b : I} {N Nx Nq Nl : Name → Prop}

/-- `main` of `Examples/TaskQueueClient.lean` returns `1` with the queue on a lock, at every level
`b` above its rank `r`: `TaskQueue.main_of_kit` with `queueKit`. -/
theorem main_spec (hr : Rank.zero < r) (hrb : r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNx : ∀ l : List Name, ∃ i, i ∉ l ∧ Nx i) (n : Int) :
    ⊢ pwpAt b (∅ : QIface I U) ⊥ (cut b) hl(v(&mainV) #n)
      (fun v => iprop(⌜v = hl_val(#1)⌝)) :=
  main_of_kit (queueKit hrb hN) hr hNx n

/-- `main3` of `Examples/TaskQueueLock.lean` with the queue on a lock, at every level `b` above
the rank `r` of the queue and the counter's lock: `TaskQueueLock.main3_of_link` with `link3_one`,
from the handle of the created queue (`isLQueueAt_of_isQueue`). -/
theorem main3_spec (hrb : r < b) (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) :
    ⊢ pwpAt b (∅ : QIface I U) ⊥ (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) :=
  main3_of_link hrb hNq hNl fun _ _ _ _ _ _ =>
    (sep_mono_left (sep_mono_left isLQueueAt_of_isQueue)).trans (link3_one hrb)

end Main

/-- The closed-world statement for `main` with the queue on a lock: from the empty heap, no
thread of `main n` is ever stuck, and if the main thread returns, it returns `1`
(`pwpAt_adequacy`, at the ranks `Nat` with no application labels, the flag at rank 0, the lock of
the queue at rank 1, the level 2). -/
theorem main_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : QBase) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  refine pwpAt_adequacy (U := NoLabels) (b := 2) (φ := fun v => v = hl_val(#1)) hx .rfl ?_
    es' σ' hsteps
  iapply main_spec (r := 1) (N := fun _ => True) (Nx := fun _ => True) Nat.zero_lt_one
    Nat.one_lt_two exists_not_mem exists_not_mem n

/-- The closed-world statement for `main3` with the queue on a lock: from the empty heap, no
thread of `main3 #()` is ever stuck, and if the main thread returns, it returns an integer
(`pwpAt_adequacy`, at the ranks `Nat` with no application labels, the level `1`, the queue and the
lock both at rank `0`, the queue in the even local names and the lock in the odd ones). -/
theorem main3_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main3V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → result3 v) := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : QBase) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  refine pwpAt_adequacy (U := NoLabels) (b := 1) (φ := result3) hx .rfl ?_ es' σ' hsteps
  iapply main3_spec (r := 0) Nat.zero_lt_one exists_not_mem_even exists_not_mem_odd

end LayeredQueue
end NoStepIndex

end
