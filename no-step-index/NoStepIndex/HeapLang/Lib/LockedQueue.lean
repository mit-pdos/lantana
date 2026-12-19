module

public import NoStepIndex.HeapLang.Lib.Lock
public import NoStepIndex.HeapLang.Lib.TaskQueue

/-! # A queue protected by a lock

A queue of values, written against the interface of a lock (`HeapLang/Lib/Lock.lean`), so on any
lock `L : Lock S`: the queue is a pair `(lk, c)` of a lock `lk` and a cell `c` that holds a
list, `injl #()` for the empty list and `injr (t, ts)` for `t :: ts` (`listVal`); `push q t` puts
`t` in front of the list under the lock, and `pop q` takes the first element out, if there is
one (so the element taken is the one put last; the specifications say nothing of the order).
Iris-Lean has no such library.

The elements are a family of codes, `Φ : Val → S.Code`, so that an element may be a stored
program. The lock protects the code of "the cell holds a list whose elements satisfy `Φ`",
`content Φ c := code(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, Φ t)`, and the handle
`isQueue Φ q` is the handle of that lock, with a code found from its definition, which holds the
code of the lock's handle (`isQueue_hasCode`), so that a code stores it. The specifications are
triples at the knowledge `G` at which they take and give what `Φ t` means
(`[∀ t, (Φ t).Means (P t)]`, `P t G`), as the lock's.

With the tasks as elements (`TaskQueue.taskCode`), the queue is a task queue
(`instTaskQueue`): a task is put with its claim at `G` and taken with its claim at `G`, and the
handle of the queue, persistent, is what a task owns to put tasks into it.

## Main statements
`newQueue_spec`, `push_spec`, `pop_spec`, `instTaskQueue` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.LockedQueue
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Loc Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- The value of a list: `injl #()` for the empty list, `injr (t, ts)` for `t :: ts`. -/
def listVal : List Val → Val
  | [] => hl_val(injl(#()))
  | t :: ts => hl_val(injr((&t, &(listVal ts))))

/-- Make a queue: a cell holding the empty list, and a lock. -/
def newQueue (S : Sig) [L : Lock S] : Val :=
  hl_val(λ _, let c := ref(injl(#())); let lk := &L.newlock #(); (lk, c))

/-- Put `t` in front of the list of the queue `q`, under its lock. -/
def push (S : Sig) [L : Lock S] : Val :=
  hl_val(λ q t, &L.acquire (fst(q)); snd(q) ← injr((t, !snd(q))); &L.release (fst(q)))

/-- Take the first element out of the queue `q`, under its lock: `injl #()` if the list is empty,
`injr t` for its first element `t`. -/
def pop (S : Sig) [L : Lock S] : Val :=
  hl_val(λ q, &L.acquire (fst(q));
    match !snd(q) with
    | injl(_) => &L.release (fst(q)); injl(#())
    | injr(p) => snd(q) ← snd(p); &L.release (fst(q)); injr(fst(p)))

variable {S : Sig}

section Predicates

variable [L : Lock S]

/-- The content of the queue in the cell `c`, which its lock protects: a list whose elements
satisfy `Φ`. -/
abbrev content (Φ : Val → S.Code) (c : Loc) : S.Code :=
  code(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, Φ t)

/-- The value `q` is a queue whose elements satisfy `Φ`: a lock and a cell, the lock protecting
the content of the cell. -/
def isQueue (Φ : Val → S.Code) (q : Val) : S.iProp :=
  iprop(∃ (γ : L.name) (lk : Val) (c : Loc), ⌜q = hl_val((&lk, #c))⌝ ∗
    L.isLock γ lk (content Φ c))

/-- The handle is persistent. -/
instance isQueue_persistent (Φ : Val → S.Code) (q : Val) : Persistent (isQueue Φ q) := by
  unfold isQueue; infer_instance

/-- The handle has a code, found from its definition, which holds the lock's handle: a code stores
it under its name. -/
instance isQueue_hasCode (Φ : Val → S.Code) (q : Val) : HasCode S.level (isQueue Φ q) := by
  unfold isQueue; infer_instance

end Predicates

section Specs

variable [L : Lock S] {G : S.Know}

/-- Making a queue gives its handle, for every family of codes of its elements. -/
theorem newQueue_spec (Φ : Val → S.Code) :
    {{ True }} hl(&(newQueue S) #()) {{ q, RET q; isQueue Φ q }} := by
  wp_start
  iintro %Ψ - HΨ
  wp_rec
  wp_alloc c with Hc
  wp_smart_apply L.newlock_spec (content Φ c) $$ [Hc] with %lk %γ #Hlk
  · iexists []
    simp only [listVal]
    iframe Hc
    iempintro
  wp_pures
  iapply HΨ
  unfold isQueue
  iexists γ, lk, c
  iframe Hlk
  ipureintro; rfl

/-- Putting an element takes what its code means. -/
theorem push_spec (Φ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ t, (Φ t).Means (P t)]
    (q t : Val) :
    {{ isQueue Φ q ∗ P t G }} hl(&(push S) &q &t) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  unfold isQueue
  iintro %Ψ ⟨⟨%γ, %lk, %c, %rfl, #Hlk⟩, Ht⟩ HΨ
  wp_rec
  wp_smart_apply L.acquire_spec γ lk (content Φ c) $$ Hlk with ⟨Hγ, %ts, Hc, Hts⟩
  wp_load
  wp_store
  wp_smart_apply L.release_spec γ lk (content Φ c) $$ [Hγ Hc Ht Hts] with -
  · iframe Hlk Hγ
    iexists t :: ts
    simp only [listVal]
    iframe Hc Ht Hts
  iapply HΨ
  itrivial

/-- Taking an element gives none, or an element with what its code means. -/
theorem pop_spec (Φ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ t, (Φ t).Means (P t)]
    (q : Val) :
    {{ isQueue Φ q }} hl(&(pop S) &q) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ P t G }} := by
  wp_start
  unfold isQueue
  iintro %Ψ ⟨%γ, %lk, %c, %rfl, #Hlk⟩ HΨ
  wp_rec
  wp_smart_apply L.acquire_spec γ lk (content Φ c) $$ Hlk with ⟨Hγ, %ts, Hc, Hts⟩
  wp_load
  rcases ts with _ | ⟨t, ts⟩ <;> simp only [listVal]
  · wp_smart_apply L.release_spec γ lk (content Φ c) $$ [Hγ Hc Hts] with -
    · iframe Hlk Hγ
      iexists []
      simp only [listVal]
      iframe Hc Hts
    wp_pures
    iapply HΨ
    ileft
    ipureintro; rfl
  · icases Hts with ⟨Ht, Hts⟩
    wp_store
    wp_smart_apply L.release_spec γ lk (content Φ c) $$ [Hγ Hc Hts] with -
    · iframe Hlk Hγ
      iexists ts
      iframe Hc Hts
    wp_pures
    iapply HΨ
    iright
    iexists t
    iframe Ht
    ipureintro; rfl

end Specs

/-! ## As a task queue -/

section TaskQueue

open TaskQueue (task taskCode)

variable [L : Lock S] {G : S.Know}

/-- Putting a task takes its claim. -/
theorem put_spec (q f a : Val) :
    {{ isQueue taskCode q ∗ known[G](task f a) }} hl(&(push S) &q v((&f, &a))) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Ψ ⟨#Hq, Ht⟩ HΨ
  wp_apply push_spec taskCode q hl_val((&f, &a)) $$ [Ht] with -
  · iframe Hq
    iexists f, a
    iframe Ht
    ipureintro; rfl
  iapply HΨ
  itrivial

/-- Taking a task gives none, or a task with its claim. -/
theorem take_spec (q : Val) :
    {{ isQueue taskCode q }} hl(&(pop S) &q) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨
      ∃ f a : Val, ⌜v = hl_val(injr((&f, &a)))⌝ ∗ known[G](task f a) }} := by
  wp_start
  iintro %Ψ #Hq HΨ
  wp_apply pop_spec taskCode q $$ Hq with %v (%hv | ⟨%t, %hv, %f, %a, %ht, Ht⟩)
  · iapply HΨ
    ileft
    ipureintro; exact hv
  · subst ht
    iapply HΨ
    iright
    iexists f, a
    iframe Ht
    ipureintro; exact hv

/-- The queue on the lock `L`, with the tasks as elements, an instance of the interface of a task
queue. -/
@[instance_reducible] def instTaskQueue : TaskQueue S where
  newQueue := newQueue S
  put := push S
  take := pop S
  isQueue := isQueue taskCode
  isQueue_persistent := isQueue_persistent taskCode
  isQueue_hasCode := isQueue_hasCode taskCode
  newQueue_spec := newQueue_spec taskCode
  put_spec := put_spec
  take_spec := take_spec

end TaskQueue

end HeapLang.LockedQueue
end NoStepIndex

end
