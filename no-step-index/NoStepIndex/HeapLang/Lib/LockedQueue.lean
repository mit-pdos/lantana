module

public import NoStepIndex.HeapLang.Lib.Lock
public import NoStepIndex.HeapLang.Lib.TaskQueue

/-! # A queue protected by a lock

A queue of values on any lock `L : Lock S`: a lock and a cell that holds a list (`listVal`); `push`
puts an element in front under the lock and `pop` takes the first one out. The elements are a
family of codes `Φ`, so that an element may be a stored program; the lock protects `content Φ c`,
the list with the codes of its elements. With the tasks as elements, the queue is a task queue.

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

/-- The value `q` is a queue whose elements satisfy `Φ`: a lock that protects the content of a
cell. -/
def isQueue (Φ : Val → S.Code) (q : Val) : S.iProp :=
  iprop(∃ (γ : L.name) (lk : Val) (c : Loc), ⌜q = hl_val((&lk, #c))⌝ ∗
    L.isLock γ lk (content Φ c))

instance isQueue_persistent (Φ : Val → S.Code) (q : Val) : Persistent (isQueue Φ q) := by
  unfold isQueue; infer_instance

instance isQueue_hasCode (Φ : Val → S.Code) (q : Val) : HasCode S.level (isQueue Φ q) := by
  unfold isQueue; infer_instance

end Predicates

section Specs

variable [L : Lock S] {G : S.Know}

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

theorem push_spec (Φ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ t, (Φ t).Means (P t)]
    (q t : Val) :
    {{ isQueue Φ q ∗ P t G }} hl(&(push S) &q &t) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  unfold isQueue
  iintro %Ψ ⟨⟨%γ, %lk, %c, %rfl, #Hlk⟩, Ht⟩ HΨ
  wp_rec
  wp_smart_apply L.acquire_spec $$ Hlk with ⟨Hγ, %ts, Hc, Hts⟩
  wp_load
  wp_store
  wp_smart_apply L.release_spec $$ [$Hlk $Hγ Hc Ht Hts] with -
  · iexists t :: ts
    simp only [listVal]
    iframe Hc Ht Hts
  iapply HΨ
  itrivial

theorem pop_spec (Φ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ t, (Φ t).Means (P t)]
    (q : Val) :
    {{ isQueue Φ q }} hl(&(pop S) &q) @ G ; ⊤
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ P t G }} := by
  wp_start
  unfold isQueue
  iintro %Ψ ⟨%γ, %lk, %c, %rfl, #Hlk⟩ HΨ
  wp_rec
  wp_smart_apply L.acquire_spec $$ Hlk with ⟨Hγ, %ts, Hc, Hts⟩
  wp_load
  rcases ts with _ | ⟨t, ts⟩ <;> simp only [listVal]
  · wp_smart_apply L.release_spec $$ [$Hlk $Hγ Hc Hts] with -
    · iexists []
      simp only [listVal]
      iframe Hc Hts
    wp_pures
    iapply HΨ
    ileft
    ipureintro; rfl
  · icases Hts with ⟨Ht, Hts⟩
    wp_store
    wp_smart_apply L.release_spec $$ [$Hlk $Hγ Hc Hts] with -
    · iexists ts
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

theorem put_spec (q f a : Val) :
    {{ isQueue taskCode q ∗ known[G](task f a) }} hl(&(push S) &q v((&f, &a))) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Ψ ⟨#Hq, Ht⟩ HΨ
  wp_apply push_spec $$ [$Hq Ht] with -
  · iexists f, a
    iframe Ht
    ipureintro; rfl
  iapply HΨ
  itrivial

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
