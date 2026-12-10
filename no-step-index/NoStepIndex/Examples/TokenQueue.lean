import NoStepIndex.Examples.Closures
import NoStepIndex.Examples.Lock

/-! # A queue of code tokens: no judgment in a resource

The task queue of `Examples/TaskQueue.lean` stores, for each queued task, the task's weakest
precondition against an ambient interface `J`, in the body of its lock invariant. The body of an
invariant never changes, so `J` is fixed when the queue is created: everything a stored task may
call must exist before the queue, and a lock whose resource holds those judgments cannot be
called by the code they describe (its resource would occur to the left of a wand in its own
definition). Here the programs are the same (`putV`, `takeV`, `runTaskV`, `workerV`, `initV`), and
no resource holds a judgment. The one place that stores judgments is the closures table of
`Examples/Closures.lean` (`fnCalls r γ Pre Post`, whose master invariant holds the bodies); a task
in the queue is a *token* of that table with the first-order precondition of the call:

    taskTok γ Pre t    := ∃ f a x, ⌜t = (f, a)⌝ ∗ fnTok γ f x ∗ Pre x a
    tqContent γ Pre c  := ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskTok γ Pre t
    isTQ s N γ Pre q   := ∃ l c, ⌜q = (#l, #c)⌝ ∗ isLock s N #l (tqContent γ Pre c)

So the queue is a first-order data structure. Its content has the rank `s` of the preconditions
whatever code the tokens name (`hasRank_tqContent`; rank zero for preconditions of rank zero), its
lock is a lock of `Examples/Lock.lean` used by its handle (`Lock.gwp_acquire`,
`Lock.gwp_release` with `Lock.lock_callable`, and `Lock.isLock_alloc`; the closed code is moved to
any interface by `gwp_of_empty`), and it has no interface, no implementation statement and no
link. Its handle mentions no interface, so it
can be created before or after anything its tasks call, and a stored task may hold the handle of
the queue that stores it and take its lock (`Examples/TokenQueueClient.lean`).

## What is shown

Over any domain `S` and at any mask `E` that contain the names `nspace s N` of the queue's lock,
at any decoder `dec D`:

* `put_spec`, `take_spec`: against **every** interface `J`, at any hypotheses (`gwp … J X Y`),
  with no condition on `J`.
* `runTask_spec`: take a token out and call it (`pwp_fn_call`), at a mask that contains `cut r`,
  against every `J` that contains the table's interface `fnIface r γ Pre Post`. The queue's
  preconditions `QPre` need only entail the table's (`hPre`): a queue may hold some of the tasks
  of a table, at a rank below the table's level. For a queue of the table's own preconditions,
  `hPre` is `fun _ _ => .rfl`.
* `worker_spec`: the worker loop, by coinduction (`gwp_cofix_indexed`), against the same `J`.
* `init_spec`: `init #()` allocates the two cells and the lock invariant over the empty list of
  tokens, forks the worker, and returns `q` with `isTQ s N γ QPre q`.
* `taskWp_of_tok`: a token with its precondition is a task of the storing queue
  (`TaskQueue.taskWp r J f a`), by the rule of calls, for every postcondition of the table.

The interface occurs in a specification only where a token is called (`runTask_spec`,
`worker_spec`, `init_spec`, which forks the worker): there it contains the table's. -/

noncomputable section

namespace NoStepIndex
namespace TokenQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FBase FProp Cfg FIface fnTok fnIface pwp_fn_call)
open TaskQueue (putV takeV runTaskV workerV initV listVal listVal_nil listVal_cons)
open Lock (isLock gwp_acquire gwp_release lock_callable)

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## The content of the queue: tokens -/

section Defs

variable (γ : Nat) (Pre : Val → Val → FProp I U)

/-- A task in the queue: a pair `(f, a)` where `f` is registered at an entry `x` of the table
(`fnTok γ f x`, rank zero) and the precondition `Pre x a` of the call holds. -/
abbrev taskTok (t : Val) : FProp I U :=
  iprop(∃ f a x : Val, ⌜t = hl_val((&f, &a))⌝ ∗ fnTok γ f x ∗ Pre x a)

/-- The content of the queue while its lock is free: the cell `c` holds a list of tasks, each a
token with its precondition. -/
abbrev tqContent (c : Loc) : FProp I U :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskTok γ Pre t)

variable {γ Pre} {s : I}

/-- The content of the queue has the rank `s` of the preconditions. -/
instance hasRank_tqContent [∀ x a, HasRank (Pre x a) s] (c : Loc) :
    HasRank (tqContent γ Pre c) s :=
  inferInstance

end Defs

/-- The queue `q` of tokens of the registry `γ` with the preconditions `Pre`: a lock `l` of rank
`s` in the namespace `N` that protects the content in the cell `c`. Persistent, of rank
`Rank.succ s`. -/
abbrev isTQ (s : I) (N : Name → Prop) (γ : Nat) (Pre : Val → Val → FProp I U)
    [∀ x a, HasRank (Pre x a) s] (q : Val) : FProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ isLock s N hl_val(#l) (tqContent γ Pre c))

/-- With preconditions of rank zero, the content has rank zero and the handle rank one. -/
example {γ : Nat} {Pre : Val → Val → FProp I U} [∀ x a, HasRank (Pre x a) Rank.zero]
    (N : Name → Prop) (c : Loc) (q : Val) :
    HasRank (tqContent γ Pre c) Rank.zero ∧
      HasRank (isTQ Rank.zero N γ Pre q) (Rank.succ Rank.zero) :=
  ⟨inferInstance, inferInstance⟩

/-! ## `put` and `take`

The code of `put` and `take` runs no token: it is closed. Each proof is a closed judgment
(against the empty interface, at the empty hypotheses), which holds against every interface and
at every pair of hypotheses (`gwp_of_empty`, `gwp_hyp_mono`); the lock is called by its handle
(`Lock.gwp_acquire`, `Lock.gwp_release`, with `Lock.lock_callable`). -/

section Ops

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier FBase U r) → FProp I U} {s : I}
  {N : Name → Prop} {γ : Nat} {Pre : Val → Val → FProp I U} [∀ x a, HasRank (Pre x a) s]
  {q : Val} {J : FIface I U} {X Y : Cfg I U → FProp I U} {Φ : Val → FProp I U}

/-- **`put`**, against every interface and at any hypotheses: acquire the queue's lock
(`Lock.gwp_acquire`), push the token of `f` at the entry `x` with the precondition `Pre x a`
onto the list in the cell, release (`Lock.gwp_release`). -/
theorem put_spec (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    {f a x : Val} :
    iprop(isTQ s N γ Pre q ∗ fnTok γ f x ∗ Pre x a ∗ Φ hl_val(#())) ⊢
      gwp S (dec D) J X Y E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  refine Entails.trans ?_ ((gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim).trans
    gwp_of_empty)
  iintro ⟨⟨%l, %c, %hq, #Hl⟩, #Htok, HP, HΦ⟩
  subst hq
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply gwp_acquire (lock_callable hNS) hNE
  isplitl []
  · iexact Hl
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
  iapply gwp_release (lock_callable hNS) hNE
  isplitl []
  · iexact Hl
  isplitr [HΦ]
  · iexists hl_val((&f, &a)) :: ts
    isplitl [Hc]
    · rw [listVal_cons]
      iexact Hc
    isplitl [HP]
    · iexists f, a, x
      isplitr
      · ipureintro; rfl
      isplitr
      · iexact Htok
      · iexact HP
    · iexact Hts
  · iexact HΦ

variable (γ Pre) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its token and
precondition. -/
abbrev takePost (v : Val) : FProp I U :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ taskTok γ Pre t)

/-- **`take`**, against every interface and at any hypotheses: acquire the queue's lock, pop the
first token with its precondition if there is one, release. -/
theorem take_spec (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E) :
    iprop(isTQ s N γ Pre q ∗ ∀ v, takePost γ Pre v -∗ Φ v) ⊢
      gwp S (dec D) J X Y E hl(v(&takeV) v(&q)) Φ := by
  refine Entails.trans ?_ ((gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim).trans
    gwp_of_empty)
  iintro ⟨⟨%l, %c, %hq, #Hl⟩, HΦ⟩
  subst hq
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply gwp_acquire (lock_callable hNS) hNE
  isplitl []
  · iexact Hl
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    iapply pwp_seq
    iapply gwp_release (lock_callable hNS) hNE
    isplitl []
    · iexact Hl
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
    iapply pwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply pwp_seq
    iapply gwp_release (lock_callable hNS) hNE
    isplitl []
    · iexact Hl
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

/-! ## `runTask`, the worker, `init`

These call a token, so the interface contains the table's (`Iface.Sub (fnIface r γ Pre Post) J`);
nothing else is asked of it. The queue's preconditions `QPre` need only entail the table's `Pre`
(`hPre`; `fun _ _ => .rfl` for a queue of the table's own preconditions). The judgments hold at
any hypotheses: their proofs use none (`gwp_hyp_mono`), except the worker's, which is its own
coinduction. -/

section Run

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier FBase U r) → FProp I U} {r s : I}
  {N : Name → Prop} {γ : Nat} {Pre QPre : Val → Val → FProp I U} [∀ x a, HasRank (QPre x a) s]
  {Post : Val → Val → Val → FProp I U} {J : FIface I U} [Iface.Sub (fnIface r γ Pre Post) J]
  {q : Val} {X Y : Cfg I U → FProp I U} {Φ : Val → FProp I U}

/-- **`runTask`**: take a token out (`take_spec`) and call it (`pwp_fn_call`, with the table's
precondition from the queue's by `hPre`), at a mask that contains `cut r`. The result is `#()`
(the queue was empty) or a value of the postcondition of the call. -/
theorem runTask_spec (hPre : ∀ x a, QPre x a ⊢ Pre x a)
    (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    (hrE : NSet.Subset (cut r) E) :
    iprop(isTQ s N γ QPre q ∗ (Φ hl_val(#()) ∧ ∀ x a v, Post x a v -∗ Φ v)) ⊢
      gwp S (dec D) J X Y E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim)
  iintro ⟨#Hq, HΦ⟩
  hl_rec
  hl_bind
  iapply take_spec hNS hNE
  isplitr
  · iexact Hq
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %a, %x, %ht, #Htok, HP⟩⟩)
  · subst hv
    hl_pures
    hl_value
    icases HΦ with ⟨HΦ, -⟩
    iexact HΦ
  · subst hv ht
    hl_pures
    iapply pwp_fn_call (r := r) (γ := γ) (Pre := Pre) (Post := Post) hrE
    isplitr
    · iexact Htok
    isplitl [HP]
    · iapply hPre $$ HP
    · iintro %w HPost
      icases HΦ with ⟨-, HΦ⟩
      iapply HΦ $$ HPost

include Post in
/-- **The worker** runs the tokens of the queue for ever (postcondition `False`), at a mask that
contains `cut r` and the names of the queue's lock. By coinduction (`gwp_cofix_indexed`, at the
guarded hypothesis of the statement): one round, `runTask` and the β-steps back to the call of
the worker, ends in the guarded hypothesis, which the β-step of the call has made usable at
once (`hl_rec`, `gwp_base`). -/
theorem worker_spec (hPre : ∀ x a, QPre x a ⊢ Pre x a)
    (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    (hrE : NSet.Subset (cut r) E) :
    isTQ s N γ QPre q ⊢ gwp S (dec D) J X Y E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  refine gwp_cofix_indexed (A := Unit) (I := fun _ => isTQ s N γ QPre q) (E := fun _ => E)
    (e := fun _ => hl(v(&workerV) v(&q))) (Φ := fun _ _ => iprop(False))
    (fun g' _ hg _ => ?_) ()
  iintro #Hq
  hl_rec
  hl_bind
  iapply gwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply runTask_spec (γ := γ) (Pre := Pre) (Post := Post) hPre hNS hNE hrE
    isplitr
    · iexact Hq
    isplit
    · itrivial
    · iintro %x %a %v -
      itrivial
  iintro %v -
  hl_pures
  iapply gwp_base
  iapply hg ()
  iexact Hq

include Post in
/-- **`init`**: allocate the cell of the list and the lock cell, allocate the lock invariant over
the empty list of tokens (`Lock.isLock_alloc`), fork the worker (`worker_spec`, at the mask `S`,
which contains `cut r` and the names of the lock), and return the queue with its handle. The
handle mentions no interface, so `init` may come before or after anything the tasks call. -/
theorem init_spec (hPre : ∀ x a, QPre x a ⊢ Pre x a)
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace s N) S)
    (hrS : NSet.Subset (cut r) S) :
    iprop(∀ q, isTQ s N γ QPre q -∗ Φ q) ⊢ gwp S (dec D) J X Y E hl(v(&initV) #()) Φ := by
  refine Entails.trans ?_ (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim)
  iintro HΦ
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_bind
  iapply pwp_alloc
  iintro %l Hl
  hl_pures
  imod Lock.isLock_alloc (D := D) (E := E) (r := s) (N := N) (P := tqContent γ QPre c) (c := l)
    hN hNS $$ [Hl Hc] with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iempintro
  iapply pwp_fork_hyp_reshape
  · iright
    iapply pwp_mono (Φ := fun _ => iprop(False)) (fun _ => false_elim)
    iapply worker_spec (γ := γ) (Pre := Pre) (Post := Post) hPre hNS hNS hrS
    iexists l, c
    isplitr
    · ipureintro; rfl
    · iexact Hlock
  · hl_pures
    hl_value
    iapply HΦ
    iexists l, c
    isplitr
    · ipureintro; rfl
    · iexact Hlock

end Run

/-! ## Tokens are tasks of the storing queue -/

/-- **A token is a task.** A token of the table with its precondition gives the weakest
precondition of the call that the storing queue of `Examples/TaskQueue.lean` stores
(`TaskQueue.taskWp`), against any interface that contains the table's, for every postcondition
of the table: the rule of calls (`pwp_fn_call`). So the two kinds of queue can be mixed. -/
theorem taskWp_of_tok [InvGS I FBase U] {r : I} {γ : Nat} {Pre : Val → Val → FProp I U}
    {Post : Val → Val → Val → FProp I U} {J : FIface I U} [Iface.Sub (fnIface r γ Pre Post) J]
    {f a x : Val} :
    iprop(fnTok γ f x ∗ Pre x a) ⊢ TaskQueue.taskWp r J f a :=
  (sep_mono_right (sep_emp.2.trans (sep_mono_right (forall_intro fun _ =>
    wand_intro true_intro)))).trans (pwp_fn_call (Post := Post) (NSet.Subset.refl _))

end TokenQueue
end NoStepIndex

end
