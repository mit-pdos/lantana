module

public import NoStepIndex.Examples.ProgramLogic.Tokens.Closures
public import NoStepIndex.Examples.ProgramLogic.Library.LockedQueue

/-! # A queue of code tokens: no judgment in a resource

The task queue of `Examples/ProgramLogic/Library/TaskQueue.lean` stores, for each queued task, the task's weakest
precondition against an ambient interface `J`, in the body of its lock invariant. The body of an
invariant never changes, so `J` is fixed when the queue is created: everything a stored task may
call must exist before the queue, and a lock whose resource holds those judgments cannot be
called by the code they describe (its resource would occur to the left of a wand in its own
definition). Here the programs are the same (`putV`, `takeV`, `runTaskV`, `workerV`, `initV`), and
no resource holds a judgment. The one place that stores judgments is the closures table of
`Examples/ProgramLogic/Tokens/Closures.lean` (`fnCalls r γ Pre Post`, whose master invariant holds the bodies); a
task in the queue is a *token* of that table with the first-order precondition of the call, and the
queue is the queue on a lock of `Examples/ProgramLogic/Library/LockedQueue.lean` at that element predicate:

    taskTok γ Pre t    := ∃ f a x, ⌜t = (f, a)⌝ ∗ fnTok γ f x ∗ Pre x a
    tqContent γ Pre c  := LockedQueue.content (taskTok γ Pre) c
                        = ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskTok γ Pre t
    isTQ s N γ Pre q   := LockedQueue.isQueue s N q (taskTok γ Pre)
                        = ∃ l c, ⌜q = (#l, #c)⌝ ∗ isLock s N #l (tqContent γ Pre c)

So the queue is a first-order data structure. Its content has the rank `s` of the preconditions
whatever code the tokens name (`hasRank_tqContent`; rank zero for preconditions of rank zero), its
`put` and `take` are those of the queue on a lock, by its handle (`LockedQueue.put_spec`,
`LockedQueue.take_spec`: the lock of `Examples/ProgramLogic/Library/Lock.lean` called by its handle, against
every interface), its creation is `LockedQueue.init_spec_of_worker`, and it has no interface, no
implementation statement and no link. Its handle mentions no interface, so it can be created
before or after anything its tasks call, and a stored task may hold the handle of the queue that
stores it and take its lock (`Examples/ProgramLogic/Tokens/TokenQueueClient.lean`).

## What is shown

Over any domain `S` and at any mask `E` that contain the names `nspace s N` of the queue's lock,
at any decoder `dec D`:

* `put_spec`, `take_spec`: against **every** interface `J`, at any hypotheses (`gwp … J X Y`),
  with no condition on `J` (`LockedQueue.put_spec`, `LockedQueue.take_spec` at `taskTok γ Pre`).
* `runTask_spec`: take a token out and call it (`pwp_fn_call`), at a mask that contains `cut r`,
  against every `J` that contains the table's interface `fnIface r γ Pre Post`. The queue's
  preconditions `QPre` need only entail the table's (`hPre`): a queue may hold some of the tasks
  of a table, at a rank below the table's level. For a queue of the table's own preconditions,
  `hPre` is `fun _ _ => .rfl`.
* `worker_spec`: the worker loop, by coinduction (`gwp_cofix_indexed`), against the same `J`.
* `init_spec`: `init #()` allocates the two cells and the lock invariant over the empty list of
  tokens, forks the worker, and returns `q` with `isTQ s N γ QPre q`
  (`LockedQueue.init_spec_of_worker`).
* `taskWp_of_tok`: a token with its precondition is a task of the storing queue
  (`TaskQueue.taskWp r J f a`), by the rule of calls, for every postcondition of the table.
* `not_fits_isTQ`: the handle does not fit at the rank `s` of the preconditions
  (`LockedQueue.not_fits_isQueue`).

The interface occurs in a specification only where a token is called (`runTask_spec`,
`worker_spec`, `init_spec`, which forks the worker): there it contains the table's.

Everything holds at any base `B` with a heap and a registry of values (`FProp I B GF`, the setting
of `Examples/ProgramLogic/Tokens/ClosuresSpec.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TokenQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FProp Cfg FIface fnTok fnIface pwp_fn_call)
open TaskQueue (putV takeV runTaskV workerV initV)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The content of the queue: tokens -/

section Defs

variable (γ : Nat) (Pre : Val → Val → FProp I B GF)

/-- A task in the queue: a pair `(f, a)` where `f` is registered at an entry `x` of the table
(`fnTok γ f x`, rank zero) and the precondition `Pre x a` of the call holds. -/
abbrev taskTok (t : Val) : FProp I B GF :=
  iprop(∃ f a x : Val, ⌜t = hl_val((&f, &a))⌝ ∗ fnTok γ f x ∗ Pre x a)

/-- The content of the queue while its lock is free: the cell `c` holds a list of tasks, each a
token with its precondition (`LockedQueue.content` at the element predicate `taskTok γ Pre`). -/
abbrev tqContent (c : Loc) : FProp I B GF :=
  LockedQueue.content (taskTok γ Pre) c

variable {γ Pre} {s : I}

/-- The content of the queue has the rank `s` of the preconditions. -/
instance hasRank_tqContent [∀ x a, HasRank (Pre x a) s] (c : Loc) :
    HasRank (tqContent γ Pre c) s :=
  inferInstance

end Defs

/-- The queue `q` of tokens of the registry `γ` with the preconditions `Pre`: a lock `l` of rank
`s` in the namespace `N` that protects the content in the cell `c` (`LockedQueue.isQueue` at the
element predicate `taskTok γ Pre`). Persistent, of rank `Rank.succ s`. -/
abbrev isTQ (s : I) (N : Name → Prop) (γ : Nat) (Pre : Val → Val → FProp I B GF)
    [∀ x a, HasRank (Pre x a) s] (q : Val) : FProp I B GF :=
  LockedQueue.isQueue s N q (taskTok γ Pre)

/-- With preconditions of rank zero, the content has rank zero and the handle rank one. -/
example {γ : Nat} {Pre : Val → Val → FProp I B GF} [∀ x a, HasRank (Pre x a) Rank.zero]
    (N : Name → Prop) (c : Loc) (q : Val) :
    HasRank (tqContent γ Pre c) Rank.zero ∧
      HasRank (isTQ Rank.zero N γ Pre q) (Rank.succ Rank.zero) :=
  ⟨inferInstance, inferInstance⟩

/-- **The boundary.** The handle of a queue of tokens (`q = (#l, #c)`, a nonempty namespace) does
not fit at the rank `s` of its preconditions (`LockedQueue.not_fits_isQueue`): a precondition of
a token stored in a queue of rank `s` cannot hold the handle of a queue of rank `s`. -/
theorem not_fits_isTQ {s : I} {N : Name → Prop} {γ : Nat} {Pre : Val → Val → FProp I B GF}
    [∀ x a, HasRank (Pre x a) s] {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits s (isTQ s N γ Pre hl_val((#l, #c))) :=
  LockedQueue.not_fits_isQueue hN

/-! ## `put` and `take`

The code of `put` and `take` runs no token: it calls the lock alone, by its handle. So each is the
operation of the queue on a lock by its handle (`LockedQueue.put_spec`, `LockedQueue.take_spec`,
from `Lock.callable`), at the element predicate `taskTok γ Pre`, against every interface and at
every pair of hypotheses. -/

section Ops

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → FProp I B GF} {s : I}
  {N : Name → Prop} {γ : Nat} {Pre : Val → Val → FProp I B GF} [∀ x a, HasRank (Pre x a) s]
  {q : Val} {J : FIface I B GF} {X Y : Cfg I B GF → FProp I B GF} {Φ : Val → FProp I B GF}

/-- **`put`**, against every interface and at any hypotheses: the token of `f` at the entry `x`
with the precondition `Pre x a` is a task `(f, a)` (`taskTok`), pushed by `LockedQueue.put_spec`
(acquire the queue's lock, push, release). -/
theorem put_spec (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    {f a x : Val} :
    iprop(isTQ s N γ Pre q ∗ fnTok γ f x ∗ Pre x a ∗ Φ hl_val(#())) ⊢
      gwp S (dec D) J X Y E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  iintro ⟨#Hq, #Htok, HP, HΦ⟩
  iapply LockedQueue.put_spec hNS hNE
  isplitl []
  · iexact Hq
  isplitl [HP]
  · iexists f, a, x
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Htok
    · iexact HP
  · iexact HΦ

variable (γ Pre) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its token and
precondition (`LockedQueue.takePost` at `taskTok γ Pre`). -/
abbrev takePost (v : Val) : FProp I B GF :=
  LockedQueue.takePost (taskTok γ Pre) v

/-- **`take`**, against every interface and at any hypotheses: acquire the queue's lock, pop the
first token with its precondition if there is one, release (`LockedQueue.take_spec` at
`taskTok γ Pre`). -/
theorem take_spec (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E) :
    iprop(isTQ s N γ Pre q ∗ ∀ v, takePost γ Pre v -∗ Φ v) ⊢
      gwp S (dec D) J X Y E hl(v(&takeV) v(&q)) Φ :=
  LockedQueue.take_spec hNS hNE

end Ops

/-! ## `runTask`, the worker, `init`

These call a token, so the interface contains the table's (`Iface.Sub (fnIface r γ Pre Post) J`);
nothing else is asked of it. The queue's preconditions `QPre` need only entail the table's `Pre`
(`hPre`; `fun _ _ => .rfl` for a queue of the table's own preconditions). The judgments hold at
any hypotheses: their proofs use none (`gwp_hyp_mono`), except the worker's, which is its own
coinduction. -/

section Run

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → FProp I B GF} {r s : I}
  {N : Name → Prop} {γ : Nat} {Pre QPre : Val → Val → FProp I B GF} [∀ x a, HasRank (QPre x a) s]
  {Post : Val → Val → Val → FProp I B GF} {J : FIface I B GF} [Iface.Sub (fnIface r γ Pre Post) J]
  {q : Val} {X Y : Cfg I B GF → FProp I B GF} {Φ : Val → FProp I B GF}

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
the empty list of tokens, fork the worker, and return the queue with its handle
(`LockedQueue.init_spec_of_worker` at `taskTok γ QPre`, with the worker by `worker_spec`, at the
mask `S`, which contains `cut r` and the names of the lock). The handle mentions no interface, so
`init` may come before or after anything the tasks call. -/
theorem init_spec (hPre : ∀ x a, QPre x a ⊢ Pre x a)
    (hN : NSet.Infinite N) (hNS : NSet.Subset (nspace s N) S)
    (hrS : NSet.Subset (cut r) S) :
    iprop(∀ q, isTQ s N γ QPre q -∗ Φ q) ⊢ gwp S (dec D) J X Y E hl(v(&initV) #()) Φ := by
  refine Entails.trans ?_ (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim)
  iintro HΦ
  iapply LockedQueue.init_spec_of_worker (T := fun _ => taskTok γ QPre) hN hNS
  iintro %q #Hq
  isplitl []
  · iright
    iapply pwp_mono (Φ := fun _ => iprop(False)) (fun _ => false_elim)
    iapply worker_spec (γ := γ) (Pre := Pre) (Post := Post) hPre hNS hNS hrS
    iexact Hq
  · iapply HΦ
    iexact Hq

end Run

/-! ## Tokens are tasks of the storing queue -/

/-- **A token is a task.** A token of the table with its precondition gives the weakest
precondition of the call that the storing queue of `Examples/ProgramLogic/Library/TaskQueue.lean` stores
(`TaskQueue.taskWp`), against any interface that contains the table's, for every postcondition
of the table: the rule of calls (`pwp_fn_call`). So the two kinds of queue can be mixed. -/
theorem taskWp_of_tok [LabelGS I B GF U] {r : I} {γ : Nat} {Pre : Val → Val → FProp I B GF}
    {Post : Val → Val → Val → FProp I B GF} {J : FIface I B GF} [Iface.Sub (fnIface r γ Pre Post) J]
    {f a x : Val} :
    iprop(fnTok γ f x ∗ Pre x a) ⊢ TaskQueue.taskWp r J f a :=
  (sep_mono_right (sep_emp.2.trans (sep_mono_right (forall_intro fun _ =>
    wand_intro true_intro)))).trans (pwp_fn_call (Post := Post) (NSet.Subset.refl _))

end TokenQueue
end NoStepIndex

end

end
