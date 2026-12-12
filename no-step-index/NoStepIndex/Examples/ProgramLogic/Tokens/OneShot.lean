module

public import NoStepIndex.Examples.ProgramLogic.Tokens.Closures
public import NoStepIndex.Examples.ProgramLogic.Library.LockedQueue
public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueClient

/-! # A queue of one-shot tasks: tasks that own what they run

The closures table of `Examples/ProgramLogic/Tokens/Closures.lean` stores, for each persistent entry, the body's
judgment under `□`: a body that owns a resource cannot be registered there, and a first-order
precondition of the table (or of a queue of tokens, `Examples/ProgramLogic/Tokens/TokenQueue.lean`) holds only
resources of the rank of the preconditions. The same table has **one-shot entries**
(`Closures.fnCreateOnce`, `Closures.fnCallOnce`): an entry holds, in its slot of the master
invariant (`Closures.fnBodyOnce`), the body's judgment at the level `r` of the table, *not*
persistently, or the entry's ticket; creation registers the judgment at a fresh key and returns the
entry's token and ticket (`Closures.pwp_fn_create_once`); a call gives the ticket, takes the
judgment and runs it (`Closures.pwp_fn_call_once`), once: the ticket is exclusive
(`Closures.fnTkt_exclusive`). Token and ticket have rank zero, whatever the body owns.

This is the kernel's store (`Kernel/Store.lean`) with the table as its memory: a slot holds a
record (here the judgment) or a token (here the ticket), and the two are exchanged by exclusivity.
The record is a judgment of the client's own level, so it may own anything a client at that level
owns, the handles of invariants and locks of lower rank and other judgments included.

Here the queue on a lock of `Examples/ProgramLogic/Library/LockedQueue.lean` holds one-shot tasks: an element is
a pair `(f, a)` with the token and the ticket of a one-shot entry of `f` and the precondition of the
call.

    onceTask γ Pre t  := ∃ f a x n, ⌜t = (f, a)⌝ ∗ fnTokOnce γ f x n ∗ fnTkt γ f x n ∗ Pre x a
    isOQ s N γ Pre q  := LockedQueue.isQueue s N q (onceTask γ Pre)

The programs are those of the task queue (`putV`, `takeV`, `runTaskV`, `workerV`, `initV`). The
queue's content has the rank `s` of the preconditions (`hasRank_oqContent`) whatever the tasks
own: what they own is in the table, at the level `r`.

## What is shown

* `put_spec`, `take_spec`: by the handle, against every interface (`LockedQueue.put_spec`,
  `LockedQueue.take_spec` at `onceTask γ Pre`).
* `runTask_spec`, `worker_spec`, `init_spec`: take a task out and call it once
  (`pwp_fn_call_once`: the ticket goes back to the table), the worker loop by coinduction, the
  creation of the queue with its worker; against every interface that contains the table's.
* `submit_spec`, **the generic rule**: for **every** resource `R`, the expression
  `put q (rec f y := body, a)` creates a one-shot entry whose body is the judgment the client
  derives from `R` and puts its task into the queue. Nothing is asked of `R`: the slot stores the
  judgment, which fits at the level `r` whatever it owns (`Closures.fits_fnBodyOnce`).
* `mainO_spec`, `mainO_safe`: a closed program whose task owns a stored judgment: the judgment of
  a plain closure `k`, not registered, that owns the private cell `c` (`k_spec`). The judgment has
  the rank `1` of the table's level (`ranks`); it cannot be in a precondition of the queue (rank
  `0`), and, owning `c`, not under the `□` of a persistent entry. One link: `fn_adequacy`.

## What one-shot entries cannot do

* **No re-arming.** A call leaves the ticket in the slot for ever (`fnCallOnce_implements`); the
  caller has no ticket left, and a second ticket of the same entry is contradictory
  (`Closures.fnTkt_exclusive`). No rule puts a new judgment into a used slot: the operations of the
  table are its call specifications, and each is tied to a program step (creation of a closure,
  call of a closure); there is no ghost operation on the master invariant, which the client does
  not own. To run code again, the client creates a new closure: a new entry at a fresh key
  (`exists_onceKey_not_mem`). Keys are never reclaimed.
* **The level of the table bounds what a body owns and uses.** The stored judgment is
  `pwpAt r J ⊥ (cut r) …`: it fits at `r` and runs at the mask `cut r`, so it opens invariants of
  rank below `r` only (the handles it uses have rank at most `r`), and it cannot open the master
  invariant (rank `Rank.succ r`): it calls the table through its interface. A lock or invariant of
  rank `r` or more (a handle of rank above `r`) cannot be opened by a body; using it needs a table
  at a higher level, and the client then runs at that level.
* **The queue's handle and the table.** A body that uses the queue opens the queue's lock, of rank
  `s`: it needs `s < r` (`nspace_subset_cut`); the handle `isOQ s …` has rank `Rank.succ s` (at
  most `r` at the ranks `Nat`). The rank `s` of the queue is that of the preconditions, not of what
  the tasks own; so the queue stays at rank `0` with first-order preconditions while the tasks own
  judgments of the table's level (`ranks`). Conversely, a queue whose elements held the judgments
  themselves (the storing queue of `Examples/ProgramLogic/Library/TaskQueue.lean`) has the rank of the judgments.

Everything is stated at any base `B` with a heap and a registry of values (`FProp I B GF`, the
setting of `Examples/ProgramLogic/Tokens/ClosuresSpec.lean`), except `mainO_safe`, at the base
`FBase` of `fn_adequacy`.
-/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace OneShot
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FProp Cfg FIface fnTokOnce fnTkt fnIface pwp_fn_create_once pwp_fn_call_once
  TableFits truePre truePost fn_adequacy)
open TaskQueue (putV takeV runTaskV workerV initV waitV flagInv wait_spec)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The content of the queue: tokens and tickets -/

section Defs

variable (γ : Nat) (Pre : Val → Val → FProp I B GF)

/-- A one-shot task in the queue: a pair `(f, a)` where `f` is registered at a one-shot entry `x`
with the ticket name `n` of the table (`fnTokOnce γ f x n` and the ticket `fnTkt γ f x n`, rank
zero) and the precondition `Pre x a` of the call holds. -/
abbrev onceTask (t : Val) : FProp I B GF :=
  iprop(∃ f a x n : Val, ⌜t = hl_val((&f, &a))⌝ ∗ fnTokOnce γ f x n ∗ fnTkt γ f x n ∗ Pre x a)

/-- The content of the queue while its lock is free: the cell `c` holds a list of one-shot tasks
(`LockedQueue.content` at the element predicate `onceTask γ Pre`). -/
abbrev oqContent (c : Loc) : FProp I B GF :=
  LockedQueue.content (onceTask γ Pre) c

variable {γ Pre} {s : I}

/-- The content of the queue has the rank `s` of the preconditions, whatever the tasks own. -/
instance hasRank_oqContent [∀ x a, HasRank (Pre x a) s] (c : Loc) :
    HasRank (oqContent γ Pre c) s :=
  inferInstance

end Defs

/-- The queue `q` of one-shot tasks of the registry `γ` with the preconditions `Pre`: a lock of
rank `s` in the namespace `N` that protects the content (`LockedQueue.isQueue` at the element
predicate `onceTask γ Pre`). Persistent, of rank `Rank.succ s`. -/
abbrev isOQ (s : I) (N : Name → Prop) (γ : Nat) (Pre : Val → Val → FProp I B GF)
    [∀ x a, HasRank (Pre x a) s] (q : Val) : FProp I B GF :=
  LockedQueue.isQueue s N q (onceTask γ Pre)

/-- With preconditions of rank zero, the content has rank zero and the handle rank one. -/
example {γ : Nat} {Pre : Val → Val → FProp I B GF} [∀ x a, HasRank (Pre x a) Rank.zero]
    (N : Name → Prop) (c : Loc) (q : Val) :
    HasRank (oqContent γ Pre c) Rank.zero ∧
      HasRank (isOQ Rank.zero N γ Pre q) (Rank.succ Rank.zero) :=
  ⟨inferInstance, inferInstance⟩

/-! ## `put` and `take` -/

section Ops

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → FProp I B GF} {s : I}
  {N : Name → Prop} {γ : Nat} {Pre : Val → Val → FProp I B GF} [∀ x a, HasRank (Pre x a) s]
  {q : Val} {J : FIface I B GF} {X Y : Cfg I B GF → FProp I B GF} {Φ : Val → FProp I B GF}

/-- **`put`**, against every interface and at any hypotheses: the token and the ticket of the
one-shot entry `x` of `f` with the ticket name `n`, with the precondition `Pre x a`, are a task
`(f, a)` (`onceTask`), pushed by `LockedQueue.put_spec`. -/
theorem put_spec (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    {f a x n : Val} :
    iprop(isOQ s N γ Pre q ∗ fnTokOnce γ f x n ∗ fnTkt γ f x n ∗ Pre x a ∗ Φ hl_val(#())) ⊢
      gwp S (dec D) J X Y E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  iintro ⟨#Hq, #Htok, Htkt, HP, HΦ⟩
  iapply LockedQueue.put_spec hNS hNE
  isplitl []
  · iexact Hq
  isplitl [Htkt HP]
  · iexists f, a, x, n
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Htok
    isplitl [Htkt]
    · iexact Htkt
    · iexact HP
  · iexact HΦ

variable (γ Pre) in
/-- The postcondition of `take`: the queue was empty, or a task `t` comes out with its token, its
ticket and its precondition (`LockedQueue.takePost` at `onceTask γ Pre`). -/
abbrev takePost (v : Val) : FProp I B GF :=
  LockedQueue.takePost (onceTask γ Pre) v

/-- **`take`**, against every interface and at any hypotheses (`LockedQueue.take_spec` at
`onceTask γ Pre`). -/
theorem take_spec (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E) :
    iprop(isOQ s N γ Pre q ∗ ∀ v, takePost γ Pre v -∗ Φ v) ⊢
      gwp S (dec D) J X Y E hl(v(&takeV) v(&q)) Φ :=
  LockedQueue.take_spec hNS hNE

end Ops

/-! ## `runTask`, the worker, `init`

These call a one-shot entry, so the interface contains the table's. The queue's preconditions
`QPre` need only entail the table's `Pre` (`hPre`). -/

section Run

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → FProp I B GF} {r s : I}
  {N : Name → Prop} {γ : Nat} {Pre QPre : Val → Val → FProp I B GF} [∀ x a, HasRank (QPre x a) s]
  {Post : Val → Val → Val → FProp I B GF} {J : FIface I B GF} [Iface.Sub (fnIface r γ Pre Post) J]
  {q : Val} {X Y : Cfg I B GF → FProp I B GF} {Φ : Val → FProp I B GF}

/-- **`runTask`**: take a task out (`take_spec`) and call it once (`pwp_fn_call_once`, which
gives the ticket back to the table and runs the stored judgment), at a mask that contains
`cut r`. The result is `#()` (the queue was empty) or a value of the postcondition of the call. -/
theorem runTask_spec (hPre : ∀ x a, QPre x a ⊢ Pre x a)
    (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    (hrE : NSet.Subset (cut r) E) :
    iprop(isOQ s N γ QPre q ∗ (Φ hl_val(#()) ∧ ∀ x a v, Post x a v -∗ Φ v)) ⊢
      gwp S (dec D) J X Y E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim)
  iintro ⟨#Hq, HΦ⟩
  hl_rec
  hl_bind
  iapply take_spec hNS hNE
  isplitr
  · iexact Hq
  iintro %v (%hv | ⟨%t, %hv, ⟨%f, %a, %x, %n, %ht, #Htok, Htkt, HP⟩⟩)
  · subst hv
    hl_pures
    hl_value
    icases HΦ with ⟨HΦ, -⟩
    iexact HΦ
  · subst hv ht
    hl_pures
    iapply pwp_fn_call_once (r := r) (γ := γ) (Pre := Pre) (Post := Post) hrE
    isplitr
    · iexact Htok
    isplitl [Htkt]
    · iexact Htkt
    isplitl [HP]
    · iapply hPre $$ HP
    · iintro %w HPost
      icases HΦ with ⟨-, HΦ⟩
      iapply HΦ $$ HPost

include Post in
/-- **The worker** runs the tasks of the queue, each once, for ever (postcondition `False`), at a
mask that contains `cut r` and the names of the queue's lock, by coinduction
(`gwp_cofix_indexed`), as the worker of the queue of tokens (`TokenQueue.worker_spec`). -/
theorem worker_spec (hPre : ∀ x a, QPre x a ⊢ Pre x a)
    (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    (hrE : NSet.Subset (cut r) E) :
    isOQ s N γ QPre q ⊢ gwp S (dec D) J X Y E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  refine gwp_cofix_indexed (A := Unit) (I := fun _ => isOQ s N γ QPre q) (E := fun _ => E)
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
/-- **`init`**: allocate the queue over the empty list of one-shot tasks, fork the worker
(`worker_spec`), and return the queue with its handle (`LockedQueue.init_spec_of_worker` at
`onceTask γ QPre`). -/
theorem init_spec (hPre : ∀ x a, QPre x a ⊢ Pre x a)
    (hN : NSet.Infinite N) (hNS : NSet.Subset (nspace s N) S)
    (hrS : NSet.Subset (cut r) S) :
    iprop(∀ q, isOQ s N γ QPre q -∗ Φ q) ⊢ gwp S (dec D) J X Y E hl(v(&initV) #()) Φ := by
  refine Entails.trans ?_ (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim)
  iintro HΦ
  iapply LockedQueue.init_spec_of_worker (T := fun _ => onceTask γ QPre) hN hNS
  iintro %q #Hq
  isplitl []
  · iright
    iapply pwp_mono (Φ := fun _ => iprop(False)) (fun _ => false_elim)
    iapply worker_spec (γ := γ) (Pre := Pre) (Post := Post) hPre hNS hNS hrS
    iexact Hq
  · iapply HΦ
    iexact Hq

end Run

/-! ## The generic rule: a task that owns `R` -/

section Submit

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → FProp I B GF} {r s : I}
  {N : Name → Prop} {γ : Nat} {Pre QPre : Val → Val → FProp I B GF} [∀ x a, HasRank (QPre x a) s]
  {Post : Val → Val → Val → FProp I B GF} {J : FIface I B GF} [Iface.Sub (fnIface r γ Pre Post) J]
  {q : Val} {X : Cfg I B GF → FProp I B GF} {Φ : Val → FProp I B GF}

/-- **Submitting a task that owns `R`**, for every resource `R`. The expression
`put q (rec f y := body, a)` creates a one-shot entry of the table at the entry `x`
(`pwp_fn_create_once`), whose body is the judgment the client derives from `R` (at every argument
`a'`, from `Pre x a'`, at the level of the table: the mask `cut r`), and puts the new task, the
token and the ticket of the entry with the precondition `QPre x a` of the queue, into the queue
(`put_spec`). Nothing is asked of `R`: what the slot stores is the judgment, which fits at the
level `r` whatever it owns (`Closures.fits_fnBodyOnce`); the queue's element has the rank `s` of
`QPre`. When the worker takes the task, the judgment runs, once (`runTask_spec`). -/
theorem submit_spec (hNS : NSet.Subset (nspace s N) S) (hNE : NSet.Subset (nspace s N) E)
    {R : FProp I B GF} {f y : Binder} {body : Exp} {x a : Val} :
    iprop(isOQ s N γ QPre q ∗ R ∗
        (R -∗ ∀ a', Pre x a' -∗ pwp S (dec D) J ⊥ (cut r)
          ((body.subst f (Val.rec_ f y body)).subst y a') (Post x a')) ∗
        QPre x a ∗ Φ hl_val(#())) ⊢
      pwp S (dec D) J X E hl(v(&putV) v(&q) (&(Exp.rec_ f y body), v(&a))) Φ := by
  iintro ⟨#Hq, HR, Hbody, HP, HΦ⟩
  hl_bind
  iapply pwp_fn_create_once (r := r) (γ := γ) (Pre := Pre) (Post := Post) (x := x)
  isplitl [HR Hbody]
  · iapply Hbody $$ HR
  iintro %n #Htok Htkt
  hl_pure
  iapply put_spec hNS hNE
  isplitr
  · iexact Hq
  isplitr
  · iexact Htok
  isplitl [Htkt]
  · iexact Htkt
  isplitl [HP]
  · iexact HP
  · iexact HΦ

end Submit

/-! ## A closed program: a task that owns a stored judgment -/

/-- The plain closure of the main program once the flag `x` and the private cell `c` are known:
it sets `c` to `1` and copies `c` into the flag. It is not registered in the table: its judgment
(`k_spec`) is owned by the one-shot task that calls it. -/
abbrev kV (x c : Loc) : Val := hl_val(λ _, #c ← #1; #x ← !#c)

/-- The main program: create the queue and its worker, the flag `x` and the private cell `c`,
the plain closure `k`, and submit the one-shot task `λ _, k #()`, which owns the judgment of
`k #()`; wait for the flag. -/
def mainOV : Val := hl_val(λ _,
  let q := v(&initV) #();
  let x := ref(#0);
  let c := ref(#0);
  let k := (λ _, c ← #1; x ← !c);
  v(&putV) q ((λ _, k #()), #());
  v(&waitV) x)

section Main

variable [LabelGS I B GF U] {r : I} {γ : Nat} {N : Name → Prop} {J : FIface I B GF}

omit [TokenIn Val B] in
/-- **The stored judgment**: from the flag's invariant and the private cell `c ↦ #0`, the
judgment of `k #()` at the level `r`. It owns `c`: it is not persistent. -/
theorem k_spec (hr : Rank.zero < r) {x c : Loc} :
    iprop(flagInv N x ∗ c ↦ hl_val(#0)) ⊢
      pwpAt r J ⊥ (cut r) hl(v(&(kV x c)) #()) (fun _ => iprop(True)) := by
  have h0 : NSet.Subset (nspace Rank.zero N) (cut r) := nspace_subset_cut hr
  iintro ⟨#Hx, Hc⟩
  hl_rec
  hl_bind
  iapply gwp_store $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  imod invP_acc_level hr h0 $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
  iapply gwp_store $$ Hv
  iintro Hv
  imod Hclose $$ [Hv]
  · iexists _
    iexact Hv
  imodintro
  itrivial

/-- **The main program, one client of the table**: the queue and its worker first
(`init_spec`), then the flag and the cell; the plain closure `k` is made by a pure step (it is not
registered); the one-shot task `λ _, k #()` is created and put into the queue (`submit_spec`) with
the resource `R`, the judgment of `k #()` (`k_spec`), which owns `c`; `wait` returns the flag once
it is `1`. -/
theorem mainO_spec (hr : Rank.zero < r) (hN : NSet.Infinite N) :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ truePre truePost) ⊥ (cut r) hl(v(&mainOV) #())
      (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  have h0 : NSet.Subset (nspace Rank.zero N) (cut r) := nspace_subset_cut hr
  hl_rec
  hl_bind
  iapply init_spec (r := r) (s := Rank.zero) (N := N) (γ := γ) (Pre := truePre)
    (QPre := truePre) (Post := truePost) (fun _ _ => .rfl) hN h0 (NSet.Subset.refl _)
  iintro %q #Hq
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  imod invP_alloc_level (E := cut r) (P := iprop(∃ v : Val, x ↦ v)) hr hN $$ [Hx] with #Hflag
  · iexists _
    iexact Hx
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures_to_closure
  hl_pure
  hl_pures_to_closure
  iapply pwp_seq
  iapply submit_spec (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (x := hl_val(#()))
    (R := pwpAt r (fnIface r γ truePre truePost) ⊥ (cut r) hl(v(&(kV x c)) #())
      (fun _ => iprop(True))) h0 h0
  isplitr
  · iexact Hq
  isplitl [Hc]
  · iapply k_spec hr
    isplitr
    · iexact Hflag
    · iexact Hc
  isplitl []
  · iintro HR %a' -
    hl_norm
    iexact HR
  isplitr
  · itrivial
  hl_pures_to_closure
  iapply wait_spec h0 $$ Hflag

end Main

/-! ## The ranks and the closed program -/

/-- **The ranks**, at the ranks `Nat`: the queue's element, its content and its precondition have
rank `0`, its handle rank `1`; the judgment the task owns (the resource `R` of `mainO_spec`) fits
at the level `1` of the table, which fits at `1`. -/
theorem ranks [LabelGS Nat B (Over NoLabels RegF) NoLabels] (γ : Nat) (N : Name → Prop)
    (t q : Val) (x c l : Loc) :
    HasRank (onceTask (I := Nat) (B := B) (GF := Over NoLabels RegF) γ truePre t) 0 ∧
      HasRank (oqContent (I := Nat) (B := B) (GF := Over NoLabels RegF) γ truePre l) 0 ∧
      HasRank (isOQ (I := Nat) (B := B) (GF := Over NoLabels RegF) (U := NoLabels) 0 N γ
        truePre q) 1 ∧
      Fits 1 (pwpAt 1 (fnIface (B := B) (GF := Over NoLabels RegF) 1 γ truePre truePost) ⊥
        (cut 1) hl(v(&(kV x c)) #()) (fun _ => iprop(True))) ∧
      TableFits 1 (truePre (I := Nat) (B := B) (GF := Over NoLabels RegF)) truePost :=
  ⟨inferInstance, inferInstance, inferInstance,
    fits_pwpAt (fun σ => fits_heapInterp 1 (heapOf σ)) (fun _ => fits_true 1)
      (NSet.Subset.refl _) (fun _ => fits_true 1), inferInstance⟩

/-- **The closed program is safe**: from the empty heap, no thread of any reachable configuration
of `mainO ()` (the main thread, the worker, and the one-shot task it runs) is stuck, and a value
returned by the main thread is `1`. One link: `fn_adequacy`, the table at the level `1`, the
program at the level `2`. -/
theorem mainO_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainOV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) :=
  fn_adequacy (r := 1) truePre truePost (φ := fun v => v = hl_val(#1))
    (mainO_spec (N := fun _ => True) Nat.zero_lt_one NSet.infinite_univ) es' σ' hsteps

end OneShot
end NoStepIndex

end

end
