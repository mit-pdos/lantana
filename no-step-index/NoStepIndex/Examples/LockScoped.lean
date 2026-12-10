import NoStepIndex.Scoped.Instance
import NoStepIndex.Examples.Lock

/-! # Locks created at run time, in the logic of scopes

TODO docstring. -/

noncomputable section

namespace NoStepIndex
namespace LockScoped
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV taskWp fits_taskWp)
open Lock (newLockV incrV isLock newLock_spec isLock_alloc acquire_spec release_spec counterRes
  fits_counterRes)

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## Scopes -/

/-- A scope: the lock instances a thread knows about, each a value and the proposition it
protects. -/
abbrev Scope (I : Type) [Rank I] (U : Type → Type) : Type := List (Val × QProp I U)

/-- Inclusion of the members of scopes. (Not an instance: `Scope I U` is a list.) -/
abbrev scopeLE (I : Type) [Rank I] (U : Type → Type) : LE (Scope I U) :=
  ⟨fun σ σ' => ∀ x ∈ σ, x ∈ σ'⟩

/-- The index of the logic: scopes, ordered by inclusion of their members. -/
abbrev scopeIndex (I : Type) [Rank I] (U : Type → Type) : BiIndex :=
  @BiIndex.mk (Scope I U) ⟨[]⟩ (scopeLE I U)
    (@Std.IsPreorder.mk _ (scopeLE I U) (fun _ _ h => h) (fun _ _ _ h₁ h₂ x hx => h₂ x (h₁ x hx)))

/-- The propositions of the logic of scopes: monotone predicates over scopes, valued in the
propositions of the tower. -/
abbrev SProp (I : Type) [Rank I] (U : Type → Type) : Type := MonPred (scopeIndex I U) (QProp I U)

/-- A configuration of the lifted judgment. -/
abbrev SCfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → SProp I U)

/-- An interface of the lifted judgment. -/
abbrev SIface (I : Type) [Rank I] (U : Type → Type) : Type :=
  Iface (SProp I U) (IName I) Exp Val

/-- A scope is below a scope that extends it. -/
theorem scope_le_cons (σ : Scope I U) (x : Val × QProp I U) :
    (scopeIndex I U).rel.le σ (x :: σ) :=
  fun _ hy => List.mem_cons_of_mem _ hy

/-- The order on scopes, unfolded. -/
theorem scope_le_iff {σ σ' : Scope I U} :
    (scopeIndex I U).rel.le σ σ' ↔ ∀ x ∈ σ, x ∈ σ' := Iff.rfl

/-! ## Knowing a lock -/

/-- `knows l P`: the value `l` is a lock protecting `P` in the current scope. -/
def knows (l : Val) (P : QProp I U) : SProp I U where
  monPred_at σ := iprop(⌜(l, P) ∈ σ⌝)
  monPred_mono h := pure_mono fun hm => h _ hm

/-- `knows l P`, at a scope. -/
theorem knows_at {l : Val} {P : QProp I U} {σ : Scope I U} :
    (knows l P).monPred_at σ = iprop(⌜(l, P) ∈ σ⌝) := rfl

/-- `knows l P` is persistent. -/
instance knows_persistent {l : Val} {P : QProp I U} : Persistent (knows l P) :=
  @MonPred.monPred_persistent _ _ _ _ fun σ =>
    inferInstanceAs (Persistent (iprop(⌜(l, P) ∈ σ⌝) : QProp I U))

/-- `knows l P` is not objective: it holds at the scope `[(l, P)]` and not at the empty scope (the
logic of the tower is consistent). So it cannot be stored in an invariant or handed to a
component whose specification holds at every scope. -/
theorem not_objective_knows (l : Val) (P : QProp I U) : ¬ Objective (knows l P) := by
  intro h
  have h₁ := h.objective_at [(l, P)] []
  rw [knows_at, knows_at] at h₁
  exact Pred.consistency ((pure_intro (List.mem_singleton_self _)).trans
    (h₁.trans (pure_elim' fun hm => nomatch hm)))

/-- An embedded proposition of the tower is objective. -/
example (Q : QProp I U) : Objective (iprop(⎡Q⎤) : SProp I U) := inferInstance

/-! ## The locks of a scope, in the base logic -/

variable (s : I) (N : Name → Prop) in
/-- The lock `x.1` of rank `s` in the namespace `N` protecting `x.2`, which fits at `s`. -/
def realOne (x : Val × QProp I U) : QProp I U :=
  iprop(∃ h : Fits s x.2, haveI : HasRank x.2 s := ⟨h⟩; isLock s N x.1 x.2)

variable (s : I) (N : Name → Prop) in
/-- The locks of the scope `σ`: every member is a lock of rank `s` in the namespace `N`
protecting a proposition that fits at `s`. -/
def real (σ : Scope I U) : QProp I U :=
  [∗list] x ∈ σ, realOne s N x

variable {s : I} {N : Name → Prop}

/-- A lock of a scope is persistent. -/
instance realOne_persistent {x : Val × QProp I U} : Persistent (realOne s N x) := by
  unfold realOne; infer_instance

/-- The locks of a scope are persistent. -/
instance real_persistent {σ : Scope I U} : Persistent (real s N σ) := by
  unfold real; infer_instance

/-- The locks of the empty scope: nothing. -/
theorem real_nil : ⊢ real (U := U) s N [] := by
  unfold real
  exact BigSepL.bigSepL_nil.2

/-- The locks of a scope with one more member. -/
theorem real_cons_iff {σ : Scope I U} {x : Val × QProp I U} :
    real s N (x :: σ) ⊣⊢ iprop(realOne s N x ∗ real s N σ) :=
  BigSepL.bigSepL_cons (Φ := fun _ y => realOne s N y)

/-- The locks of a scope give the lock of each of its members. -/
theorem real_lookup {σ : Scope I U} {l : Val} {P : QProp I U} (h : (l, P) ∈ σ) :
    real s N σ ⊢ ∃ hP : Fits s P, haveI : HasRank P s := ⟨hP⟩; isLock s N l P :=
  BigSepL.bigSepL_mem (Φ := realOne s N) h

/-- The locks of a scope are antitone in the scope: a larger scope has more locks. -/
theorem real_mono {σ σ' : Scope I U} (h : (scopeIndex I U).rel.le σ σ') :
    real s N σ' ⊢ real s N σ := by
  induction σ with
  | nil => exact Affine.affine.trans real_nil
  | cons x σ ih =>
    have hx : x ∈ σ' := h x (List.mem_cons_self ..)
    have hσ : (scopeIndex I U).rel.le σ σ' := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h₁ : real s N σ' ⊢ realOne s N x := BigSepL.bigSepL_mem (Φ := realOne s N) hx
    iintro #H
    iapply real_cons_iff.2
    isplitl []
    · iapply h₁
      iexact H
    · iapply ih hσ
      iexact H

/-- A new lock extends the locks of a scope. -/
theorem real_cons {σ : Scope I U} {l : Val} {P : QProp I U} (hP : Fits s P) :
    real s N σ ∗ (haveI : HasRank P s := ⟨hP⟩; isLock s N l P) ⊢ real s N ((l, P) :: σ) := by
  iintro ⟨Hσ, Hl⟩
  iapply real_cons_iff.2
  isplitl [Hl]
  · unfold realOne
    iexists hP
    iexact Hl
  · iexact Hσ

/-! ## The call specification of the scoped lock -/

variable (s) in
/-- The call specification of the scoped lock, in the logic of scopes: `newLock #()`, from `⎡P⎤`
for a `P` that fits at `s`, returns a lock `l` with `knows l P` (at a larger scope: the wand of the
postcondition quantifies over larger scopes); `acquire l`, from `knows l P`, returns `#()` with
`⎡P⎤`; `release l`, from `knows l P` and `⎡P⎤`, returns `#()`. It does not read the family of
weakest preconditions and does not depend on the mask. -/
def lockScopedCalls : CallSpec (SProp I U) (IName I) Exp Val where
  spec _ _ e Q := iprop(
    (∃ P : QProp I U, ⌜e = hl(v(&newLockV) #()) ∧ Fits s P⌝ ∗ ⎡P⎤ ∗ ∀ l, knows l P -∗ Q l) ∨
    (∃ (l : Val) (P : QProp I U), ⌜e = hl(v(&acquireV) v(&l))⌝ ∗ knows l P ∗
      (⎡P⎤ -∗ Q hl_val(#()))) ∨
    (∃ (l : Val) (P : QProp I U), ⌜e = hl(v(&releaseV) v(&l))⌝ ∗ knows l P ∗ ⎡P⎤ ∗
      Q hl_val(#())))
  mono _ _ _ _ _ _ := .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨(⟨%P, %h, HP, HQ⟩ | ⟨%l, %P, %h, #Hk, HQ⟩ | ⟨%l, %P, %h, #Hk, HP, HQ⟩), HQQ⟩
    · ileft
      iexists P
      isplitr
      · ipureintro; exact h
      isplitl [HP]
      · iexact HP
      · iintro %l #Hk
        iapply HQQ
        iapply HQ $$ %l Hk
    · iright; ileft
      iexists l, P
      isplitr
      · ipureintro; exact h
      isplitr
      · iexact Hk
      · iintro HP
        iapply HQQ
        iapply HQ $$ HP
    · iright; iright
      iexists l, P
      isplitr
      · ipureintro; exact h
      isplitr
      · iexact Hk
      isplitl [HP]
      · iexact HP
      · iapply HQQ $$ HQ
  not_value := by
    intro W E e Q
    iintro (⟨%P, %h, -⟩ | ⟨%l, %P, %h, -⟩ | ⟨%l, %P, %h, -⟩)
    · ipureintro; rw [h.1]; rfl
    · ipureintro; rw [h]; rfl
    · ipureintro; rw [h]; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The call specification of the scoped lock, unfolded. -/
theorem lockScopedCalls_spec {W : SCfg I U → SProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → SProp I U} :
    (lockScopedCalls s).spec W E e Q = iprop(
      (∃ P : QProp I U, ⌜e = hl(v(&newLockV) #()) ∧ Fits s P⌝ ∗ ⎡P⎤ ∗ ∀ l, knows l P -∗ Q l) ∨
      (∃ (l : Val) (P : QProp I U), ⌜e = hl(v(&acquireV) v(&l))⌝ ∗ knows l P ∗
        (⎡P⎤ -∗ Q hl_val(#()))) ∨
      (∃ (l : Val) (P : QProp I U), ⌜e = hl(v(&releaseV) v(&l))⌝ ∗ knows l P ∗ ⎡P⎤ ∗
        Q hl_val(#()))) :=
  rfl

variable (s) in
/-- The interface of the scoped lock: its calls, in any evaluation context. One static interface
for all the locks of a program, whatever their number and their propositions. -/
abbrev lockScopedIface : SIface I U := (lockScopedCalls s).iface

/-! ## The rules for clients -/

section Rules

variable {S : NSet (IName I)} {d : Label I QBase U → SProp I U} {J : SIface I U}
  {X : SCfg I U → SProp I U} {E : NSet (IName I)} {Φ : Val → SProp I U} {l : Val}
  {P : QProp I U}

/-- **Creating a lock.** Against every interface that contains the scoped lock's, over every
domain and decoder, at every mask and every coinduction hypothesis: `newLock #()` takes `⎡P⎤`, for
a `P` that fits at `s`, and returns a lock `l` with `knows l P`. -/
theorem pwp_newLock_scoped [Iface.Sub (lockScopedIface s) J] (hP : Fits s P) :
    iprop(⎡P⎤ ∗ ∀ l, knows l P -∗ Φ l) ⊢ pwp S d J X E hl(v(&newLockV) #()) Φ := by
  refine Entails.trans ?_ ((CallSpec.pwp_call (C := lockScopedCalls s)).trans
    (pwp_mono_iface Iface.Sub.le))
  rw [lockScopedCalls_spec]
  iintro ⟨HP, HΦ⟩
  ileft
  iexists P
  isplitr
  · ipureintro; exact ⟨rfl, hP⟩
  isplitl [HP]
  · iexact HP
  · iexact HΦ

/-- **Acquiring a lock.** `acquire l`, with `knows l P`, returns `#()` with `⎡P⎤`. -/
theorem pwp_acquire_scoped [Iface.Sub (lockScopedIface s) J] :
    iprop(knows l P ∗ (⎡P⎤ -∗ Φ hl_val(#()))) ⊢ pwp S d J X E hl(v(&acquireV) v(&l)) Φ := by
  refine Entails.trans ?_ ((CallSpec.pwp_call (C := lockScopedCalls s)).trans
    (pwp_mono_iface Iface.Sub.le))
  rw [lockScopedCalls_spec]
  iintro ⟨#Hk, HΦ⟩
  iright; ileft
  iexists l, P
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hk
  · iexact HΦ

/-- **Releasing a lock.** `release l`, with `knows l P` and `⎡P⎤`, returns `#()`. -/
theorem pwp_release_scoped [Iface.Sub (lockScopedIface s) J] :
    iprop(knows l P ∗ ⎡P⎤ ∗ Φ hl_val(#())) ⊢ pwp S d J X E hl(v(&releaseV) v(&l)) Φ := by
  refine Entails.trans ?_ ((CallSpec.pwp_call (C := lockScopedCalls s)).trans
    (pwp_mono_iface Iface.Sub.le))
  rw [lockScopedCalls_spec]
  iintro ⟨#Hk, HP, HΦ⟩
  iright; iright
  iexists l, P
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hk
  isplitl [HP]
  · iexact HP
  · iexact HΦ

end Rules

/-! ## Client 1: function specifications compose -/

/-- Create a counter and a lock for it: a fresh cell `c` holding `#0` and a lock protecting it;
returns the pair `(l, c)`. -/
def mkCounterV : Val := hl_val(λ _, let c := ref(#0); let l := v(&newLockV) #(); (l, c))

/-- Create two counters, each with its lock, and increment them under their locks. -/
def twoCountersV : Val := hl_val(λ _,
  let p := v(&mkCounterV) #();
  let q := v(&mkCounterV) #();
  v(&incrV) p; v(&incrV) q; v(&incrV) p)

section Counter

variable {S : NSet (IName I)} {d : Label I QBase U → SProp I U} {J : SIface I U}
  [J.Composable] {X : SCfg I U → SProp I U} {E : NSet (IName I)} {Φ : Val → SProp I U}

/-- **The specification of `mkCounter`, in the ordinary form**: from nothing, it returns a pair
`(l, c)` where `l` is a lock protecting the counter cell `c` (`knows l (counterRes c)`). -/
theorem mkCounter_spec [Iface.Sub (lockScopedIface s) J] :
    ⊢ pwp S d J ⊥ E hl(v(&mkCounterV) #()) (fun v => iprop(∃ (l : Val) (c : Loc),
      ⌜v = hl_val((&l, #c))⌝ ∗ knows l (counterRes c))) := by
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply pwp_newLock_scoped (s := s) (P := counterRes c) (fits_counterRes s c)
  isplitl [Hc]
  · iexists 0
    iexact Hc
  iintro %l #Hk
  hl_pures
  hl_value
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact Hk

/-- The counter, in the logic of scopes: with `knows l (counterRes c)`, `incr (l, c)` acquires
the lock, increments the cell and releases the lock. -/
theorem pwp_incr_scoped [Iface.Sub (lockScopedIface s) J] {l : Val} {c : Loc} :
    iprop(knows l (counterRes c) ∗ Φ hl_val(#())) ⊢ pwp S d J X E hl(v(&incrV) v((&l, #c))) Φ := by
  iintro ⟨#Hk, HΦ⟩
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire_scoped (s := s) (P := counterRes c)
  isplitr
  · iexact Hk
  iintro HP
  icases HP with ⟨%n, Hc⟩
  ihave Hc := embed_pointsTo.1 $$ Hc
  hl_pures
  iapply pwp_seq
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_release_scoped (s := s) (P := counterRes c)
  isplitr
  · iexact Hk
  isplitl [Hc]
  · iexists n + 1
    iexact Hc
  · iexact HΦ

/-- **Function specifications compose.** `twoCounters` calls `mkCounter` twice under bind, using
its specification each time (consequence: `pwp_wand`), and increments both counters under their
locks. The lock of the first counter is still known after the second call, at the larger scope:
`knows` is a monotone proposition and is framed like any other. -/
theorem twoCounters_spec [Iface.Sub (lockScopedIface s) J] :
    ⊢ pwp S d J X E hl(v(&twoCountersV) #()) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounter_spec (s := s)
  iintro %v ⟨%l₁, %c₁, %hv, #Hk₁⟩
  subst hv
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounter_spec (s := s)
  iintro %v ⟨%l₂, %c₂, %hv, #Hk₂⟩
  subst hv
  hl_pures
  iapply pwp_seq
  iapply pwp_incr_scoped (s := s)
  isplitr
  · iexact Hk₁
  hl_pures
  iapply pwp_seq
  iapply pwp_incr_scoped (s := s)
  isplitr
  · iexact Hk₂
  hl_pures
  iapply pwp_incr_scoped (s := s)
  isplitr
  · iexact Hk₁
  ipureintro; rfl

end Counter

/-! ## Client 3: the handle goes to forked threads -/

/-- Create a counter and a lock for it, and increment the counter in two forked threads and in
the main thread. -/
def mainForkV : Val := hl_val(λ _,
  let c := ref(#0);
  let l := v(&newLockV) #();
  fork(v(&incrV) (l, c));
  fork(v(&incrV) (l, c));
  v(&incrV) (l, c))

/-! ## Client 4: unboundedly many locks -/

/-- At each round: create a counter and a lock for it, fork a thread that increments it, increment
it, and start the next round. -/
def spawnerV : Val := hl_val(rec loop _ :=
  let c := ref(#0);
  let l := v(&newLockV) #();
  fork(v(&incrV) (l, c));
  v(&incrV) (l, c);
  loop #())

/-- Run the spawner. -/
def mainSpawnV : Val := hl_val(λ _, v(&spawnerV) #())

section Fork

variable {S : NSet (IName I)} {d : Label I QBase U → SProp I U} {J : SIface I U}
  [J.Composable] {X : SCfg I U → SProp I U} {E : NSet (IName I)} {Φ : Val → SProp I U}

/-- **The handle goes to forked threads.** `mainFork` creates a lock and forks two threads that
use it: the fork rule gives each forked thread propositions of the parent, here the persistent
`knows l (counterRes c)`. -/
theorem mainFork_spec [Iface.Sub (lockScopedIface s) J] :
    ⊢ pwp S d J X E hl(v(&mainForkV) #()) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply pwp_newLock_scoped (s := s) (P := counterRes c) (fits_counterRes s c)
  isplitl [Hc]
  · iexists 0
    iexact Hc
  iintro %l #Hk
  hl_pures
  iapply pwp_seq
  iapply pwp_fork
  · hl_pures
    iapply pwp_incr_scoped (s := s)
    isplitr
    · iexact Hk
    · itrivial
  hl_pures
  iapply pwp_seq
  iapply pwp_fork
  · hl_pures
    iapply pwp_incr_scoped (s := s)
    isplitr
    · iexact Hk
    · itrivial
  hl_pures
  iapply pwp_incr_scoped (s := s)
  isplitr
  · iexact Hk
  · ipureintro; rfl

/-- The coinduction hypothesis of the spawner: its call, at the mask `E`, with the
postcondition `Φ`. -/
abbrev spawnerHyp (E : NSet (IName I)) (Φ : Val → SProp I U) : SCfg I U → SProp I U := fun a =>
  iprop(⌜a = (E, hl(v(&spawnerV) #()), Φ)⌝)

/-- One round of the spawner: a lock created, a forked user of it, and the next round as the
coinduction hypothesis (after the pure step of the sequence). -/
theorem spawnerHyp_pwp [Iface.Sub (lockScopedIface s) J] (a : SCfg I U) :
    spawnerHyp E Φ a ⊢ pwp S d J (spawnerHyp E Φ) a.1 a.2.1 a.2.2 := by
  iintro %ha
  subst ha
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply pwp_newLock_scoped (s := s) (P := counterRes c) (fits_counterRes s c)
  isplitl [Hc]
  · iexists 0
    iexact Hc
  iintro %l #Hk
  hl_pures
  iapply pwp_seq
  iapply pwp_fork
  · hl_pures
    iapply pwp_incr_scoped (s := s)
    isplitr
    · iexact Hk
    · itrivial
  hl_pures
  hl_bind
  iapply pwp_incr_scoped (s := s)
  isplitr
  · iexact Hk
  hl_pure
  iapply pwp_pure_reshape_coind trivial
  ipureintro; rfl

/-- **Unboundedly many locks.** The spawner creates a lock at each round, at a larger scope each
time, and forks a user of it (parameterized coinduction, `pwp_pcoind`). It does not return. -/
theorem spawner_spec [Iface.Sub (lockScopedIface s) J] :
    ⊢ pwp S d J ⊥ E hl(v(&spawnerV) #()) Φ := by
  iapply pwp_pcoind (spawnerHyp_pwp (s := s) (S := S) (d := d) (J := J) (E := E) (Φ := Φ))
  ipureintro; rfl

/-- The main program of the spawner. -/
theorem mainSpawn_spec [Iface.Sub (lockScopedIface s) J] :
    ⊢ pwp S d J X E hl(v(&mainSpawnV) #()) Φ := by
  hl_rec
  iapply pwp_of_bot
  iapply spawner_spec (s := s)

end Fork

/-! ## Client 2: a resource of the rank of the code that uses the lock -/

/-- The task that does nothing. -/
def noopV : Val := hl_val(λ _, #())

/-- Store the task `t` in a fresh cell `c` and create a lock for the cell; returns `(l, c)`. -/
def mkSlotV : Val := hl_val(λ t, let c := ref(t); let l := v(&newLockV) #(); (l, c))

/-- On `(l, c)`: take the task out of the cell `c` under the lock `l`, store `noop` in its place,
and run the task taken. -/
def runSlotV : Val := hl_val(λ p,
  v(&acquireV) (fst(p));
  let t := !(snd(p));
  snd(p) ← (v(&noopV), #());
  v(&releaseV) (fst(p));
  (fst(t)) (snd(t)))

/-- On a task `t`: store it in a slot with a lock (`mkSlot`, under bind), and run the slot in a
forked thread and in the main thread. -/
def mainSlotV : Val := hl_val(λ t,
  let p := v(&mkSlotV) t;
  fork(v(&runSlotV) p);
  v(&runSlotV) p)

section Slot

variable [InvGS I QBase U]

variable (s) in
/-- The resource of a slot: the cell `c` holds a task `(f, a)` that is safe to run at the level
`s` (a closed judgment of the level `s`, `taskWp s ∅ f a`). It has the rank `s` of the code that
uses the lock, and it is in no table. -/
def slotRes (c : Loc) : QProp I U :=
  iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp s (∅ : QIface I U) f a)

/-- The resource of a slot fits at `s`. -/
theorem fits_slotRes {c : Loc} : Fits s (slotRes (U := U) s c) :=
  Fits.exists fun _ => Fits.exists fun _ => (fits_pointsTo s c _).sep (fits_taskWp _ _)

/-- The resource of a slot gives a task in the cell. -/
theorem slotRes_elim {c : Loc} :
    slotRes (U := U) s c ⊢
      iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp s (∅ : QIface I U) f a) :=
  .rfl

/-- A task in the cell gives the resource of a slot. -/
theorem slotRes_intro {c : Loc} {f a : Val} :
    c ↦ hl_val((&f, &a)) ∗ taskWp s (∅ : QIface I U) f a ⊢ slotRes (U := U) s c := by
  unfold slotRes
  iintro ⟨Hc, Hwp⟩
  iexists f, a
  isplitl [Hc]
  · iexact Hc
  · iexact Hwp

/-- `noop` is a task at every level. -/
theorem noop_taskWp {a : Val} : ⊢ taskWp s (∅ : QIface I U) noopV a := by
  hl_rec
  hl_value
  itrivial

variable {S : NSet (IName I)} {d : Label I QBase U → SProp I U} {J : SIface I U}
  [J.Composable] {X : SCfg I U → SProp I U} {E : NSet (IName I)} {Φ : Val → SProp I U}

/-- **Creating the lock of a slot, at run time, in a function.** `mkSlot (f, a)`, with the base
judgment of the task embedded, returns `(l, c)` with `knows l (slotRes s c)`: a lock protecting
a proposition that contains a judgment of the level `s`. -/
theorem mkSlot_spec [Iface.Sub (lockScopedIface s) J] {f a : Val} :
    iprop(⎡taskWp s (∅ : QIface I U) f a⎤) ⊢
      pwp S d J ⊥ E hl(v(&mkSlotV) v((&f, &a))) (fun v => iprop(∃ (l : Val) (c : Loc),
        ⌜v = hl_val((&l, #c))⌝ ∗ knows l (slotRes s c))) := by
  iintro Hwp
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply pwp_newLock_scoped (s := s) (P := slotRes s c) fits_slotRes
  isplitl [Hc Hwp]
  · iapply embed_mono slotRes_intro
    isplitl [Hc]
    · iexact Hc
    · iexact Hwp
  iintro %l #Hk
  hl_pures
  hl_value
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact Hk

/-- **Running a slot at the level `s`.** With `knows l (slotRes s c)`, `runSlot (l, c)` takes the
task out under the lock, puts `noop` back, and runs the task: its base judgment, embedded
(`pwp_embed_closed`), is a judgment of the logic of scopes at the level `s`. -/
theorem runSlot_spec [Iface.Sub (lockScopedIface s) J] {l : Val} {c : Loc} :
    knows l (slotRes s c) ⊢ pwp (cut s) (liftDec (dec InvGS.interp)) J X (cut s)
      hl(v(&runSlotV) v((&l, #c))) (fun _ => iprop(True)) := by
  iintro #Hk
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire_scoped (s := s) (P := slotRes s c)
  isplitr
  · iexact Hk
  iintro HS
  ihave HS := embed_mono slotRes_elim $$ HS
  icases HS with ⟨%f, %a, Hc, Hwp⟩
  ihave Hc := embed_pointsTo.1 $$ Hc
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_release_scoped (s := s) (P := slotRes s c)
  isplitr
  · iexact Hk
  have hnoop : ⊢ (iprop(⎡taskWp s (∅ : QIface I U) noopV hl_val(#())⎤) : SProp I U) :=
    (embed_emp_valid _).2 noop_taskWp
  isplitl [Hc]
  · iapply embed_mono slotRes_intro
    isplitl [Hc]
    · iexact Hc
    · iapply hnoop
  hl_pures
  iapply pwp_wand
  isplitl [Hwp]
  · iapply pwp_of_empty
    iapply pwp_embed_closed (Φ := fun _ => iprop(True))
    iexact Hwp
  · iintro %v -
    itrivial

/-- **The slot, end to end.** `mainSlot (f, a)` creates the slot and its lock in a function called
under bind, and runs the slot in a forked thread and in the main thread. -/
theorem mainSlot_spec [Iface.Sub (lockScopedIface s) J] {f a : Val} :
    iprop(⎡taskWp s (∅ : QIface I U) f a⎤) ⊢ pwp (cut s) (liftDec (dec InvGS.interp)) J X (cut s)
      hl(v(&mainSlotV) v((&f, &a))) (fun _ => iprop(True)) := by
  iintro Hwp
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl [Hwp]
  · iapply mkSlot_spec (s := s)
    iexact Hwp
  iintro %v ⟨%l, %c, %hv, #Hk⟩
  subst hv
  hl_pures
  iapply pwp_seq
  iapply pwp_fork
  · hl_pures
    iapply runSlot_spec (s := s)
    iexact Hk
  hl_pures
  iapply runSlot_spec (s := s)
  iexact Hk

end Slot

end LockScoped
end NoStepIndex

end
