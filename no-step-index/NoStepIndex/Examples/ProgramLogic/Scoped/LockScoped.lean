module

public import NoStepIndex.HeapLang.Scoped
public import NoStepIndex.Examples.ProgramLogic.Library.Lock

/-! # Locks created at run time, in the logic of scopes

The judgment at the logic of monotone predicates (`NoStepIndex/ProgramLogic/Scoped/Instance.lean`), indexed
by *scopes*: lists of pairs `(l, P)` of a lock value and the proposition it protects, ordered by
inclusion of their members. One static interface serves every lock of a program, however many
are created at run time and whatever they protect.

* **Knowing a lock.** `knows l P` holds at a scope that contains `(l, P)`. It is persistent and
  monotone, and it is *not* objective (`not_objective_knows`): it cannot be put in an invariant or
  handed to a component that must hold at every scope. Embedded propositions `⎡Q⎤` are objective.
* **The locks of a scope.** `real s N σ` (base logic): every member of `σ` is a lock of rank `s`
  in the namespace `N` (`isLock`) protecting a proposition that fits at `s`. Persistent,
  antitone in the scope (`real_mono`), extended by a new lock (`real_cons`).
* **The static call specification** `lockScopedCalls s`: `newLock #()` takes `⎡P⎤` for a `P` that
  fits at `s` and returns `l` with `knows l P` (at a larger scope); `acquire l`, with
  `knows l P`, returns `⎡P⎤`; `release l`, with `knows l P` and `⎡P⎤`, returns. Its interface is
  `lockScopedIface s`; the client rules (`pwp_newLock_scoped`, `pwp_acquire_scoped`,
  `pwp_release_scoped`) hold against every interface that contains it.
* **Clients**, verified with the ordinary rules of the judgment only: a function `mkCounter` that
  creates a lock, called twice under bind (`twoCounters_spec`); a slot holding a task whose
  resource is a judgment of the level `s`, created by a function (`mkSlot_spec`, `runSlot_spec`,
  `mainSlot_spec`); a lock handed to two forked threads (`mainFork_spec`); and a spawner that
  creates unboundedly many locks, by parameterized coinduction (`spawner_spec`).
* **Linking, directly.** `pwp_scoped_link`: the lifted judgment of a client at a scope `σ` whose
  locks exist (`real s N σ`) is the closed base judgment of the client at the level `b > s`. It is
  proved by coinduction in the base logic, over the configurations of the client at some scope
  whose locks exist and the configurations inside a call of the lock (bind, by hand); a call of
  `newLock` allocates the lock invariant and continues at the extended scope. Closed safety of the
  forking client and of the spawner follows by adequacy (`mainFork_safe`, `mainSpawn_safe`).

The propositions of the tower are `QProp I B GF`
(`Examples/ProgramLogic/Library/TaskQueueCode.lean`) over any base `B` that has a heap, and so are
the scopes and the propositions of the logic of scopes (`Scope I B GF`, `SProp I B GF`). The
closed-world statements fix the base `QBase`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace LockScoped
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV noopV taskWp noop_taskWp)
open Lock (newLockV incrV isLock newLock_spec isLock_alloc acquire_spec release_spec counterRes
  fits_counterRes)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## Scopes -/

/-- A scope: the lock instances a thread knows about, each a value and the proposition it
protects. -/
abbrev Scope (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type := List (Val × QProp I B GF)

/-- Inclusion of the members of scopes. (Not an instance: `Scope I B GF` is a list.) -/
abbrev scopeLE (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : LE (Scope I B GF) :=
  ⟨fun σ σ' => ∀ x ∈ σ, x ∈ σ'⟩

/-- The index of the logic: scopes, ordered by inclusion of their members. -/
abbrev scopeIndex (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : BiIndex :=
  @BiIndex.mk (Scope I B GF) ⟨[]⟩ (scopeLE I B GF)
    (@Std.IsPreorder.mk _ (scopeLE I B GF) (fun _ _ h => h)
      (fun _ _ _ h₁ h₂ x hx => h₂ x (h₁ x hx)))

/-- The propositions of the logic of scopes: monotone predicates over scopes, valued in the
propositions of the tower. -/
abbrev SProp (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type := MonPred (scopeIndex I B GF) (QProp I B GF)

/-- A configuration of the lifted judgment. -/
abbrev SCfg (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type :=
  NSet (IName I) × Exp × (Val → SProp I B GF)

/-- An interface of the lifted judgment. -/
abbrev SIface (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type :=
  Iface (SProp I B GF) (IName I) Exp Val

omit [HeapIn Loc (Option Val) B] in
/-- A scope is below a scope that extends it. -/
theorem scope_le_cons (σ : Scope I B GF) (x : Val × QProp I B GF) :
    (scopeIndex I B GF).rel.le σ (x :: σ) :=
  fun _ hy => List.mem_cons_of_mem _ hy

omit [HeapIn Loc (Option Val) B] in
/-- The order on scopes, unfolded. -/
theorem scope_le_iff {σ σ' : Scope I B GF} :
    (scopeIndex I B GF).rel.le σ σ' ↔ ∀ x ∈ σ, x ∈ σ' := Iff.rfl

/-! ## Knowing a lock -/

/-- `knows l P`: the value `l` is a lock protecting `P` in the current scope. -/
def knows (l : Val) (P : QProp I B GF) : SProp I B GF where
  monPred_at σ := iprop(⌜(l, P) ∈ σ⌝)
  monPred_mono h := pure_mono fun hm => h _ hm

omit [HeapIn Loc (Option Val) B] in
/-- `knows l P`, at a scope. -/
theorem knows_at {l : Val} {P : QProp I B GF} {σ : Scope I B GF} :
    (knows l P).monPred_at σ = iprop(⌜(l, P) ∈ σ⌝) := rfl

/-- `knows l P` is persistent. -/
instance knows_persistent {l : Val} {P : QProp I B GF} : Persistent (knows l P) :=
  @MonPred.monPred_persistent _ _ _ _ fun σ =>
    inferInstanceAs (Persistent (iprop(⌜(l, P) ∈ σ⌝) : QProp I B GF))

omit [HeapIn Loc (Option Val) B] in
/-- `knows l P` is not objective: it holds at the scope `[(l, P)]` and not at the empty scope (the
logic of the tower is consistent). So it cannot be stored in an invariant or handed to a
component whose specification holds at every scope. -/
theorem not_objective_knows (l : Val) (P : QProp I B GF) : ¬ Objective (knows l P) := by
  intro h
  have h₁ := h.objective_at [(l, P)] []
  rw [knows_at, knows_at] at h₁
  exact Pred.consistency ((pure_intro (List.mem_singleton_self _)).trans
    (h₁.trans (pure_elim' fun hm => nomatch hm)))

/-- An embedded proposition of the tower is objective. -/
example (Q : QProp I B GF) : Objective (iprop(⎡Q⎤) : SProp I B GF) := inferInstance

/-! ## The locks of a scope, in the base logic -/

variable (s : I) (N : Name → Prop) in
/-- The lock `x.1` of rank `s` in the namespace `N` protecting `x.2`, which fits at `s`. -/
def realOne (x : Val × QProp I B GF) : QProp I B GF :=
  iprop(∃ h : Fits s x.2, haveI : HasRank x.2 s := ⟨h⟩; isLock s N x.1 x.2)

variable (s : I) (N : Name → Prop) in
/-- The locks of the scope `σ`: every member is a lock of rank `s` in the namespace `N`
protecting a proposition that fits at `s`. -/
def real (σ : Scope I B GF) : QProp I B GF :=
  [∗list] x ∈ σ, realOne s N x

variable {s : I} {N : Name → Prop}

/-- A lock of a scope is persistent. -/
instance realOne_persistent {x : Val × QProp I B GF} : Persistent (realOne s N x) := by
  unfold realOne; infer_instance

/-- The locks of a scope are persistent. -/
instance real_persistent {σ : Scope I B GF} : Persistent (real s N σ) := by
  unfold real; infer_instance

/-- The locks of the empty scope: nothing. -/
theorem real_nil : ⊢ real (B := B) (GF := GF) s N [] := by
  unfold real
  exact BigSepL.bigSepL_nil.2

/-- The locks of a scope with one more member. -/
theorem real_cons_iff {σ : Scope I B GF} {x : Val × QProp I B GF} :
    real s N (x :: σ) ⊣⊢ iprop(realOne s N x ∗ real s N σ) :=
  BigSepL.bigSepL_cons (Φ := fun _ y => realOne s N y)

/-- The locks of a scope give the lock of each of its members. -/
theorem real_lookup {σ : Scope I B GF} {l : Val} {P : QProp I B GF} (h : (l, P) ∈ σ) :
    real s N σ ⊢ ∃ hP : Fits s P, haveI : HasRank P s := ⟨hP⟩; isLock s N l P :=
  BigSepL.bigSepL_mem (Φ := realOne s N) h

/-- The locks of a scope are antitone in the scope: a larger scope has more locks. -/
theorem real_mono {σ σ' : Scope I B GF} (h : (scopeIndex I B GF).rel.le σ σ') :
    real s N σ' ⊢ real s N σ := by
  induction σ with
  | nil => exact Affine.affine.trans real_nil
  | cons x σ ih =>
    have hx : x ∈ σ' := h x (List.mem_cons_self ..)
    have hσ : (scopeIndex I B GF).rel.le σ σ' := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h₁ : real s N σ' ⊢ realOne s N x := BigSepL.bigSepL_mem (Φ := realOne s N) hx
    iintro #H
    iapply real_cons_iff.2
    isplitl []
    · iapply h₁
      iexact H
    · iapply ih hσ
      iexact H

/-- A new lock extends the locks of a scope. -/
theorem real_cons {σ : Scope I B GF} {l : Val} {P : QProp I B GF} (hP : Fits s P) :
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
def lockScopedCalls : CallSpec (SProp I B GF) (IName I) Exp Val where
  spec _ _ e Q := iprop(
    (∃ P : QProp I B GF, ⌜e = hl(v(&newLockV) #()) ∧ Fits s P⌝ ∗ ⎡P⎤ ∗ ∀ l, knows l P -∗ Q l) ∨
    (∃ (l : Val) (P : QProp I B GF), ⌜e = hl(v(&acquireV) v(&l))⌝ ∗ knows l P ∗
      (⎡P⎤ -∗ Q hl_val(#()))) ∨
    (∃ (l : Val) (P : QProp I B GF), ⌜e = hl(v(&releaseV) v(&l))⌝ ∗ knows l P ∗ ⎡P⎤ ∗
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

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of the scoped lock, unfolded. -/
theorem lockScopedCalls_spec {W : SCfg I B GF → SProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → SProp I B GF} :
    (lockScopedCalls s).spec W E e Q = iprop(
      (∃ P : QProp I B GF, ⌜e = hl(v(&newLockV) #()) ∧ Fits s P⌝ ∗ ⎡P⎤ ∗ ∀ l, knows l P -∗ Q l) ∨
      (∃ (l : Val) (P : QProp I B GF), ⌜e = hl(v(&acquireV) v(&l))⌝ ∗ knows l P ∗
        (⎡P⎤ -∗ Q hl_val(#()))) ∨
      (∃ (l : Val) (P : QProp I B GF), ⌜e = hl(v(&releaseV) v(&l))⌝ ∗ knows l P ∗ ⎡P⎤ ∗
        Q hl_val(#()))) :=
  rfl

variable (s) in
/-- The interface of the scoped lock: its calls, in any evaluation context. One static interface
for all the locks of a program, whatever their number and their propositions. -/
abbrev lockScopedIface : SIface I B GF := (lockScopedCalls s).iface

/-! ## The rules for clients -/

section Rules

variable {S : NSet (IName I)} {d : Label I B GF U → SProp I B GF} {J : SIface I B GF}
  {X : SCfg I B GF → SProp I B GF} {E : NSet (IName I)} {Φ : Val → SProp I B GF} {l : Val}
  {P : QProp I B GF}

/-- **Creating a lock.** Against every interface that contains the scoped lock's, over every
domain and decoder, at every mask and every coinduction hypothesis: `newLock #()` takes `⎡P⎤`, for
a `P` that fits at `s`, and returns a lock `l` with `knows l P`. -/
theorem pwp_newLock_scoped [Iface.Sub (lockScopedIface s) J] (hP : Fits s P) :
    iprop(⎡P⎤ ∗ ∀ l, knows l P -∗ Φ l) ⊢ pwp S d J X E hl(v(&newLockV) #()) Φ := by
  refine Entails.trans ?_ ((CallSpec.pwp_call (C := lockScopedCalls s)).trans
    (gwp_mono_iface Iface.Sub.le))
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
    (gwp_mono_iface Iface.Sub.le))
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
    (gwp_mono_iface Iface.Sub.le))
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

variable {S : NSet (IName I)} {d : Label I B GF U → SProp I B GF} {J : SIface I B GF}
  {X : SCfg I B GF → SProp I B GF} {E : NSet (IName I)} {Φ : Val → SProp I B GF}

/-- **The specification of `mkCounter`, in the ordinary form**: from nothing, it returns a pair
`(l, c)` where `l` is a lock protecting the counter cell `c` (`knows l (counterRes c)`). -/
theorem mkCounter_spec [Iface.Sub (lockScopedIface s) J] :
    ⊢ pwp S d J ⊥ E hl(v(&mkCounterV) #()) (fun v => iprop(∃ (l : Val) (c : Loc),
      ⌜v = hl_val((&l, #c))⌝ ∗ knows l (counterRes c))) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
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
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply gwp_store $$ Hc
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

variable {S : NSet (IName I)} {d : Label I B GF U → SProp I B GF} {J : SIface I B GF}
  {X : SCfg I B GF → SProp I B GF} {E : NSet (IName I)} {Φ : Val → SProp I B GF}

/-- **The handle goes to forked threads.** `mainFork` creates a lock and forks two threads that
use it: the fork rule gives each forked thread propositions of the parent, here the persistent
`knows l (counterRes c)`. -/
theorem mainFork_spec [Iface.Sub (lockScopedIface s) J] :
    ⊢ pwp S d J X E hl(v(&mainForkV) #()) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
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
  iapply gwp_fork
  · hl_pures
    iapply pwp_incr_scoped (s := s)
    isplitr
    · iexact Hk
    · itrivial
  hl_pures
  iapply pwp_seq
  iapply gwp_fork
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
abbrev spawnerHyp (E : NSet (IName I)) (Φ : Val → SProp I B GF) :
    SCfg I B GF → SProp I B GF := fun a =>
  iprop(⌜a = (E, hl(v(&spawnerV) #()), Φ)⌝)

/-- One round of the spawner: a lock created, a forked user of it, and the next round as the
coinduction hypothesis (after the pure step of the sequence). -/
theorem spawnerHyp_pwp [Iface.Sub (lockScopedIface s) J] (a : SCfg I B GF) :
    spawnerHyp E Φ a ⊢ pwp S d J (spawnerHyp E Φ) a.1 a.2.1 a.2.2 := by
  iintro %ha
  subst ha
  hl_rec
  hl_bind
  iapply gwp_alloc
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
  iapply gwp_fork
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

variable [LabelGS I B GF U]

variable (s) in
/-- The resource of a slot: the cell `c` holds a task `(f, a)` that is safe to run at the level
`s` (a closed judgment of the level `s`, `taskWp s ∅ f a`). It has the rank `s` of the code that
uses the lock, and it is in no table. -/
def slotRes (c : Loc) : QProp I B GF :=
  iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp s (∅ : QIface I B GF) f a)

/-- The resource of a slot fits at `s`: the rank of its unfolding, found by instance search (the
task by `TaskQueue.hasRank_taskWp`). -/
theorem fits_slotRes {c : Loc} : Fits s (slotRes (B := B) (GF := GF) s c) :=
  HasRank.fits (P := iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp s (∅ : QIface I B GF) f a))

/-- The resource of a slot gives a task in the cell. -/
theorem slotRes_elim {c : Loc} :
    slotRes (B := B) (GF := GF) s c ⊢
      iprop(∃ f a : Val, c ↦ hl_val((&f, &a)) ∗ taskWp s (∅ : QIface I B GF) f a) :=
  .rfl

/-- A task in the cell gives the resource of a slot. -/
theorem slotRes_intro {c : Loc} {f a : Val} :
    c ↦ hl_val((&f, &a)) ∗ taskWp s (∅ : QIface I B GF) f a ⊢ slotRes (B := B) (GF := GF) s c := by
  unfold slotRes
  iintro ⟨Hc, Hwp⟩
  iexists f, a
  isplitl [Hc]
  · iexact Hc
  · iexact Hwp

variable {S : NSet (IName I)} {d : Label I B GF U → SProp I B GF} {J : SIface I B GF}
  {X : SCfg I B GF → SProp I B GF} {E : NSet (IName I)} {Φ : Val → SProp I B GF}

/-- **Creating the lock of a slot, at run time, in a function.** `mkSlot (f, a)`, with the base
judgment of the task embedded, returns `(l, c)` with `knows l (slotRes s c)`: a lock protecting
a proposition that contains a judgment of the level `s`. -/
theorem mkSlot_spec [Iface.Sub (lockScopedIface s) J] {f a : Val} :
    iprop(⎡taskWp s (∅ : QIface I B GF) f a⎤) ⊢
      pwp S d J ⊥ E hl(v(&mkSlotV) v((&f, &a))) (fun v => iprop(∃ (l : Val) (c : Loc),
        ⌜v = hl_val((&l, #c))⌝ ∗ knows l (slotRes s c))) := by
  iintro Hwp
  hl_rec
  hl_bind
  iapply gwp_alloc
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
    knows l (slotRes s c) ⊢ pwp (cut s) (liftDec (dec LabelGS.interp)) J X (cut s)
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
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply gwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_release_scoped (s := s) (P := slotRes s c)
  isplitr
  · iexact Hk
  have hnoop : ⊢ (iprop(⎡taskWp s (∅ : QIface I B GF) noopV hl_val(#())⎤) : SProp I B GF) :=
    (embed_emp_valid _).2 noop_taskWp
  isplitl [Hc]
  · iapply embed_mono slotRes_intro
    isplitl [Hc]
    · iexact Hc
    · iapply hnoop
  hl_pures
  iapply pwp_wand
  isplitl [Hwp]
  · iapply gwp_of_empty
    iapply pwp_embed_closed (Φ := fun _ => iprop(True))
    iexact Hwp
  · iintro %v -
    itrivial

/-- **The slot, end to end.** `mainSlot (f, a)` creates the slot and its lock in a function called
under bind, and runs the slot in a forked thread and in the main thread. -/
theorem mainSlot_spec [Iface.Sub (lockScopedIface s) J] {f a : Val} :
    iprop(⎡taskWp s (∅ : QIface I B GF) f a⎤) ⊢
      pwp (cut s) (liftDec (dec LabelGS.interp)) J X (cut s)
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
  iapply gwp_fork
  · hl_pures
    iapply runSlot_spec (s := s)
    iexact Hk
  hl_pures
  iapply runSlot_spec (s := s)
  iexact Hk

end Slot

/-! ## Linking: the scopes are real

The lifted judgment of a client of the scoped lock, at a scope `σ` whose locks exist (`real σ`),
gives the base judgment of the client as a closed program. It is proved directly, by coinduction
in the base logic (`pwp_coind_bot_strong`), over two families: the configurations of the client at
some scope whose locks exist (`scopedCfg`), and the configurations in which the client is inside a
call of the lock, running the code of the lock, with the rest of the client waiting in an
evaluation context (`callCfg`). A call returns at a larger scope (a new lock) or at the same scope
(acquire, release), whose locks exist. -/

section Link

variable [LabelGS I B GF U] {s b : I} {N : Name → Prop}

omit [HeapIn Loc (Option Val) B] [LabelGS I B GF U] in
/-- The interface of the scoped lock at a configuration, unfolded. -/
theorem lockScopedIface_eq {W : SCfg I B GF → SProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Φ : Val → SProp I B GF} :
    (lockScopedIface s) W (E, e, Φ) = iprop(∃ (ctx : Exp → Exp) (e' : Exp),
      ⌜Context ctx ∧ e = ctx e'⌝ ∗
      ((∃ P : QProp I B GF, ⌜e' = hl(v(&newLockV) #()) ∧ Fits s P⌝ ∗ ⎡P⎤ ∗
          ∀ l, knows l P -∗ W (E, ctx (ofVal l), Φ)) ∨
        (∃ (l : Val) (P : QProp I B GF), ⌜e' = hl(v(&acquireV) v(&l))⌝ ∗ knows l P ∗
          (⎡P⎤ -∗ W (E, ctx (ofVal hl_val(#())), Φ))) ∨
        (∃ (l : Val) (P : QProp I B GF), ⌜e' = hl(v(&releaseV) v(&l))⌝ ∗ knows l P ∗ ⎡P⎤ ∗
          W (E, ctx (ofVal hl_val(#())), Φ)))) :=
  rfl

omit [HeapIn Loc (Option Val) B] [LabelGS I B GF U] in
/-- A wand out of `knows l P`, at a scope, is used at a larger scope that knows `l`. -/
theorem wand_knows_at {l : Val} {P : QProp I B GF} {Q : SProp I B GF}
    {σ σ' : (scopeIndex I B GF).car} (hle : (scopeIndex I B GF).rel.le σ σ') (hm : (l, P) ∈ σ') :
    (iprop(knows l P -∗ Q)).monPred_at σ ⊢ Q.monPred_at σ' := by
  refine (MonPred.monPred_at_wand (I := scopeIndex I B GF) σ _ _).1.trans ?_
  refine (forall_elim (PROP := QProp I B GF) σ').trans ?_
  refine (pure_imp_elim hle).trans ?_
  exact (sep_emp.2.trans (sep_mono_right (pure_intro hm))).trans wand_elim_left

variable (s b N) in
/-- The configurations of a client of the scoped lock, at the level `b`, at some scope whose locks
exist, at a mask that contains the names of the locks. -/
def scopedCfg (a : Cfg I B GF) : QProp I B GF :=
  iprop(∃ σ : (scopeIndex I B GF).car, ⌜NSet.Subset (nspace s N) a.1⌝ ∗ real s N σ ∗
    (pwp (cut b) (liftDec (dec LabelGS.interp)) (lockScopedIface s) ⊥ a.1 a.2.1
      (fun v => iprop(⎡a.2.2 v⎤))).monPred_at σ)

variable (s b N) in
/-- The configurations of a client inside a call of the scoped lock: the code of the lock runs
(a base judgment of the level `b`), and the client waits in the evaluation context `ctx`; the call
returns, after a masked update, into a configuration of `scopedCfg`. -/
def callCfg (a : Cfg I B GF) : QProp I B GF :=
  iprop(∃ (ctx : Exp → Exp) (e₀ : Exp) (Ψ : Val → QProp I B GF),
    ⌜Context ctx ∧ a.2.1 = ctx e₀ ∧ toVal e₀ = none⌝ ∗ pwpAt b (∅ : QIface I B GF) ⊥ a.1 e₀ Ψ ∗
    ∀ v, Ψ v -∗ fupd (cut b) (dec LabelGS.interp) a.1 a.1
      (scopedCfg s b N (a.1, ctx (ofVal v), a.2.2)))

variable (s b N) in
/-- The continuations of the proof of linking: a configuration of either family, or a closed
base judgment. -/
abbrev linkCont (a : Cfg I B GF) : QProp I B GF :=
  iprop((scopedCfg s b N a ∨ callCfg s b N a) ∨ pwpAt b (∅ : QIface I B GF) ⊥ a.1 a.2.1 a.2.2)

/-- A configuration of the client at a scope whose locks exist. -/
theorem scopedCfg_intro {σ : (scopeIndex I B GF).car} {E : NSet (IName I)} {e : Exp}
    {Φ : Val → QProp I B GF} (hE : NSet.Subset (nspace s N) E) :
    real s N σ ∗ (pwp (cut b) (liftDec (dec LabelGS.interp)) (lockScopedIface s) ⊥ E e
      (fun v => iprop(⎡Φ v⎤))).monPred_at σ ⊢ scopedCfg s b N (E, e, Φ) := by
  unfold scopedCfg
  iintro ⟨Hr, H⟩
  iexists σ
  isplitr
  · ipureintro; exact hE
  isplitl [Hr]
  · iexact Hr
  · iexact H

/-- A call of the lock under an evaluation context, running in the base logic, returning into
`scopedCfg`. -/
theorem callCfg_intro {ctx : Exp → Exp} (hctx : Context ctx) {e₀ : Exp} (he : toVal e₀ = none)
    {E : NSet (IName I)} {Φ Ψ : Val → QProp I B GF} :
    pwpAt b (∅ : QIface I B GF) ⊥ E e₀ Ψ ∗
      (∀ v, Ψ v -∗ fupd (cut b) (dec LabelGS.interp) E E (scopedCfg s b N (E, ctx (ofVal v), Φ))) ⊢
      callCfg s b N (E, ctx e₀, Φ) := by
  unfold callCfg
  iintro ⟨Hwp, HK⟩
  iexists ctx, e₀, Ψ
  isplitr
  · ipureintro; exact ⟨hctx, rfl, he⟩
  isplitl [Hwp]
  · iexact Hwp
  · iexact HK

/-- **The step of a call.** The code of the lock takes a step under the evaluation context of
the client; when it returns, the client continues in `scopedCfg`. (Bind, by hand.) -/
theorem callCfg_step (a : Cfg I B GF) :
    callCfg s b N a ⊢
      wpStep (cut b) (dec LabelGS.interp) (∅ : QIface I B GF) (linkCont s b N) a := by
  obtain ⟨E, e', Φ⟩ := a
  have hunf : ∀ (e₀ : Exp) (Ψ : Val → QProp I B GF), pwpAt b (∅ : QIface I B GF) ⊥ E e₀ Ψ ⊢
      fupd (cut b) (dec LabelGS.interp) E E iprop(wpPre (cut b) (dec LabelGS.interp)
        (fun a => pwpAt b (∅ : QIface I B GF) ⊥ a.1 a.2.1 a.2.2) (E, e₀, Ψ) ∨ False) :=
    fun _ _ => pwp_unfold_bot.1
  rw [wpStep_eq, callCfg]
  iintro ⟨%ctx, %e₀, %Ψ, %h, Hwp, HK⟩
  obtain ⟨hctx, rfl, he⟩ := h
  haveI := hctx
  imod hunf e₀ Ψ $$ Hwp with (Hwp | %hf)
  · imodintro
    ileft
    rw [wpPre_of_toVal_none (hctx.toVal_eq_none_fill he), wpPre_of_toVal_none he]
    iintro %σ HSI
    imod Hwp $$ HSI with ⟨%hred, Hwp⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := hctx.primStep_fill_inv he hstep
    imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, Hwp, Hefs⟩
    cases h₂ : toVal e₂ with
    | none =>
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [Hwp HK]
      · ileft
        iright
        iapply callCfg_intro hctx h₂
        isplitl [Hwp]
        · iexact Hwp
        · iexact HK
      · iapply BigSepL.bigSepL_mono fun _ => or_intro_r
        iexact Hefs
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h₂
      imod pwp_value_inv $$ Hwp with Hv
      imod HK $$ %v Hv with HA
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [HA]
      · ileft
        ileft
        iexact HA
      · iapply BigSepL.bigSepL_mono fun _ => or_intro_r
        iexact Hefs
  · exact hf.elim

omit [HeapIn Loc (Option Val) B] [LabelGS I B GF U] in
/-- `knows l P` at a scope: the scope contains `(l, P)`. -/
theorem knows_at_elim {l : Val} {P : QProp I B GF} {σ : (scopeIndex I B GF).car} :
    (knows l P).monPred_at σ ⊢ iprop(⌜(l, P) ∈ σ⌝) :=
  .rfl

variable (s b) in
/-- The lifted judgment of a client of the scoped lock at the level `b`, at the empty hypothesis,
at a configuration. -/
abbrev liftedWp (a : SCfg I B GF) : SProp I B GF :=
  pwp (cut b) (liftDec (dec LabelGS.interp)) (lockScopedIface s) ⊥ a.1 a.2.1 a.2.2

/-- **The step of a client.** A step of the lifted judgment, at a scope whose locks exist, is a
step of the base judgment into `scopedCfg` (at the same scope: `real σ` is persistent and goes to
the reduct and to every forked thread); a call of the scoped lock runs the code of the lock
(`callCfg`): `newLock` allocates the lock invariant from the resource, and returns at the scope
extended by the new lock; `acquire` and `release` use the lock that the scope knows. -/
theorem scopedCfg_step (hN : NSet.Infinite N) (hsb : s < b) (a : Cfg I B GF) :
    scopedCfg s b N a ⊢
      wpStep (cut b) (dec LabelGS.interp) (∅ : QIface I B GF) (linkCont s b N) a := by
  obtain ⟨E, e, Φ⟩ := a
  have hS : NSet.Subset (nspace s N) (cut b) := nspace_subset_cut hsb
  have hcall : ∀ e', callCfg s b N (E, e', Φ) ⊢ fupd (cut b) (dec LabelGS.interp) E E
      iprop(wpPre (cut b) (dec LabelGS.interp) (linkCont s b N) (E, e', Φ) ∨
        (∅ : QIface I B GF) (linkCont s b N) (E, e', Φ)) :=
    fun e' => callCfg_step (E, e', Φ)
  rw [wpStep_eq, scopedCfg]
  iintro ⟨%σ, %hE, #Hr, H⟩
  have hunf : (liftedWp s b (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at σ ⊢
      fupd (cut b) (dec LabelGS.interp) E E iprop(
        (wpPre (cut b) (liftDec (dec LabelGS.interp)) (liftedWp s b)
          (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at σ ∨
        ((lockScopedIface s) (liftedWp s b) (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at σ) := by
    have h₁ := entails_at.mp (pwp_unfold_bot (S := cut b) (d := liftDec (dec LabelGS.interp))
      (J := lockScopedIface s) (E := E) (e := e) (Φ := fun v => iprop(⎡Φ v⎤))).1 σ
    exact h₁.trans (monPred_at_fupd_liftDec (I := scopeIndex I B GF) (S := cut b)
      (d := dec LabelGS.interp) σ).1
  have hWE : ∀ e' (Φ' : Val → QProp I B GF), real s N σ ∗
      (liftedWp s b (E, e', fun v => iprop(⎡Φ' v⎤))).monPred_at σ ⊢ linkCont s b N (E, e', Φ') :=
    fun _ _ => (scopedCfg_intro hE).trans (or_intro_l.trans or_intro_l)
  have hWS : ∀ e' (Φ' : Val → QProp I B GF), real s N σ ∗
      (liftedWp s b (cut b, e', fun v => iprop(⎡Φ' v⎤))).monPred_at σ ⊢
        linkCont s b N (cut b, e', Φ') :=
    fun _ _ => (scopedCfg_intro hS).trans (or_intro_l.trans or_intro_l)
  ihave H := hunf $$ H
  imod H
  icases H with (H | H)
  · -- A step of the program.
    imodintro
    ileft
    iapply monPred_at_wpPre_liftDec_elim_frame (R := real s N σ) hWE hWS
    isplitl []
    · iexact Hr
    · iexact H
  · -- A call of the scoped lock.
    rw [lockScopedIface_eq]
    icases H with ⟨%ctx, %e₀, %h, H⟩
    obtain ⟨hctx, rfl⟩ := h
    icases H with (⟨%P, %hP, HP, HK⟩ | ⟨%l, %P, %hl, Hk, HK⟩ | ⟨%l, %P, %hl, Hk, HP, HK⟩)
    · -- `newLock`: allocate the lock invariant, and extend the scope.
      obtain ⟨rfl, hfits⟩ := hP
      iapply hcall
      iapply callCfg_intro (Ψ := fun v => iprop(∃ c : Loc, ⌜v = hl_val(#c)⌝ ∗ c ↦ hl_val(#false)))
        hctx rfl
      isplitl []
      · iapply newLock_spec
        iintro %c Hc
        iexists c
        isplitr
        · ipureintro; rfl
        · iexact Hc
      · iintro %v ⟨%c, %hv, Hc⟩
        subst hv
        haveI : HasRank P s := ⟨hfits⟩
        imod isLock_alloc (D := LabelGS.interp) (r := s) (N := N) (P := P) (c := c) (E := E) hN hS
          $$ [Hc HP] with #Hl
        · isplitl [Hc]
          · iexact Hc
          · iexact HP
        imodintro
        iapply scopedCfg_intro (σ := (hl_val(#c), P) :: σ) hE
        isplitl []
        · iapply real_cons hfits
          isplitl []
          · iexact Hr
          · iexact Hl
        · ispecialize HK $$ %(hl_val(#c))
          iapply wand_knows_at (scope_le_cons σ _) (List.mem_cons_self ..)
          iexact HK
    · -- `acquire`: the scope knows the lock.
      subst hl
      icases knows_at_elim $$ Hk with %hm
      icases real_lookup hm $$ Hr with ⟨%hfits, #Hl⟩
      haveI : HasRank P s := ⟨hfits⟩
      iapply hcall
      iapply callCfg_intro (Ψ := fun v => iprop(⌜v = hl_val(#())⌝ ∗ P)) hctx rfl
      isplitl []
      · iapply acquire_spec (D := LabelGS.interp) hS hE
        iexact Hl
      · iintro %v ⟨%hv, HP⟩
        subst hv
        imodintro
        iapply scopedCfg_intro (σ := σ) hE
        isplitl []
        · iexact Hr
        · ihave HK := MonPred.monPred_wand_force σ _ _ $$ HK
          iapply HK
          iexact HP
    · -- `release`: the scope knows the lock.
      subst hl
      icases knows_at_elim $$ Hk with %hm
      icases real_lookup hm $$ Hr with ⟨%hfits, #Hl⟩
      haveI : HasRank P s := ⟨hfits⟩
      iapply hcall
      iapply callCfg_intro (Ψ := fun v => iprop(⌜v = hl_val(#())⌝)) hctx rfl
      isplitl [HP]
      · ihave Hrel := release_spec (D := LabelGS.interp) (N := N) (l := l) (P := P) hS hE $$ Hl
        iapply Hrel
        iexact HP
      · iintro %v %hv
        subst hv
        imodintro
        iapply scopedCfg_intro (σ := σ) hE
        isplitl []
        · iexact Hr
        · iexact HK

/-- **Linking the scoped locks.** The lifted judgment of a client of the scoped lock at the level
`b`, at a scope `σ` whose locks (of rank `s < b`, in the namespace `N`) exist, at a mask that
contains the names of the locks, gives the base judgment of the client as a closed program at the
level `b`. By coinduction in the base logic (`pwp_coind_bot_strong`), over `scopedCfg` and
`callCfg`; no linking theorem is used. -/
theorem pwp_scoped_link (hN : NSet.Infinite N) (hsb : s < b)
    {σ : (scopeIndex I B GF).car} {E : NSet (IName I)} (hE : NSet.Subset (nspace s N) E) {e : Exp}
    {Φ : Val → QProp I B GF} :
    real s N σ ∗ (pwp (cut b) (liftDec (dec LabelGS.interp)) (lockScopedIface s) ⊥ E e
      (fun v => iprop(⎡Φ v⎤))).monPred_at σ ⊢ pwpAt b (∅ : QIface I B GF) ⊥ E e Φ := by
  refine (scopedCfg_intro hE).trans ((or_intro_l (Q := callCfg s b N (E, e, Φ))).trans ?_)
  refine pwp_coind_bot_strong (X := fun a => iprop(scopedCfg s b N a ∨ callCfg s b N a)) ?_
  intro a
  exact or_elim (scopedCfg_step hN hsb a) (callCfg_step a)

/-- **Client 3, closed.** The main program of client 3, as a closed program at the level `b`: its
lifted judgment at the empty scope (`mainFork_spec`, against the static interface of the scoped
lock), linked (`pwp_scoped_link`), for locks of rank `s < b`. -/
theorem mainFork_closed (hN : NSet.Infinite N) (hsb : s < b) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&mainForkV) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  have h : ⊢ (pwp (cut b) (liftDec (dec LabelGS.interp)) (lockScopedIface s) ⊥ (cut b)
      hl(v(&mainForkV) #()) (fun v => iprop(⎡(iprop(⌜v = hl_val(#())⌝) : QProp I B GF)⎤)) :
        SProp I B GF) :=
    mainFork_spec (s := s)
  exact (emp_sep.2.trans (sep_mono real_nil (entails_at.mp h []))).trans
    (pwp_scoped_link (N := N) hN hsb (nspace_subset_cut hsb))

/-- **Client 4, closed.** The spawner, which creates unboundedly many locks, as a closed program at
the level `b`. -/
theorem mainSpawn_closed (hN : NSet.Infinite N) (hsb : s < b)
    {Φ : Val → QProp I B GF} :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&mainSpawnV) #()) Φ := by
  have h : ⊢ (pwp (cut b) (liftDec (dec LabelGS.interp)) (lockScopedIface s) ⊥ (cut b)
      hl(v(&mainSpawnV) #()) (fun v => iprop(⎡Φ v⎤)) : SProp I B GF) :=
    mainSpawn_spec (s := s)
  exact (emp_sep.2.trans (sep_mono real_nil (entails_at.mp h []))).trans
    (pwp_scoped_link (N := N) hN hsb (nspace_subset_cut hsb))

end Link

/-! ## The closed world -/

/-- **Client 3 is safe.** From the empty heap, however the main thread and the two forked threads
interleave, no thread of `mainFork #()` is ever stuck, and if the main thread returns, it returns
`#()` (`pwpAt_adequacy_noLabels (GF := Over NoLabels RegF)` at the base `QBase`, at the ranks `Nat`
with no names, at the level `1`, with the locks at rank `0`, in the namespace of all the local
names). -/
theorem mainFork_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainForkV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) :=
  pwpAt_adequacy_noLabels (I := Nat) (b := 1) (GF := Over NoLabels RegF)
    (mainFork_closed (B := QBase) (s := 0) (N := fun _ => True) NSet.infinite_univ Nat.zero_lt_one)
    es' σ' hsteps

/-- **Client 4 is safe.** From the empty heap, no thread of `mainSpawn #()` (which creates a lock
at every round and forks a user of it) is ever stuck
(`pwpAt_adequacy_noLabels (GF := Over NoLabels RegF)`, as `mainFork_safe`). -/
theorem mainSpawn_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainSpawnV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwpAt_adequacy_noLabels (I := Nat) (b := 1) (φ := fun _ => True) (GF := Over NoLabels RegF)
    (mainSpawn_closed (B := QBase) (s := 0) (N := fun _ => True) NSet.infinite_univ
      Nat.zero_lt_one) es' σ'
    hsteps).1

end LockScoped
end NoStepIndex

end

end
