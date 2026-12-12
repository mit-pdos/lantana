module

public import NoStepIndex.Examples.ProgramLogic.Tokens.SavedFn
public import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueClient

/-! # The token queue at the table of saved predicates: each task declares its specification

The token queue of `Examples/ProgramLogic/Tokens/TokenQueue.lean`, unchanged, at the universal table of saved
predicates (`Examples/ProgramLogic/Tokens/SavedFn.lean`): the queue stores tokens with the preconditions
`savedPre s₀` of the table at a bound `s₀`, and the table is `fnIface r γ (savedPre r) (savedPost
r)` at a level `r` above `s₀`. A task is a function with its own specification, `isFn s γ f Φ Ψ`
with `s < s₀`, declared where the function is created; the queue, the table and the other tasks do
not know it.

## What is shown

* `put_fn`: `put` of a function with its own specification, from `isFn` and the floor of its
  precondition (`TokenQueue.put_spec`, `SavedFn.savedPre_intro`), against every interface and at
  any hypotheses.
* The operations that call a token are those of `Examples/ProgramLogic/Tokens/TokenQueue.lean`, used as they are
  at the universal table: their condition `hPre`, that the queue's preconditions entail the table's,
  is `fun _ _ => savedPre_mono h` (`SavedFn.savedPre_mono`: `savedPre s₀` entails `savedPre r`
  for `s₀ ≤ r`). `helper_create` calls `TokenQueue.runTask_spec` so, and `mainS_spec` calls
  `TokenQueue.init_spec` (whose forked worker is `TokenQueue.worker_spec`).
* The program `mainTV` of `Examples/ProgramLogic/Tokens/TokenQueueClient.lean`, unchanged, proved again with **no
  table written**: `decr_create` declares the precondition of `decr` where `decr` is created (a
  private cell, `decrPre`), `helper_create` that of `helper` (`True`), each as an `isFn`; neither
  mentions the other. `mainS_spec` is one client of the table's interface, at any base with a
  heap and a registry of values; `mainS_safe` is its closed safety (`SavedFn.fn_adequacy_saved`,
  at the base `FBase`, in the world `SavedFn.SavedGF` of invariants and saved
  predicates), and `ranks` records the ranks: the private state of the tasks at `0`, their `isFn`
  at `1`; the queue's bound `s₀ = 1` (its lock's handle at `2`); the table at the level `2`; the
  program at the level `3`.

Since the tasks' specifications are stored as floors, the bodies use the precondition as the
predicate it is (`icases` destructs it under the floor, `gwp_load` takes the points-to under it)
and the client gives the floor of a precondition that fits as it would give the precondition
(`iexists`, `iexact`, `itrivial`): no rank is written and nothing is rewritten. The main program
is stepped with `hl_pures_to_closure`, which stops before the creations of `decr` and
`helper`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TokenQueueSaved
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FProp Cfg FIface fnIface savedPre savedPost TableFits)
open TaskQueue (putV runTaskV flagInv wait_spec)
open Lock (isLock newLock_spec isLock_alloc counterRes)
open TokenQueue (tqContent isTQ put_spec runTask_spec init_spec)
open TokenQueueClient (decrE mainTV)
open SavedFn (isFn isFn_create savedPre_intro savedPre_mono fn_adequacy_saved SavedGF)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]
  [GhostIn (GNamed (Over NoLabels (SavedPredF Val))) GF]

/-! ## `put` of a function with its own specification -/

section Queue

variable {S E : NSet (IName Nat)} {D : (r : Nat) → U (Carrier B GF r) → FProp Nat B GF}
  {s s₀ γ : Nat} {N : Name → Prop} {q : Val} {Φ Ψ : Val → FProp Nat B GF} {J : FIface Nat B GF}
  {X Y : Cfg Nat B GF → FProp Nat B GF} {Φ' : Val → FProp Nat B GF}

/-- **`put` of a function with its own specification**: the handle of a queue of bound `s₀`,
`isFn` of `f` at a rank `s` below `s₀` and the floor of its precondition `Φ a`, against every
interface and at any hypotheses: `put_spec` at the token and the precondition of the table that
`savedPre_intro` makes of them. -/
theorem put_fn (hs : s < s₀) (hNS : NSet.Subset (nspace s₀ N) S)
    (hNE : NSet.Subset (nspace s₀ N) E) {f a : Val} :
    iprop(isTQ s₀ N γ (savedPre s₀) q ∗ isFn s γ f Φ Ψ ∗ floor s (Φ a) ∗ Φ' hl_val(#())) ⊢
      gwp S (dec D) J X Y E hl(v(&putV) v(&q) v((&f, &a))) Φ' := by
  iintro ⟨#Hq, #Hf, HP, HΦ'⟩
  ihave ⟨%x, #Htok, HP⟩ := savedPre_intro (s₀ := s₀) hs $$ [Hf HP]
  · isplitr
    · iexact Hf
    · iexact HP
  iapply put_spec hNS hNE
  isplitr
  · iexact Hq
  isplitr
  · iexact Htok
  isplitl [HP]
  · iexact HP
  · iexact HΦ'

end Queue

/-! ## The closures, each with its own specification -/

section Closures

variable [LabelGS Nat B GF U] {s₀ r γ : Nat} {N : Name → Prop} {J : FIface Nat B GF}
  [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J] {X : Cfg Nat B GF → FProp Nat B GF}
  {E : NSet (IName Nat)} {Φ : Val → FProp Nat B GF}

/-- The precondition of `decr`, declared by `decr`: a private cell `p`, passed with a counter `n`
as the argument `(#p, #n)`. -/
abbrev decrPre : Val → FProp Nat B GF := fun a =>
  iprop(∃ (p : Loc) (n m : Int), ⌜a = hl_val((#p, #n))⌝ ∗ p ↦ hl_val(#m))

/-- **Creating `decr`** with its own specification (the precondition `decrPre`, the
postcondition `True`, at the rank `0`). The body sets the flag or bumps its private cell, bumps
`c` under the lock `lk`, and puts `decr` at `k - 1` into `q` by `put_fn`, with the `isFn` of `decr`
that the body is given. -/
theorem decr_create (h0 : 0 < s₀) (hr : s₀ < r) {q : Val} {x lk c : Loc} :
    iprop(isTQ s₀ N γ (savedPre s₀) q ∗ isLock 0 N hl_val(#lk) (counterRes c) ∗
        flagInv N x ∗ (∀ f, isFn 0 γ f decrPre (fun _ => iprop(True)) -∗ Φ f)) ⊢
      pwpAt r J X E (decrE q hl_val(#x) hl_val(#lk) hl_val(#c)) Φ := by
  have hr0 : 0 < r := Nat.lt_trans h0 hr
  have hz : NSet.Subset (nspace 0 N) (cut r) := nspace_subset_cut hr0
  have hq : NSet.Subset (nspace s₀ N) (cut r) := nspace_subset_cut hr
  iintro ⟨#Hq, #Hlk, #Hx, HΦ⟩
  iapply isFn_create (γ := γ) (Φ := decrPre) (Ψ := fun _ => iprop(True)) hr0
  isplitr [HΦ]
  · iintro !> %a #Hf ⟨%pp, %k, %m, %ha, Hp⟩
    subst ha
    hl_norm
    hl_pures
    by_cases hk : k ≤ 0
    · isimp only [decide_eq_true hk]
      hl_pures
      imod invP_acc_level hr0 hz $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
      iapply gwp_store $$ Hv
      iintro Hv
      imod Hclose $$ [Hv]
      · iexists _
        iexact Hv
      imodintro
      itrivial
    · isimp only [decide_eq_false hk]
      hl_pures
      hl_bind
      iapply gwp_load $$ Hp
      iintro Hp
      hl_pures
      hl_bind
      iapply gwp_store $$ Hp
      iintro Hp
      hl_pures
      hl_bind
      iapply pwp_wand
      isplitl []
      · iapply gwp_of_empty
        iapply Lock.acquire_spec hz hz $$ Hlk
      iintro %v ⟨%hv, ⟨%j, Hc⟩⟩
      subst hv
      hl_pures
      hl_bind
      iapply gwp_load $$ Hc
      iintro Hc
      hl_pures
      hl_bind
      iapply gwp_store $$ Hc
      iintro Hc
      hl_pures
      hl_bind
      iapply pwp_wand
      isplitl [Hc]
      · iapply gwp_of_empty
        iapply Lock.release_spec hz hz $$ Hlk
        iexists j + 1
        iexact Hc
      iintro %v %hv
      subst hv
      hl_pures
      iapply put_fn h0 hq hq
      isplitr
      · iexact Hq
      isplitr
      · iexact Hf
      isplitl [Hp]
      · iexists pp, k - 1, m + 1
        isplitr
        · ipureintro; rfl
        · iexact Hp
      · itrivial
  · iexact HΦ

/-- **Creating `helper`** with its own specification (`True`, `True`, at the rank `0`): its body
calls `runTask q` (`runTask_spec`, the queue's preconditions entailing the table's by
`savedPre_mono`), which takes a token out and calls it, whatever its specification. -/
theorem helper_create (hr : s₀ < r) {q : Val} :
    iprop(isTQ s₀ N γ (savedPre s₀) q ∗
        (∀ f, isFn 0 γ f (fun _ => iprop(True)) (fun _ => iprop(True)) -∗ Φ f)) ⊢
      pwpAt r J X E hl(λ _, v(&runTaskV) v(&q)) Φ := by
  have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have hq : NSet.Subset (nspace s₀ N) (cut r) := nspace_subset_cut hr
  iintro ⟨#Hq, HΦ⟩
  iapply isFn_create (γ := γ) (Φ := fun _ => iprop(True)) (Ψ := fun _ => iprop(True)) hr0
  isplitr [HΦ]
  · iintro !> %a #Hf -
    hl_norm
    iapply runTask_spec (γ := γ) (Pre := savedPre r) (Post := savedPost r)
      (fun _ _ => savedPre_mono (Nat.le_of_lt hr)) hq hq (NSet.Subset.refl _)
    isplitr
    · iexact Hq
    isplit
    · itrivial
    · iintro %x %a %v -
      itrivial
  · iexact HΦ

end Closures

/-! ## The main program -/

section Main

variable [LabelGS Nat B GF U] {s₀ r γ : Nat} {N : Name → Prop}

/-- **The main program of `Examples/ProgramLogic/Tokens/TokenQueueClient.lean`, unchanged, at the table of saved
predicates**: at the level `r` of the table, against the table's interface alone, with the queue
at a bound `s₀` between the tasks' rank `0` and `r`. The closures declare their own
specifications where they are created (`decr_create`, `helper_create`); no table is written. -/
theorem mainS_spec (h0 : 0 < s₀) (hr : s₀ < r) (hN : NSet.Infinite N)
    (n : Int) :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ (savedPre r) (savedPost r)) ⊥ (cut r)
        hl(v(&mainTV) #n)
      (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  have hr0 : 0 < r := Nat.lt_trans h0 hr
  have hz : NSet.Subset (nspace 0 N) (cut r) := nspace_subset_cut hr0
  have hq : NSet.Subset (nspace s₀ N) (cut r) := nspace_subset_cut hr
  hl_rec
  hl_bind
  iapply init_spec (r := r) (s := s₀) (N := N) (γ := γ) (Pre := savedPre r) (Post := savedPost r)
    (fun _ _ => savedPre_mono (Nat.le_of_lt hr)) hN hq (NSet.Subset.refl _)
  iintro %q #Hq
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  imod invP_alloc_level (E := cut r) (P := iprop(∃ v : Val, x ↦ v)) hr0 hN $$ [Hx] with #Hflag
  · iexists _
    iexact Hx
  hl_pures_to_closure
  hl_bind
  iapply newLock_spec
  iintro %lc Hlc
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  imod isLock_alloc (D := LabelGS.interp) (r := 0) (N := N) (P := counterRes c) (c := lc) hN
    hz $$ [Hlc Hc] with #Hlk
  · isplitl [Hlc]
    · iexact Hlc
    · iexists 0
      iexact Hc
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %p Hp
  hl_pures_to_closure
  hl_bind
  iapply decr_create (γ := γ) (N := N) (q := q) (x := x) (lk := lc) (c := c) h0 hr
  isplitr
  · iexact Hq
  isplitr
  · iexact Hlk
  isplitr
  · iexact Hflag
  iintro %fd #Hfd
  hl_pures_to_closure
  hl_bind
  iapply helper_create (γ := γ) (N := N) (q := q) hr
  isplitr
  · iexact Hq
  iintro %fh #Hfh
  hl_pures_to_closure
  iapply pwp_seq
  iapply put_fn h0 hq hq
  isplitr
  · iexact Hq
  isplitr
  · iexact Hfh
  isplitr
  · itrivial
  hl_pures_to_closure
  iapply pwp_seq
  iapply put_fn h0 hq hq
  isplitr
  · iexact Hq
  isplitr
  · iexact Hfd
  isplitl [Hp]
  · iexists p, n, 0
    isplitr
    · ipureintro; rfl
    · iexact Hp
  hl_pures_to_closure
  iapply wait_spec hz $$ Hflag

end Main

/-! ## The ranks and the closed program -/

/-- **The ranks**, at the ranks `Nat`, in the world `SavedGF` of invariants and saved predicates:
the private state of `decr` has rank `0` and its `isFn` rank `1`, for any postcondition; the
queue's bound is `1` (its preconditions and its content at `1`, its handle at `2`); the counter's
lock and the flag as in `TokenQueueClient.ranks`; the table of saved predicates fits at the level
`2`. -/
theorem ranks (γ : Nat) (N : Name → Prop) (x a f q : Val) (c l : Loc)
    (Ψ : Val → FProp Nat B SavedGF) :
    HasRank (decrPre (B := B) (GF := SavedGF) a) 0 ∧
      HasRank (isFn (B := B) (GF := SavedGF) 0 γ f decrPre Ψ) 1 ∧
      HasRank (savedPre (B := B) (GF := SavedGF) 1 x a) 1 ∧
      HasRank (tqContent (I := Nat) (B := B) (GF := SavedGF) γ (savedPre 1) c) 1 ∧
      HasRank (isTQ (I := Nat) (B := B) (GF := SavedGF) (U := NoLabels) 1 N γ (savedPre 1)
        q) 2 ∧
      HasRank (isLock (I := Nat) (B := B) (GF := SavedGF) (U := NoLabels) 0 N hl_val(#l)
        (counterRes c)) 1 ∧
      HasRank (iprop(∃ v : Val, l ↦ v) : FProp Nat B SavedGF) 0 ∧
      TableFits 2 (savedPre (B := B) (GF := SavedGF) 2) (savedPost 2) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- **The closed program is safe**: from the empty heap, no thread of any reachable configuration
of `mainT n` is stuck, and a value returned by the main thread is `1`. One link:
`fn_adequacy_saved`, the queue at the bound `1`, the table at the level `2`, the program at the
level `3`. -/
theorem mainS_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainTV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) :=
  fn_adequacy_saved (r := 2) (φ := fun v => v = hl_val(#1))
    (mainS_spec (s₀ := 1) (N := fun _ => True) Nat.zero_lt_one Nat.one_lt_two NSet.infinite_univ n)
    es' σ' hsteps

end TokenQueueSaved
end NoStepIndex

end

end
