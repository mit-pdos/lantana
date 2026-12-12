module

public import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueueSaved

/-! # A library above the token queue, generic in its client's specification

A library that wraps a client's function and stores the wrapper in the token queue at the table
of saved predicates (`Examples/ProgramLogic/Tokens/TokenQueueSaved.lean`), so that the lower library (the queue's
worker) later runs the upper library's wrapper, which runs the client's code:

    submit := λ q f a, let d := ref #0; put q ((λ b, f b; d ← #1), a); d

The wrapper is created inside `submit`, after the queue, the client's function and the flag `d`
exist, and is registered with the client's precondition `Φ` and the postcondition `True`
(`wrap_create`): `Φ` is whatever the client declared when it created `f`, an arbitrary predicate,
and the wrapper's body passes the floor of `Φ b` it is given to `f` as it is. Nothing in this
file names a task or an entry of a table. The flag is set to `#1`, so that `TaskQueue.waitV` and
`TaskQueue.wait_spec` apply as they are; it carries no part of the client's postcondition `Ψ`,
which the wrapper drops (returning it needs a one-shot channel).

## What is shown

* `wrap_create`: the wrapper of `f` with the flag `d`, from `isFn s γ f Φ Ψ` and the flag's
  invariant, is a function with the precondition `Φ` (`isFn s γ w Φ (fun _ => True)`).
* `Submit.spec`: for every `Φ`, `Ψ` and every rank `s` below the queue's bound `s₀`, from the
  queue's handle, `isFn s γ f Φ Ψ` and the floor of `Φ a`, `submit q f a` returns a flag `d` with
  its invariant.
* `mainSub`: a closed program that creates the queue, a client function `g` with its own
  specification (`g_create`), submits `g` on a private cell and waits for the flag
  (`mainSub_spec`, at any base with a heap and a registry of values; `mainSub_safe` by
  `SavedFn.fn_adequacy_saved`, at the base `FBase`, in the world `SavedFn.SavedGF` of invariants
  and saved predicates, with the ranks of `TokenQueueSaved`). The
  call of `submit`, of three arguments, is bound by `let`; the evaluation context of the `let` is
  given to `pwp_bind_reshape` (`Reshape.appR`), since the first redex that instance search finds
  is the β-step of `submit q`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Submit
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FProp Cfg FIface fnIface savedPre savedPost)
open TaskQueue (putV initV waitV flagInv wait_spec)
open TokenQueue (isTQ init_spec)
open SavedFn (isFn isFn_create isFn_call savedPre_mono fn_adequacy_saved)
open TokenQueueSaved (put_fn)

/-! ## Programs -/

/-- Submit `f` at `a` to the queue `q`: allocate a flag `d`, put a wrapper that runs `f a` and
then sets `d`, and return `d`. -/
def submitV : Val := hl_val(λ q f a,
  let d := ref(#0);
  v(&putV) q ((λ b, (f b; d ← #1)), a);
  d)

/-- The closure expression of the wrapper once `f` and `d` are known. -/
abbrev wrapE (fv dv : Val) : Exp := hl(λ b, (v(&fv) b; v(&dv) ← #1))

/-- A closed program: create the queue, a cell `p` and a client function `g` that bumps the cell
it is given, submit `g` at `p`, and wait for the flag. -/
def mainSubV : Val := hl_val(λ n,
  let q := v(&initV) #();
  let p := ref(n);
  let g := (λ c, c ← !c + #1);
  let d := v(&submitV) q g p;
  v(&waitV) d)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]
  [GhostIn (GNamed (Over NoLabels (SavedPredF Val))) GF]

/-! ## The wrapper and `submit` -/

section Submit

variable [LabelGS Nat B GF U] {s s₀ r γ : Nat} {N : Name → Prop} {J : FIface Nat B GF}
  [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J] {X : Cfg Nat B GF → FProp Nat B GF}
  {E : NSet (IName Nat)} {Φ Ψ : Val → FProp Nat B GF} {Φ' : Val → FProp Nat B GF}

/-- **Creating the wrapper** of `f` with the flag `d`: a function with the client's
precondition `Φ` and the postcondition `True`. Its body passes the floor of `Φ b` to `f`
(`isFn_call`), drops the client's postcondition, and sets the flag. -/
theorem wrap_create (hs : s < r) {fv : Val} {d : Loc} :
    iprop(isFn s γ fv Φ Ψ ∗ flagInv N d ∗
        (∀ w, isFn s γ w Φ (fun _ => iprop(True)) -∗ Φ' w)) ⊢
      pwpAt r J X E (wrapE fv hl_val(#d)) Φ' := by
  have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hz : NSet.Subset (nspace 0 N) (cut r) := nspace_subset_cut hr0
  iintro ⟨#Hf, #Hd, HΦ'⟩
  iapply isFn_create (γ := γ) (Φ := Φ) (Ψ := fun _ => iprop(True)) hs
  isplitr [HΦ']
  · iintro !> %b #Hw HP
    hl_norm
    iapply pwp_seq
    iapply isFn_call (γ := γ) hs (NSet.Subset.refl _)
    isplitr
    · iexact Hf
    isplitl [HP]
    · iexact HP
    iintro %v -
    hl_pures
    imod invP_acc_level hr0 hz $$ Hd with ⟨⟨%u, Hu⟩, Hclose⟩
    iapply gwp_store $$ Hu
    iintro Hu
    imod Hclose $$ [Hu]
    · iexists _
      iexact Hu
    imodintro
    itrivial
  · iexact HΦ'

/-- **`submit`**, generic in the client's specification: for every `Φ`, `Ψ` and every rank `s`
below the queue's bound `s₀`, from the queue's handle, `isFn s γ f Φ Ψ` and the floor of `Φ a`,
at a mask that contains the names of the queue's lock, `submit q f a` returns a flag `d` with its
invariant. The wrapper is created where `f` and `d` are known (`wrap_create`) and put with the
floor of `Φ a` (`put_fn`). -/
theorem spec (hs : s < s₀) (hr : s₀ < r) (hN : NSet.Infinite N)
    (hNE : NSet.Subset (nspace s₀ N) E) {q f a : Val} :
    iprop(isTQ s₀ N γ (savedPre s₀) q ∗ isFn s γ f Φ Ψ ∗ floor s (Φ a) ∗
        (∀ d : Loc, flagInv N d -∗ Φ' hl_val(#d))) ⊢
      pwpAt r J X E hl(v(&submitV) v(&q) v(&f) v(&a)) Φ' := by
  have hsr : s < r := Nat.lt_trans hs hr
  have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hsr
  have hq : NSet.Subset (nspace s₀ N) (cut r) := nspace_subset_cut hr
  iintro ⟨#Hq, #Hf, HP, HΦ'⟩
  hl_rec
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %d Hd
  imod invP_alloc_level (E := E) (P := iprop(∃ v : Val, d ↦ v)) hr0 hN $$ [Hd] with #Hflag
  · iexists _
    iexact Hd
  hl_pures_to_closure
  iapply pwp_seq
  hl_bind
  iapply wrap_create (γ := γ) (Φ := Φ) (Ψ := Ψ) (N := N) hsr
  isplitr
  · iexact Hf
  isplitr
  · iexact Hflag
  iintro %w #Hw
  hl_pures_to_closure
  iapply put_fn hs hq hNE
  isplitr
  · iexact Hq
  isplitr
  · iexact Hw
  isplitl [HP]
  · iexact HP
  hl_pures
  hl_value
  iapply HΦ' $$ Hflag

end Submit

/-! ## A closed program -/

section Main

variable [LabelGS Nat B GF U] {s₀ r γ : Nat} {N : Name → Prop}

/-- The precondition of `g`, declared by `g`: its argument is a cell holding an integer. -/
abbrev gPre : Val → FProp Nat B GF := fun c =>
  iprop(∃ (l : Loc) (m : Int), ⌜c = hl_val(#l)⌝ ∗ l ↦ hl_val(#m))

/-- **Creating `g`** with its own specification (`gPre`, `True`, at the rank `0`). -/
theorem g_create {J : FIface Nat B GF} [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J]
    {X : Cfg Nat B GF → FProp Nat B GF} {E : NSet (IName Nat)} {Φ : Val → FProp Nat B GF}
    (hr0 : 0 < r) :
    iprop(∀ f, isFn 0 γ f gPre (fun _ => iprop(True)) -∗ Φ f) ⊢
      pwpAt r J X E hl(λ c, c ← !c + #1) Φ := by
  iintro HΦ
  iapply isFn_create (γ := γ) (Φ := gPre) (Ψ := fun _ => iprop(True)) hr0
  isplitr [HΦ]
  · iintro !> %c #Hg ⟨%l, %m, %hc, Hl⟩
    subst hc
    hl_norm
    hl_bind
    iapply gwp_load $$ Hl
    iintro Hl
    hl_pures
    iapply gwp_store $$ Hl
    iintro Hl
    itrivial
  · iexact HΦ

/-- **The closed program, open proof**: at the level `r` of the table, against the table's
interface alone, with the queue at a bound `s₀` between the client's rank `0` and `r`. `g`
declares its own specification (`g_create`); `submit` wraps it (`Submit.spec`), and the main
program gives the floor of `g`'s precondition from its cell. -/
theorem mainSub_spec (h0 : 0 < s₀) (hr : s₀ < r) (hN : NSet.Infinite N)
    (n : Int) :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ (savedPre r) (savedPost r)) ⊥ (cut r)
        hl(v(&mainSubV) #n)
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
  iintro %p Hp
  hl_pures_to_closure
  hl_bind
  iapply g_create (γ := γ) hr0
  iintro %g #Hg
  hl_pures_to_closure
  iapply pwp_bind_reshape (h := Reshape.appR (h := Reshape.base))
  iapply spec (γ := γ) (Φ := gPre) (Ψ := fun _ => iprop(True)) h0 hr hN hq
  isplitr
  · iexact Hq
  isplitr
  · iexact Hg
  isplitl [Hp]
  · iexists p, n
    isplitr
    · ipureintro; rfl
    · iexact Hp
  iintro %d #Hd
  hl_pures
  iapply wait_spec hz $$ Hd

end Main

/-- **The closed program is safe**: from the empty heap, no thread of any reachable configuration
of `mainSub n` (the main thread, the worker, the wrapper and the client's `g` that it runs) is
stuck, and a value returned by the main thread is `1`. One link: `fn_adequacy_saved`, the queue at
the bound `1`, the table at the level `2`, the program at the level `3`. -/
theorem mainSub_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainSubV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) :=
  fn_adequacy_saved (r := 2) (φ := fun v => v = hl_val(#1))
    (mainSub_spec (s₀ := 1) (N := fun _ => True) Nat.zero_lt_one Nat.one_lt_two
      NSet.infinite_univ n) es' σ' hsteps

end Submit
end NoStepIndex

end

end
