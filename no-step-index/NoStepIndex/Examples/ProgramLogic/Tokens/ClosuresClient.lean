module

public import NoStepIndex.Examples.ProgramLogic.Tokens.Closures

/-! # Clients of the table of closures: recursion, Landin's knot, counters

Programs that create and call closures through the table of `Examples/ProgramLogic/Tokens/Closures.lean`,
verified against its interface with the client rules of `Examples/ProgramLogic/Tokens/ClosuresSpec.lean` and
linked by its adequacy wrappers (HeapLang):

    spin       := λ _, (rec f x := f x) #()
    staticSpin := λ _, loop #()          where loop := rec loop x := loop x, a value
    knot       := λ _, let l := ref (λ x, x); l ← (λ x, (!l) x); (!l) #()
    mkCounter  := λ _, let c := ref #0; λ _, c ← !c + #1
    counters   := λ _, let c1 := mkCounter #(); let c2 := mkCounter #(); c1 #(); c2 #(); c1 #()

(`spinV`, `staticSpinV`, `loopV`, `knotV`, `mkCounterV`, `countersV`.) Every `λ` that the proofs
register is evaluated at run time: a creation. The function value `loopV` has no closure
expression whose evaluation would register it: it is registered when the table is linked.

* Recursion through the token: `spin_spec` (the body calls the function through the token it is
  given: no later, no invariant, no induction), `spin_safe`.
* A function written as a value: `staticSpin_spec`, `staticSpin_safe` (`fn_adequacy_init`, with
  `loopV` registered from the start).
* Landin's knot, one client proof at a level `r ≥ 1` against the constant table `True`/`True`,
  with the invariant `∃ f, l ↦ f ∗ fnTok γ f #()` of rank zero (`knot_spec`); `knot_safe`: from the
  empty heap no thread of any reachable configuration is stuck (the table at level `1`, the
  program at level `2`).
* Entries chosen at run time: counters, each registered at the entry `#c` of its own cell, with
  `Pre #c _ = Post #c _ _ = ∃ n, c ↦ #n` (`mkCounter_spec`, `counters_spec`, `counters_safe`).

The specifications hold at any base with a heap and a registry of values (`FProp I B GF`, the
setting of `Examples/ProgramLogic/Tokens/ClosuresSpec.lean`); the closed theorems are at the base
`FBase` of `fn_adequacy`.

Safety only: `pwp` is partial; `spin`, `staticSpin` and `knot` diverge. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Closures
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## Recursion through the token -/

/-- A recursive function that calls itself for ever, created at run time and called. -/
def spinV : Val := hl_val(λ _, (rec f x := f x) #())

section Spin

variable [LabelGS I B GF U] {r : I} {γ : Nat}

/-- The recursive function `fv = rec f x := f x` is created at the entry `#()` of the constant
table; the reduct of `fv a` is `fv a` again, which the body proves by the rule of calls, with the
token of `fv` that the body is given (no later, no invariant, no induction). Then it is
called. -/
theorem spin_spec :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ truePre truePost) ⊥ (cut r) hl(v(&spinV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (x := hl_val(#()))
  isplitr
  · iintro !> %a #Htok -
    hl_norm
    iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
    isplitr
    · iexact Htok
    isplitr
    · itrivial
    · iintro %v -
      itrivial
  iintro #Htok
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
  isplitr
  · iexact Htok
  isplitr
  · itrivial
  · iintro %v -
    itrivial

end Spin

/-! ## A function written as a value -/

/-- A function written as a value in the program text, which calls itself for ever: no closure
expression is evaluated, so no creation registers it. -/
def loopV : Val := hl_val(rec loop x := loop x)

/-- A program that calls the function value `loopV`. -/
def staticSpinV : Val := hl_val(λ _, v(&loopV) #())

section StaticSpin

variable [LabelGS I B GF U] {r : I} {γ : Nat}

/-- The function value `loopV`, registered from the start at the entry `#()` of the constant
table: under its token, its body (the reduct of `loopV a` is `loopV a` again, a call through the
token) and the program, which calls it through the token. -/
theorem staticSpin_spec :
    ([∗list] k ∈ [hl_val((&loopV, #()))], (tok γ k : FProp I B GF)) ⊢
      ([∗list] k ∈ [hl_val((&loopV, #()))],
          fnBody r γ truePre truePost (fnIface r γ truePre truePost) k) ∗
        pwpAt r (fnIface (B := B) (GF := GF) r γ truePre truePost) ⊥ (cut r) hl(v(&staticSpinV) #())
          (fun _ => iprop(True)) := by
  iintro #Htoks
  ihave ⟨#Htok, -⟩ := BigSepL.bigSepL_cons.1 $$ Htoks
  isplitr
  · iapply BigSepL.bigSepL_cons.2
    isplitl
    · iapply fnBody_intro (fv := loopV) rfl
      iintro !> %a #Hk -
      hl_norm
      iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost)
        (NSet.Subset.refl _)
      isplitr
      · iexact Hk
      isplitr
      · itrivial
      · iintro %v -
        itrivial
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · hl_rec
    iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost)
      (NSet.Subset.refl _)
    isplitr
    · iexact Htok
    isplitr
    · itrivial
    · iintro %v -
      itrivial

end StaticSpin

/-! ## Landin's knot -/

/-- Landin's knot: a cell `l` holds a function; the function stored last reads `l` and calls what
it finds, which is itself. The two `λ` are evaluated at run time: two creations. -/
def knotV : Val := hl_val(λ _, let l := ref(λ x, x); l ← (λ x, (!l) x); (!l) #())

section Knot

variable [LabelGS I B GF U] {r : I} {γ : Nat} {N : Name → Prop}

variable (γ) in
/-- The body of the invariant of the knot, first order: the cell `l` holds a function registered
at the entry `#()`. -/
abbrev knotBody (l : Loc) : FProp I B GF := iprop(∃ f : Val, l ↦ f ∗ fnTok γ f hl_val(#()))

/-- The body of the invariant of the knot has rank zero (found by rank inference): its handle has
the rank `Rank.succ Rank.zero`, and it is opened at every level `r ≥ 1`. -/
example (l : Loc) : HasRank (knotBody (I := I) (B := B) (GF := GF) γ l) Rank.zero := inferInstance

/-- **Landin's knot, as one client** of the constant table at a level `r ≥ 1`. The two `λ` are
created at the entry `#()`: the identity, and the function that loads `l` and calls what it
finds, by the rule of calls, with the token read from the invariant `knotBody` of rank zero
(allocated after the first creation and opened at the level `r`); the store puts that function,
with its token, into `l`, and the program then loads it and calls it. No later, no Löb
induction, and no invariant above rank zero. -/
theorem knot_spec (hr : Rank.zero < r) (hN : NSet.Infinite N) :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ truePre truePost) ⊥ (cut r) hl(v(&knotV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (x := hl_val(#()))
  isplitr
  · iintro !> %a - -
    hl_norm
    hl_value
    itrivial
  iintro #Htok1
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  imod invP_alloc_level (E := cut r) (P := knotBody γ l) hr hN $$ [Hl] with #Hinv
  · iexists _
    isplitl
    · iexact Hl
    · iexact Htok1
  hl_pure
  hl_pure
  hl_bind
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (x := hl_val(#()))
  isplitr
  · iintro !> %a - -
    hl_norm
    hl_bind
    imod invP_acc_level hr (nspace_subset_cut hr) $$ Hinv with ⟨⟨%f, Hl, #Htok⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists f
      isplitl
      · iexact Hl
      · iexact Htok
    imodintro
    iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
    isplitr
    · iexact Htok
    isplitr
    · itrivial
    · iintro %v -
      itrivial
  iintro #Htok2
  hl_bind
  imod invP_acc_level hr (nspace_subset_cut hr) $$ Hinv with ⟨⟨%f, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists _
    isplitl
    · iexact Hl
    · iexact Htok2
  imodintro
  hl_pures
  hl_bind
  imod invP_acc_level hr (nspace_subset_cut hr) $$ Hinv with ⟨⟨%g, Hl, #Htok⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists g
    isplitl
    · iexact Hl
    · iexact Htok
  imodintro
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
  isplitr
  · iexact Htok
  isplitr
  · itrivial
  · iintro %v -
    itrivial

end Knot

/-! ## Counters: entries chosen at run time -/

/-- Create a counter: a fresh cell `c` holding `0`, and the closure that increments it. -/
def mkCounterV : Val := hl_val(λ _, let c := ref(#0); λ _, c ← !c + #1)

/-- Create two counters and call each of them (the first one twice). -/
def countersV : Val := hl_val(λ _,
  let c1 := v(&mkCounterV) #();
  let c2 := v(&mkCounterV) #();
  c1 #(); c2 #(); c1 #())

/-- The state of the counter of the entry `x`: `x` is a location `c` that holds an integer (and
`False` at an entry that is not a location). -/
abbrev counterState (x : Val) : FProp I B GF :=
  iprop(∃ c : Loc, ⌜x = hl_val(#c)⌝ ∗ ∃ n : Int, c ↦ hl_val(#n))

/-- The precondition of the table of counters: the counter's state. -/
abbrev counterPre : Val → Val → FProp I B GF := fun x _ => counterState x

/-- The postcondition of the table of counters: the counter's state. -/
abbrev counterPost : Val → Val → Val → FProp I B GF := fun x _ _ => counterState x

/-- The table of counters fits at every rank: it owns heap cells only. -/
instance tableFits_counter (r : I) :
    TableFits r (counterPre (I := I) (B := B) (GF := GF)) counterPost :=
  ⟨fun _ _ => Fits.exists fun _ => (fits_pure _ _).sep (Fits.exists fun _ => fits_pointsTo _ _ _),
    fun _ _ _ => Fits.exists fun _ => (fits_pure _ _).sep
      (Fits.exists fun _ => fits_pointsTo _ _ _)⟩

section Counters

variable [LabelGS I B GF U] {r : I} {γ : Nat}

omit [LabelGS I B GF U] in
/-- `mkCounter ()` returns a closure `f` registered at the entry `#c` of its own cell `c`, which
holds `0`; the entry is known only at run time. Against any interface that contains
the interface of the table of counters, over any domain, at any mask. -/
theorem mkCounter_spec {S : NSet (IName I)} {d : Label I B GF U → FProp I B GF} {J : FIface I B GF}
    [Iface.Sub (fnIface r γ counterPre counterPost) J] {X : Cfg I B GF → FProp I B GF}
    {E : NSet (IName I)} :
    ⊢ pwp S d J X E hl(v(&mkCounterV) #())
      (fun f => iprop(∃ c : Loc, fnTok γ f hl_val(#c) ∗ c ↦ hl_val(#0))) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pure
  hl_pure
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (x := hl_val(#c))
  isplitr [Hc]
  · iintro !> %a #Htok ⟨%c', %hc, %n, Hc'⟩
    cases hc
    hl_norm
    hl_bind
    iapply gwp_load $$ Hc'
    iintro Hc'
    hl_pures
    iapply gwp_store $$ Hc'
    iintro Hc'
    iexists c
    isplitr
    · ipureintro; rfl
    · iexists n + 1
      iexact Hc'
  · iintro #Htok
    iexists c
    isplitr
    · iexact Htok
    · iexact Hc

/-- The main program of the counters, as a client at the level `r` against the interface of the
table of counters: it creates two counters (two entries chosen at run time) and calls them with
their own cells as preconditions. -/
theorem counters_spec :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ counterPre counterPost) ⊥ (cut r)
        hl(v(&countersV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounter_spec (r := r) (γ := γ)
  iintro %f1 ⟨%c1, #Htok1, Hc1⟩
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounter_spec (r := r) (γ := γ)
  iintro %f2 ⟨%c2, #Htok2, Hc2⟩
  hl_pures
  iapply pwp_seq
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (NSet.Subset.refl _)
  isplitr
  · iexact Htok1
  isplitl [Hc1]
  · iexists c1
    isplitr
    · ipureintro; rfl
    · iexists 0
      iexact Hc1
  iintro %v1 Hc1
  hl_pures
  iapply pwp_seq
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (NSet.Subset.refl _)
  isplitr
  · iexact Htok2
  isplitl [Hc2]
  · iexists c2
    isplitr
    · ipureintro; rfl
    · iexists 0
      iexact Hc2
  iintro %v2 -
  hl_pures
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (NSet.Subset.refl _)
  isplitr
  · iexact Htok1
  isplitl [Hc1]
  · iexact Hc1
  iintro %v3 -
  itrivial

end Counters

/-! ## The closed world -/

section Closed

/-- **Landin's knot is safe**: from the empty heap, no thread of any reachable configuration of
`knot ()` is stuck (`fn_adequacy`, at the level `1` of the table, with the knot's invariant at
rank `0`). The program diverges; safety is all that is claimed. -/
theorem knot_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&knotV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (fn_adequacy (r := 1) truePre truePost (φ := fun _ => True)
    (knot_spec (N := fun _ => True) Nat.zero_lt_one NSet.infinite_univ) es' σ' hsteps).1

/-- **The counters are safe**: from the empty heap, no thread of any reachable configuration of
the main program of the counters is stuck (`fn_adequacy`, with the table at the level `0`: the
bodies open no invariant). -/
theorem counters_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&countersV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (fn_adequacy (r := 0) counterPre counterPost (φ := fun _ => True) counters_spec es' σ'
    hsteps).1

/-- **The recursive function is safe**: from the empty heap, no thread of any reachable
configuration of `spin ()` is stuck (`fn_adequacy`, at the level `0`). -/
theorem spin_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&spinV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (fn_adequacy (r := 0) truePre truePost (φ := fun _ => True) spin_spec es' σ' hsteps).1

/-- **A function written as a value is safe**: from the empty heap, no thread of any reachable
configuration of `staticSpin ()` is stuck (`fn_adequacy_init`, with `loopV` registered from the
start at the level `0`). -/
theorem staticSpin_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&staticSpinV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  letI : LabelGS Nat FBase (Over NoLabels RegF) NoLabels :=
    ⟨noLabelDec (GF := Over NoLabels RegF)⟩
  (fn_adequacy_init (GF := Over NoLabels RegF) (U := NoLabels) (r := 0) truePre truePost
    [hl_val((&loopV, #()))] (φ := fun _ => True) staticSpin_spec es' σ' hsteps).1

end Closed

end Closures
end NoStepIndex

end

end
