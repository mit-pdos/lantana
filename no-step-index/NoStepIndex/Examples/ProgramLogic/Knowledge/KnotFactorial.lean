import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask

/-! # Landin's knot computing the factorial

Claims with an argument and a functional postcondition, closed both ways on one program
(`docs/consistent-knowledge.md` §2.2). `fact l` calls whatever the cell `l` holds; `main` stores
it into the cell and calls it at `#5`. The cell, its labels and its handle are those of
`Examples/ProgramLogic/Knowledge/StoredTask.lean`. Partial correctness by the guard, with no
induction on `n` (`fact_isFact`, `main_safe`), also for the knot `λ n, (!#l) n` (`knot_isFact`);
total correctness by the order on the argument, which excludes the knot (`fact_isFactT`,
`main_total`). The invariant is allocated after the store, from a body that uses its own handle
(`cellInv_alloc_self`), so no initial function with claims is needed.

Main statements: `fact_isFact`, `knot_isFact`, `main_safe`, `main_total`. -/

noncomputable section

namespace NoStepIndex
namespace Knowledge.KnotFactorial
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Knowledge.StoredTask (CellU CellGF WProp cellInv)

/-! ## The factorial -/

/-- The factorial, on `Nat`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

/-! ## The setting: a cell holding a function and its claims -/

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The interpretation at the knowledge `G`: the cell `l` holds a value `f` together with the
persistent claims `(f, n)` for every argument `n`. (An `abbrev`, so that the proof mode sees the
existential.) -/
abbrev cellInterp (G : Val × Nat → WProp I B) : (r : I) → LabelAt B CellGF CellU r → WProp I B
  | _, .cell l => iprop(∃ f : Val, l ↦ f ∗ □ ∀ n : Nat, G (f, n))

theorem cellInterp_decBelow {G : Val × Nat → WProp I B} {b : I} (hG : FitsAll b G) :
    DecBelow (dec (cellInterp G)) b :=
  DecBelow.dec_of_fits fun _ x _ => by
    cases x with
    | cell l => exact Fits.exists fun f =>
        (fits_pointsTo _ _ _).sep (Fits.forall fun n => hG (f, n)).intuitionistically

variable {N : Name → Prop} {r : I} {l : Loc} {f : Val} {n : Nat}

theorem cellInv_acc {G : Val × Nat → WProp I B} {S E : NSet (IName I)}
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellInterp G)) E (NSet.diff E (nspace r N))
      iprop(cellInterp G r (.cell l) ∗
        (cellInterp G r (.cell l) -∗
          fupd S (dec (cellInterp G)) (NSet.diff E (nspace r N)) E emp)) :=
  invAt_acc (CellU.cell l) hS hE

theorem cellInv_alloc_self {G : Val × Nat → WProp I B} {E : NSet (IName I)}
    (hN : NSet.Infinite N) :
    iprop(l ↦ f ∗ (cellInv N r l -∗ □ ∀ n, G (f, n))) ⊢
      fupd (below (Rank.succ r)) (dec (cellInterp G)) E E (cellInv N r l) := by
  iintro ⟨Hl, Hf⟩
  iapply invAt_alloc_self (CellU.cell l) hN (nspace_subset_below (Rank.lt_succ r))
  iintro #Hinv
  iexists f
  isplitl [Hl]
  · iexact Hl
  · iapply Hf
    iexact Hinv

theorem gwp_load_cell {G : Val × Nat → WProp I B} {J : CallSpec (WProp I B) (IName I) Exp Val}
    {X Y : NSet (IName I) × Exp × (Val → WProp I B) → WProp I B} {Φ : Val → WProp I B} :
    cellInv N r l ∗ (∀ f, □ (∀ n, G (f, n)) -∗ Φ f) ⊢
      gwp (below (Rank.succ r)) (dec (cellInterp G)) J X Y (below (Rank.succ r)) hl(!#l) Φ := by
  iintro ⟨#Hinv, HΦ⟩
  imod cellInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r))
    (nspace_subset_below (Rank.lt_succ r)) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply HΦ
  iexact Hf

/-! ## The claims: what is known at the rank `Rank.succ r` -/

/-- The claims of the rank `b`: a claim is a pair `(f, n)` of a value and an argument; it is
about the call `f #n` at the mask `below b`, with the postcondition that the call returns
`#(factorial n)`. (An `abbrev`, so that the proof mode sees the projections.) -/
abbrev factClaims (b : I) :
    Claims (WProp I B) (IName I) (Label I B CellGF CellU) Exp Val (Val × Nat) where
  dec G := dec (cellInterp G)
  mask _ := below b
  expr c := hl(v(&c.1) #(c.2))
  post _ c v := iprop(⌜v = hl_val(#(factorial c.2))⌝)

theorem factClaims_atRank (b : I) : (factClaims (B := B) b).AtRank b where
  fits_wsat _ hG := haveI := cellInterp_decBelow hG; fits_wsat
  mask_subset _ := NSet.Subset.refl _
  fits_post _ _ _ _ := fits_pure b _
  fits_stateInterp σ := fits_heapInterp b (heapOf σ)
  fits_forkPost _ := fits_true b

/-- The knowledge of the development: what is known at the rank `Rank.succ r`, over the names below
`Rank.succ r`. -/
def factKnow (r : I) : Val × Nat → WProp I B :=
  (factClaims (Rank.succ r)).known (below (Rank.succ r)) ∅

/-- `f` computes the factorial at `n`, at the rank `r`: the claim `(f, n)` of the knowledge of the
development. -/
abbrev isFact (r : I) (f : Val) (n : Nat) : WProp I B := factKnow r (f, n)

/-- The decoder of the development: the cell holds a function with its claims at every
argument. -/
abbrev factDec (r : I) : Label I B CellGF CellU → WProp I B := dec (cellInterp (factKnow r))

theorem fits_isFact : Fits (Rank.succ r) (isFact (B := B) r f n) :=
  (factClaims_atRank (Rank.succ r)).fits_known (f, n)

theorem isFact_pwp :
    isFact (B := B) r f n ⊢ pwp (below (Rank.succ r)) (factDec r) ∅ ⊥ (below (Rank.succ r))
      hl(v(&f) #(n)) (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) :=
  Claims.known_plain

/-! ## Landin's knot computing the factorial -/

/-- The factorial through the cell `l`: the recursive call is a call of the content of the
cell. -/
def fact (l : Loc) : Val := hl_val(λ n, if n = #0 then #1 else n * (!#l) (n - #1))

theorem fact_def : fact l = hl_val(λ n, if n = #0 then #1 else n * (!#l) (n - #1)) := rfl

/-- `fact l` computes the factorial, from the handle of the cell, with no induction on the
argument (`Claims.known_intro_pure_step`): at `k + 1` it runs the claim `(f', k)` of whatever the
cell holds (`Claims.gwp_run`). -/
theorem fact_isFact : cellInv N r l ⊢ isFact (B := B) r (fact l) n := by
  refine (factClaims (Rank.succ r)).known_intro_pure_step
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G _ => ?_
  hl_norm
  iintro #Hinv
  cases n with
  | zero =>
    hl_pures
    hl_value
    ipureintro
    rfl
  | succ k =>
    hl_pures
    hl_bind
    iapply gwp_load_cell
    isplitl []
    · iexact Hinv
    iintro %f' #Hf'
    hl_bind
    iapply (factClaims (Rank.succ r)).gwp_run (c := (f', k)) CallSpec.le_union_left
      (NSet.Subset.refl _) rfl
    isplitl []
    · iapply Hf'
    iintro %v %hv
    subst hv
    hl_pures
    hl_value
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

/-- The knot: the function that calls the content of the cell `l` at its own argument. -/
def knot (l : Loc) : Val := hl_val(λ n, (!#l) n)

/-- Partial correctness is not termination: the knot has every claim of the factorial, from the
handle of the cell, by running the claim of what it reads (`Claims.gwp_run_post`); stored in the
cell and called, it diverges. -/
theorem knot_isFact : cellInv N r l ⊢ isFact (B := B) r (knot l) n := by
  refine (factClaims (Rank.succ r)).known_intro_pure_step
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G _ => ?_
  hl_norm
  iintro #Hinv
  hl_bind
  iapply gwp_load_cell
  isplitl []
  · iexact Hinv
  iintro %f' #Hf'
  iapply (factClaims (Rank.succ r)).gwp_run_post (c := (f', n)) CallSpec.le_union_left
    (NSet.Subset.refl _) rfl
  iapply Hf'

/-! ## A closed program: the factorial through the store -/

/-- Allocate a cell holding `#0`, store the factorial through the cell into it, and call the
content of the cell at `#5`. -/
def main : Exp :=
  hl(let r := ref(#0); r ← (λ n, if n = #0 then #1 else n * (!r) (n - #1)); (!r) #5)

theorem main_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (below (Rank.succ r)) (factDec (B := B) r) ∅ ⊥ (below (Rank.succ r)) main
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  rw [← fact_def]
  iapply gwp_store $$ Hl
  iintro Hl
  hl_pures
  imod cellInv_alloc_self (G := factKnow r) (N := N) (r := r) hN $$ [Hl] with #Hinv
  · isplitl [Hl]
    · iexact Hl
    · iintro #Hinv
      imodintro
      iintro %n
      iapply fact_isFact
      iexact Hinv
  hl_bind
  iapply gwp_load_cell
  isplitl []
  · iexact Hinv
  iintro %f #Hf
  iapply gwp_wand
  isplitl []
  · iapply isFact_pwp (n := 5)
    iapply Hf
  iintro %v %hv
  ipureintro
  rw [hv]
  rfl

/-- From the empty heap, no thread of `main` gets stuck, and if the main thread returns a value,
it is `#120` (`pwp_adequacy_heap`, with the cell at the rank `0`). -/
theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ ∀ v, es'.head? = some (ofVal v) → v = hl_val(#120) :=
  pwp_adequacy_heap (S := below (Rank.succ (0 : Nat)))
    (d := factDec (I := Nat) (B := HeapBase Unit) 0)
    (φ := fun v => v = hl_val(#120)) (main_pwp (N := fun _ => True) NSet.infinite_univ)
    es' σ' hsteps

/-! ## Total correctness: the claims ordered by the argument -/

/-- The order of the claims: by their argument. -/
def factLt (c c' : Val × Nat) : Prop := c.2 < c'.2

theorem factLt_wf : WellFounded factLt := (measure (Prod.snd : Val × Nat → Nat)).wf

/-- The knowledge of the development of total correctness: what is known of total correctness at
the rank `Rank.succ r`, for the order by the argument. -/
def factKnowT (r : I) : Val × Nat → WProp I B :=
  (factClaims (Rank.succ r)).tknown factLt (below (Rank.succ r))

/-- `f` computes the factorial at `n` and terminates, at the rank `r`: the claim `(f, n)` of the
knowledge of total correctness. -/
abbrev isFactT (r : I) (f : Val) (n : Nat) : WProp I B := factKnowT r (f, n)

/-- The decoder of the development of total correctness. -/
abbrev factDecT (r : I) : Label I B CellGF CellU → WProp I B := dec (cellInterp (factKnowT r))

theorem fits_isFactT : Fits (Rank.succ r) (isFactT (B := B) r f n) :=
  (factClaims_atRank (Rank.succ r)).fits_tknown (f, n)

theorem isFactT_twp :
    isFactT (B := B) r f n ⊢ twp (below (Rank.succ r)) (factDecT r) (below (Rank.succ r))
      hl(v(&f) #(n)) (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) :=
  Claims.tknown_total factLt_wf (f, n)

theorem twp_load_cell {G : Val × Nat → WProp I B} {Φ : Val → WProp I B} :
    cellInv N r l ∗ (∀ f, □ (∀ n, G (f, n)) -∗ Φ f) ⊢
      twp (below (Rank.succ r)) (dec (cellInterp G)) (below (Rank.succ r)) hl(!#l) Φ := by
  iintro ⟨#Hinv, HΦ⟩
  imod cellInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r))
    (nspace_subset_below (Rank.lt_succ r)) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply twp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply HΦ
  iexact Hf

/-- `fact l` computes the factorial and terminates, from the handle of the cell
(`Claims.tknown_intro`): the claim `(f', k)` it runs at `k + 1` is below `(fact l, k + 1)`. -/
theorem fact_isFactT : cellInv N r l ⊢ isFactT (B := B) r (fact l) n := by
  refine Claims.tknown_intro fun G _ hrun => ?_
  iintro #Hinv
  hl_rec
  cases n with
  | zero =>
    hl_pures
    hl_value
    ipureintro
    rfl
  | succ k =>
    hl_pures
    hl_bind
    iapply twp_load_cell
    isplitl []
    · iexact Hinv
    iintro %f' #Hf'
    hl_bind
    iapply twp_wand
    isplitl []
    · iapply hrun (f', k) (Nat.lt_succ_self k)
      iapply Hf'
    iintro %v %hv
    subst hv
    hl_pures
    hl_value
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

theorem main_twp (hN : NSet.Infinite N) :
    ⊢ twp (below (Rank.succ r)) (factDecT (B := B) r) (below (Rank.succ r)) main
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold main
  hl_bind
  iapply twp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  rw [← fact_def]
  iapply twp_store $$ Hl
  iintro Hl
  hl_pures
  imod cellInv_alloc_self (G := factKnowT r) (N := N) (r := r) hN $$ [Hl] with #Hinv
  · isplitl [Hl]
    · iexact Hl
    · iintro #Hinv
      imodintro
      iintro %n
      iapply fact_isFactT
      iexact Hinv
  hl_bind
  iapply twp_load_cell
  isplitl []
  · iexact Hinv
  iintro %f #Hf
  iapply twp_wand
  isplitl []
  · iapply isFactT_twp (n := 5)
    iapply Hf
  iintro %v %hv
  ipureintro
  rw [hv]
  rfl

/-- The run of `main` from the empty heap terminates (`twp_total_heap`, with the cell at the rank
`0`). -/
theorem main_total : Relation.StronglyNormalizing ErasedStep ([main], (default : State)) :=
  twp_total_heap (S := below (Rank.succ (0 : Nat)))
    (d := factDecT (I := Nat) (B := HeapBase Unit) 0)
    (main_twp (N := fun _ => True) NSet.infinite_univ)

end Knowledge.KnotFactorial
end NoStepIndex

end
