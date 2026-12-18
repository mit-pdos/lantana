module

public import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask

/-! # Landin's knot computing the factorial

Claims with an argument and a functional postcondition, closed both ways on one program
(`docs/consistent-knowledge.md` §2.2). `fact l` calls whatever the heap cell `l` holds; `main`
stores it into the heap cell and calls it at `#5`. The heap cell, its labels and its handle are
those of `Examples/ProgramLogic/Knowledge/StoredTask.lean`: the claims are at the full mask, and
they are known under the bound `.rank (Rank.succ r)`, as they are stored in the invariant of rank
`r`. Partial correctness by the guard, with no induction on `n` (`fact_isFact`, `main_safe`), also
for the knot `λ n, (!#l) n` (`knot_isFact`). Total correctness by the order on the argument, which
excludes the knot (`fact_isFactT`, `main_total`). The rules of the heap cell hold under every bound
that contains the rank `r`; both closed programs are under the top, where the claim read from the
heap cell runs (`gwp_mono_bound`, `twp_mono_bound`). The invariant is allocated after the store,
from a body that uses its own handle (`cellInv_alloc_self`), so no initial function with claims is
needed.

Main statements: `fact_isFact`, `knot_isFact`, `main_safe`, `main_total`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.KnotFactorial
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals
open Knowledge.StoredTask (CellU CellGF Base WProp cellInv cellInv_acc)

/-! ## The factorial -/

/-- The factorial, on `Nat`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

/-! ## The setting: a heap cell holding a function and its claims -/

/-- The interpretation at the knowledge `G`: the heap cell `l` holds a value `f` together with the
persistent claims `(f, n)` for every argument `n`. (An `abbrev`, so that the proof mode sees the
existential.) -/
abbrev cellInterp (G : Val × Nat → WProp) : (r : Ordinal.{0}) → LabelAt Base CellGF CellU r → WProp
  | _, .cell l => iprop(∃ f : Val, l ↦ f ∗ □ ∀ n : Nat, G (f, n))

theorem cellInterp_decBelow {G : Val × Nat → WProp} {b : Ordinal.{0}} (hG : FitsAll b G) :
    DecBelow (dec (cellInterp G)) b :=
  DecBelow.dec_of_fits fun _ x _ => by
    cases x with
    | cell l => exact Fits.exists fun f =>
        (fits_pointsTo _ _ _).sep (Fits.forall fun n => hG (f, n)).intuitionistically

variable {N : NSet Name} {r : Ordinal.{0}} {l : Loc} {f : Val} {n : Nat} {β : Bound Ordinal.{0}}

theorem cellInv_alloc_self {G : Val × Nat → WProp} [RankIn r β] {E : NSet Name}
    (N : NSet Name) [InfiniteNames N] :
    iprop(l ↦ f ∗ (cellInv N r l -∗ □ ∀ n, G (f, n))) ⊢
      fupd β (dec (cellInterp G)) E E (cellInv N r l) := by
  iintro ⟨Hl, Hf⟩
  iapply invAt_alloc_self (CellU.cell l) N
  iintro #Hinv
  iexists f
  iframe Hl
  iapply Hf $$ Hinv

theorem gwp_load_cell {G : Val × Nat → WProp} [RankIn r β] {J : CallSpec Base CellGF Exp Val}
    {X Y : Conf Base CellGF Exp Val → WProp} {Φ : Val → WProp} :
    cellInv N r l ⊢ (∀ f, □ (∀ n, G (f, n)) -∗ Φ f) -∗
      gwp β (dec (cellInterp G)) J X Y NSet.univ hl(!#l) Φ := by
  iintro #Hinv HΦ
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  iapply HΦ $$ Hf

/-! ## The claims: what is known under the bound `.rank (Rank.succ r)` -/

/-- The claims: a claim is a pair `(f, n)` of a value and an argument; it is about the call
`f #n` at the full mask, with no precondition and the postcondition that the call returns
`#(factorial n)`. (An `abbrev`, so that the proof mode sees the projections.) -/
abbrev factClaims : Claims Base CellGF CellU Exp Val (Val × Nat) where
  dec G := dec (cellInterp G)
  mask _ := NSet.univ
  expr c := hl(v(&c.1) #(c.2))
  pre _ _ := iprop(True)
  post _ c v := iprop(⌜v = hl_val(#(factorial c.2))⌝)

/-- The claims are at every rank `b`: the decoder of a knowledge that fits at `b` fits below
`b`. -/
theorem factClaims_atRank (b : Ordinal.{0}) : factClaims.AtRank b where
  decBelow _ hG := cellInterp_decBelow hG
  fits_pre _ _ _ := fits_true b
  fits_post _ _ _ _ := fits_pure b _
  fits_stateInterp σ := fits_heapInterp b (heapOf σ)
  fits_forkPost _ := fits_true b

/-- The knowledge of the development: what is known under the bound `.rank (Rank.succ r)`, which
fits at `Rank.succ r` and is stored in the invariant of rank `r`. -/
def factKnow (r : Ordinal.{0}) : Val × Nat → WProp :=
  factClaims.known (.rank (Rank.succ r)) ∅

/-- `f` computes the factorial at `n`, at the rank `r`: the claim `(f, n)` of the knowledge of the
development. -/
abbrev isFact (r : Ordinal.{0}) (f : Val) (n : Nat) : WProp := factKnow r (f, n)

/-- The decoder of the development: the heap cell holds a function with its claims at every
argument. -/
abbrev factDec (r : Ordinal.{0}) : Label Ordinal.{0} Base CellGF CellU → WProp :=
  dec (cellInterp (factKnow r))

theorem fits_isFact : Fits (Rank.succ r) (isFact r f n) :=
  (factClaims_atRank (Rank.succ r)).fits_known (f, n)

theorem isFact_pwp :
    isFact r f n ⊢ pwp (.rank (Rank.succ r)) (factDec r) ∅ ⊥ NSet.univ hl(v(&f) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) :=
  Claims.known_plain.trans (sep_true_mpr.trans wand_elim_left)

/-! ## Landin's knot computing the factorial -/

/-- The factorial through the heap cell `l`: the recursive call is a call of the content of the
heap cell. -/
def fact (l : Loc) : Val := hl_val(λ n, if n = #0 then #1 else n * (!#l) (n - #1))

theorem fact_def : fact l = hl_val(λ n, if n = #0 then #1 else n * (!#l) (n - #1)) := rfl

/-- `fact l` computes the factorial, from the handle of the heap cell, with no induction on the
argument (`Claims.known_intro_pure_step`): at `k + 1` it runs the claim `(f', k)` of whatever the
heap cell holds (`Claims.gwp_run`). -/
theorem fact_isFact : cellInv N r l ⊢ isFact r (fact l) n := by
  refine factClaims.known_intro_pure_step
    purePrimStep_beta fun G _ => ?_
  iintro #Hinv -
  wp_expr_simp
  cases n with
  | zero =>
    wp_pures
    ipureintro
    rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    wp_bind
    iapply gwp_load_cell $$ Hinv
    iintro %f' #Hf'
    wp_bind
    iapply factClaims.gwp_run (c := (f', k)) CallSpec.le_union_left
      subset_refl rfl
    isplitl []
    · iapply Hf'
    isplitr
    · itrivial
    iintro %v %hv
    subst hv
    wp_pures
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

/-- The knot: the function that calls the content of the heap cell `l` at its own argument. -/
def knot (l : Loc) : Val := hl_val(λ n, (!#l) n)

/-- Partial correctness is not termination: the knot has every claim of the factorial, from the
handle of the heap cell, by running the claim of what it reads (`Claims.gwp_run_post`); stored in
the heap cell and called, it diverges. -/
theorem knot_isFact : cellInv N r l ⊢ isFact r (knot l) n := by
  refine factClaims.known_intro_pure_step
    purePrimStep_beta fun G _ => ?_
  iintro #Hinv -
  wp_expr_simp
  wp_bind
  iapply gwp_load_cell $$ Hinv
  iintro %f' #Hf'
  iapply factClaims.gwp_run_post (c := (f', n)) CallSpec.le_union_left
    subset_refl rfl
  isplitl []
  · iapply Hf'
  · itrivial

/-! ## A closed program: the factorial through the store -/

/-- Allocate a heap cell holding `#0`, store the factorial through the heap cell into it, and
call its content at `#5`. -/
def main : Exp :=
  hl(let r := ref(#0); r ← (λ n, if n = #0 then #1 else n * (!r) (n - #1)); (!r) #5)

/-- The closed program, under the top, with the heap cell at any rank `r`: the claim read from
the heap cell, known under the bound `.rank (Rank.succ r)`, runs under the top
(`gwp_mono_bound`). -/
theorem main_pwp (N : NSet Name) [InfiniteNames N] :
    ⊢ pwp ⊤ (factDec r) ∅ ⊥ NSet.univ main (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold main
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  rw [← fact_def]
  iapply gwp_store $$ Hl
  iintro Hl
  wp_pures
  imod cellInv_alloc_self (G := factKnow r) (r := r) N $$ [Hl] with #Hinv
  · iframe Hl
    iintro #Hinv
    imodintro
    iintro %n
    iapply fact_isFact $$ Hinv
  wp_bind
  iapply gwp_load_cell $$ Hinv
  iintro %f #Hf
  iapply gwp_wand
  isplitl []
  · ihave Hrun := isFact_pwp (n := 5) $$ Hf
    iapply gwp_mono_bound $$ Hrun
  iintro %v %hv
  ipureintro
  rw [hv]
  rfl

/-- From every state, no thread of `main` gets stuck, and if the main thread returns a value, it
is `#120` (`pwp_adequacy_heap`, with the heap cell at the rank `0`). -/
theorem main_safe (σ : State) : Adequate main σ (fun v => v = hl_val(#120)) :=
  pwp_adequacy_heap (main_pwp (r := (0 : Ordinal.{0})) NSet.univ)

/-! ## Total correctness: the claims ordered by the argument -/

/-- The order of the claims: by their argument. -/
def factLt (c c' : Val × Nat) : Prop := c.2 < c'.2

theorem factLt_wf : WellFounded factLt := (measure (Prod.snd : Val × Nat → Nat)).wf

/-- The knowledge of the development of total correctness: what is known of total correctness
under the bound `.rank (Rank.succ r)`, for the order by the argument. -/
def factKnowT (r : Ordinal.{0}) : Val × Nat → WProp :=
  factClaims.tknown factLt (.rank (Rank.succ r))

/-- `f` computes the factorial at `n` and terminates, at the rank `r`: the claim `(f, n)` of the
knowledge of total correctness. -/
abbrev isFactT (r : Ordinal.{0}) (f : Val) (n : Nat) : WProp := factKnowT r (f, n)

/-- The decoder of the development of total correctness. -/
abbrev factDecT (r : Ordinal.{0}) : Label Ordinal.{0} Base CellGF CellU → WProp :=
  dec (cellInterp (factKnowT r))

theorem fits_isFactT : Fits (Rank.succ r) (isFactT r f n) :=
  (factClaims_atRank (Rank.succ r)).fits_tknown (f, n)

theorem isFactT_twp :
    isFactT r f n ⊢ twp (.rank (Rank.succ r)) (factDecT r) NSet.univ hl(v(&f) #(n))
      (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) :=
  (Claims.tknown_total factLt_wf (f, n)).trans (sep_true_mpr.trans wand_elim_left)

theorem twp_load_cell {G : Val × Nat → WProp} [RankIn r β] {Φ : Val → WProp} :
    cellInv N r l ⊢ (∀ f, □ (∀ n, G (f, n)) -∗ Φ f) -∗
      twp β (dec (cellInterp G)) NSet.univ hl(!#l) Φ := by
  iintro #Hinv HΦ
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply twp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  iapply HΦ $$ Hf

/-- `fact l` computes the factorial and terminates, from the handle of the heap cell
(`Claims.tknown_intro`): the claim `(f', k)` it runs at `k + 1` is below `(fact l, k + 1)`. -/
theorem fact_isFactT : cellInv N r l ⊢ isFactT r (fact l) n := by
  refine Claims.tknown_intro fun G _ hrun => ?_
  iintro #Hinv -
  wp_rec
  cases n with
  | zero =>
    wp_pures
    ipureintro
    rfl
  | succ k =>
    have htest : decide (((k + 1 : Nat) : Int) = 0) = false := decide_eq_false (by omega)
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [htest]
    wp_pures
    isimp only [hdec]
    wp_bind
    iapply twp_load_cell $$ Hinv
    iintro %f' #Hf'
    wp_bind
    iapply twp_wand
    isplitl []
    · ihave Hrun := hrun (f', k) (Nat.lt_succ_self k) $$ Hf'
      iapply Hrun
      itrivial
    iintro %v %hv
    subst hv
    wp_pures
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

/-- The closed program of total correctness, under the top, with the heap cell at any rank `r`:
the claim read from the heap cell, known under the bound `.rank (Rank.succ r)`, terminates under
the top (`twp_mono_bound`). -/
theorem main_twp (N : NSet Name) [InfiniteNames N] :
    ⊢ twp ⊤ (factDecT r) NSet.univ main
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold main
  wp_bind
  iapply twp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  rw [← fact_def]
  iapply twp_store $$ Hl
  iintro Hl
  wp_pures
  imod cellInv_alloc_self (G := factKnowT r) (r := r) N $$ [Hl] with #Hinv
  · iframe Hl
    iintro #Hinv
    imodintro
    iintro %n
    iapply fact_isFactT $$ Hinv
  wp_bind
  iapply twp_load_cell $$ Hinv
  iintro %f #Hf
  iapply twp_wand
  isplitl []
  · ihave Hrun := isFactT_twp (n := 5) $$ Hf
    iapply twp_mono_bound $$ Hrun
  iintro %v %hv
  ipureintro
  rw [hv]
  rfl

/-- The run of `main` from every state terminates (`twp_total_heap`, with the heap cell at the
rank `0`). -/
theorem main_total (σ : State) : Relation.StronglyNormalizing ErasedStep ([main], σ) :=
  twp_total_heap (main_twp (r := (0 : Ordinal.{0})) NSet.univ)

end Knowledge.KnotFactorial
end NoStepIndex

end
