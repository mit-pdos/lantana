import NoStepIndex.Examples.ProgramLogic.Knowledge.StoredTask

/-! # Landin's knot computing the factorial

Claims with an argument and a functional postcondition (`Claims`,
`NoStepIndex/ProgramLogic/Knowledge/Claims.lean`; of total correctness,
`NoStepIndex/ProgramLogic/Knowledge/ClaimsTotal.lean`; at a level of the tower,
`NoStepIndex/ProgramLogic/Combined/Claims.lean`), on HeapLang: the classic test of
reasoning about recursion through the store.

**Setting.** As in `NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean` (whose names
`CellLabel`, signature `TU`, propositions `TProp I B` over any base `B` that has a heap, base
`TBase` of the closed statements and handle `cellInv` are reused), a shared cell `l` is protected
by the invariant `cellInv N r l` of the name `cell l` at a rank `r`. The cell holds a function.
The function `factV l`,

  `λ n, if n = #0 then #1 else n * (!#l) (n - #1)`,

computes the factorial by calling whatever function the cell holds; the program `main` allocates
a cell holding `#0`, stores `factV l` into it (the closure over the cell that the program builds
is `factV l` up to unfolding: `factV_def`), and calls the content of the cell at `#5`. The
recursion goes through the store: this is Landin's knot.

* A claim is a pair `(f, n)` of a function value and an argument, about the call `f #n` at the
  mask `below b`, with the postcondition `fun v => ⌜v = #(factorial n)⌝` (`factClaims b`, a family
  of claims at the level `b`: `factClaims_atLevel`). The postcondition says what is returned.
* The decoder at a knowledge `G` (`cellDec G`): the cell holds a value `f` together with the
  persistent `∀ n, floor (Rank.succ r) (G (f, n))`, every claim of its content. The floor makes
  the decoder stratified at every knowledge (`cellDec_stratified`); at the knowledges that fit at
  `Rank.succ r` it is the identity (`cellDec_factKnow`).

**Partial correctness: the guard.** `isFact r f n` is the claim `(f, n)` of what is known over
the names below `Rank.succ r` against the empty ambient interface (`factKnow r`, `Claims.known`).
`fact_isFact` proves `isFact r (factV l) n` for every `n` from the handle, by
`Claims.known_intro_pure_step`: against an arbitrary global knowledge `G`, after the β-step, the
case `n = 0` returns `#1`; otherwise the proof reads the cell (`gwp_load_cell`) and finds a value
`f'` with the claims `G (f', m)`, runs the claim `(f', n - 1)` by the licence (`Claims.gwp_run`),
whose postcondition says that it returns `#(factorial (n - 1))`, and multiplies by `n`.

There is no induction on `n`. The claim `(f', n - 1)` is not established before the claim
`(factV l, n)`: it is a claim of an arbitrary global knowledge, and all the proof does with it is
run it. This circular justification is sound because of the guard: the validity of a claim asks
for one step of the program (here the β-step) before the licence can be used, and the closing is
coinductive (`docs/consistent-knowledge.md`, §1.7, Theorem 8). A known claim is a closed weakest
precondition with its functional postcondition (`isFact_pwp`, from `Claims.known_pwp`), and
`main_result` is the closed statement: from the empty heap no thread gets stuck, and if the main
thread returns a value it is `#120`.

Partial correctness says nothing of termination. The knot `knotV l = λ n, (!#l) n`, which calls
the content of the cell at the same argument and diverges once it is stored there, has every
claim `(knotV l, n)` by the same proof without the multiplication (`knot_isFact`).

**Total correctness: the measure.** The same claims are ordered by their argument (`factLt`, well
founded: `factLt_wf`), and `isFactT r f n` is the claim `(f, n)` of what is known of total
correctness (`factKnowT r`, `Claims.tknown`). `fact_isFactT` is proved by `Claims.tknown_intro`:
against an arbitrary global knowledge `G`, under the hypothesis `Claims.RunsBelow` that every
claim of `G` below `(factV l, n)` is a total weakest precondition. The recursive call is the
claim `(f', n - 1)`, below `(factV l, n)`, so its total weakest precondition is that hypothesis.
The proof of the claim is still not an induction on `n`; the induction is in the closing
(`Claims.tknown_twp`, by Theorem 7 of the note: induction on the well-founded order), and the
order is what excludes the knot, whose call runs the claim `(f', n)`, which is not below
`(knotV l, n)`. `main_total`: the program terminates from the empty heap.

**The cell is set up after the store.** The claims of `factV l` need the handle of the cell. The
program stores `factV l` while it still owns the cell; the invariant is then allocated from a
body that uses its own handle (`invU_alloc_self`): the claims of the content are proved from it.
No initial function with the claims is needed (`StoredTask.main` allocates its cell holding the
task `StoredTask.skipV`). No step-index and no later modality appear anywhere.

| Statement | Here |
|---|---|
| the claims `(f, n)`, at the level `b` | `factClaims`, `factClaims_atLevel` |
| a claim fits at `Rank.succ r`: it is stored in a label of rank `r` | `fits_isFact` |
| the decoder equation at rank `r` (the floor disappears) | `cellDec_factKnow` |
| a claim is a closed weakest precondition with its functional postcondition | `isFact_pwp` |
| read the cell, at any knowledge, at all hypotheses | `gwp_load_cell` |
| allocate the invariant from claims of its content that use the handle | `cellInv_alloc_fact` |
| `factV l` computes the factorial (partial correctness, no induction) | `fact_isFact` |
| the knot `λ n, (!#l) n` has the same claims | `knot_isFact` |
| no thread gets stuck; the main thread returns `#120` if it returns | `main_pwp`, `main_result` |
| the order of the claims, by the argument, is well founded | `factLt`, `factLt_wf` |
| a claim of total correctness fits at `Rank.succ r` | `fits_isFactT` |
| the decoder equation of total correctness at rank `r` | `cellDec_factKnowT` |
| a claim of total correctness is a closed total weakest precondition | `isFactT_twp` |
| read the cell, total correctness | `twp_load_cell` |
| `factV l` computes the factorial (total correctness, the call below) | `fact_isFactT` |
| the program terminates from the empty heap | `main_twp`, `main_total` |

## What was awkward

* *Natural arguments, integer values.* The claims are indexed by `Nat` and HeapLang computes on
  `Int`. After the β-step the test `n = #0` evaluates to `#(decide (↑(k + 1) = 0))`, which
  `hl_norm` does not decide for a variable, and the argument of the recursive call is
  `#(↑(k + 1) - 1)`, where the claim is about `#↑k`. The proofs split on `n` and rewrite both
  with `isimp only [show … by omega]` (as the client of
  `NoStepIndex/Examples/ProgramLogic/Labels/SameInvariantWP.lean` does); the final arithmetic is
  `factorial_succ` and `Int.natCast_mul`.
* *No factorial in the dependencies.* The package depends on Iris-Lean only (Mathlib's factorial
  is not available) and Lean's core has none, so `factorial` is defined here.
* *The claim must be named when it is run.* `Claims.gwp_run` takes the family explicitly and the
  claim implicitly; for claims that are pairs, elaboration cannot solve `?c.1 =?= f'` from the
  expression of the goal, so the claim is given: `(c := (f', k))`.
* *The claim of the development is a definition over the knowledge.* `isFact r f n` is
  `factKnow r (f, n)` by definition, and the decoder is stated at `factKnow r` so that
  `Claims.known_pwp` applies with no conversion. The proof mode matches up to reducible unfolding
  only, so a claim `factKnow r (f, 5)` read from the cell is not seen as the premise
  `isFact r f 5` of `isFact_pwp` until `unfold isFact`.
* *Introduction is asymmetric.* The partial validity is a step into the judgment, so a claim is
  introduced after a pure step given as a `PureExec` proof
  (`PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial`), after which `hl_norm`
  computes the substitution; the total validity is a `twp` goal, where `hl_rec` takes the
  β-step.
* One family of claims serves both judgments: the order is a parameter of `Claims.tknown`, and
  nothing in `factClaims` depends on it. -/

noncomputable section

namespace NoStepIndex
namespace KnotFactorial
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open StoredTask (CellLabel TBase TU TProp cellInv)

/-! ## The factorial -/

/-- The factorial, on `Nat`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The factorial of a successor. -/
theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

/-! ## The setting: a cell holding a function and its claims -/

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The decoder at the knowledge `G`: the cell `l` holds a value `f` together with the persistent
claims `(f, n)` for every argument `n`, floored at the successor of the rank of the label (so the
decoder is stratified for every `G`; at the rank where `G` fits the floor is the identity). (An
`abbrev`, so that the proof mode sees the existential.) -/
abbrev cellDec (G : Val × Nat → TProp I B) : (r : I) → TU (Carrier B (Over TU RegF) r) → TProp I B
  | r, .cell l => iprop(∃ f : Val, l ↦ f ∗ □ ∀ n : Nat, floor (Rank.succ r) (G (f, n)))

/-- The decoder is stratified at every knowledge: the floor fits. -/
instance cellDec_stratified (G : Val × Nat → TProp I B) : Stratified (cellDec G) where
  fits r u := by
    cases u with
    | cell l => exact Fits.exists fun _ =>
        (fits_pointsTo _ _ _).sep (Fits.forall fun _ => fits_floor).intuitionistically

variable {N : Name → Prop} {r : I} {l : Loc} {f : Val} {n : Nat}

/-- The accessor of the invariant of the cell `l`, at the decoder of a knowledge. -/
theorem cellInv_acc {G : Val × Nat → TProp I B} {S E : NSet (IName I)}
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellDec G)) E (NSet.diff E (nspace r N))
      iprop(cellDec G r (.cell l) ∗
        (cellDec G r (.cell l) -∗ fupd S (dec (cellDec G)) (NSet.diff E (nspace r N)) E emp)) :=
  invU_acc (GF := Over TU RegF) (U := TU) (D := cellDec G) (CellLabel.cell l) hS hE

/-- **Reading the cell**, at the decoder of any knowledge `G`, against any interface, at all
hypotheses: load the value `f` under the invariant, keep the persistent claims of `f`, and close
the invariant. -/
theorem gwp_load_cell {G : Val × Nat → TProp I B} {J : Iface (TProp I B) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I B) → TProp I B} {Φ : Val → TProp I B} :
    cellInv N r l ∗ (∀ f, □ (∀ n, floor (Rank.succ r) (G (f, n))) -∗ Φ f) ⊢
      gwp (below (Rank.succ r)) (dec (cellDec G)) J r' g' (below (Rank.succ r)) hl(!#l) Φ := by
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

/-! ## The claims: what is known at the level `Rank.succ r` -/

/-- The claims of the level `b`: a claim is a pair `(f, n)` of a value and an argument; it is
about the call `f #n` at the mask `below b`, with the postcondition that the call returns
`#(factorial n)`. (An `abbrev`, so that the proof mode sees the projections.) -/
abbrev factClaims (b : I) :
    Claims (TProp I B) (IName I) (Label I B (Over TU RegF) TU) Exp Val (Val × Nat) where
  dec G := dec (cellDec G)
  mask _ := below b
  expr c := hl(v(&c.1) #(c.2))
  post _ c v := iprop(⌜v = hl_val(#(factorial c.2))⌝)

/-- The claims of the level `b` are at the level `b`: world satisfaction over the names below `b` at
the decoder of every knowledge fits (`fits_wsat`), and so do the heap and the postconditions,
which are pure. -/
theorem factClaims_atLevel (b : I) : (factClaims (B := B) b).AtLevel b where
  wsat _ _ := fits_wsat
  mask _ := NSet.Subset.refl _
  post _ _ _ _ := fits_pure b _
  state σ := fits_heapInterp b (heapOf σ)
  fork _ := fits_true b

/-- The knowledge of the development: what is known at the level `Rank.succ r`, over the names below
`Rank.succ r`, against the empty ambient interface. -/
def factKnow (r : I) : Val × Nat → TProp I B :=
  (factClaims (Rank.succ r)).known (below (Rank.succ r)) ∅

/-- `f` computes the factorial at `n`, at the rank `r`: the claim `(f, n)` of the knowledge of the
development. -/
def isFact (r : I) (f : Val) (n : Nat) : TProp I B := factKnow r (f, n)

/-- The knowledge of the development, as claims. -/
theorem factKnow_eq : factKnow (B := B) r = fun c => isFact r c.1 c.2 := rfl

/-- The decoder of the development: the cell holds a function with its claims at every
argument. -/
abbrev factDec (r : I) : Label I B (Over TU RegF) TU → TProp I B := dec (cellDec (factKnow r))

/-- A claim of the rank `r` fits at `Rank.succ r`: it is stored at the rank `r`, as the meaning of
a name. -/
theorem fits_isFact : Fits (Rank.succ r) (isFact (B := B) r f n) :=
  (factClaims_atLevel (Rank.succ r)).fits_known (f, n)

/-- **The decoder equation** at the rank `r`: the cell holds a value `f` and the persistent claims
that `f` computes the factorial at every argument. -/
theorem cellDec_factKnow :
    cellDec (factKnow (B := B) r) r (.cell l) ⊣⊢ iprop(∃ f, l ↦ f ∗ □ ∀ n, isFact r f n) := by
  show iprop(∃ f, l ↦ f ∗ □ ∀ n, floor (Rank.succ r) (isFact r f n)) ⊣⊢ _
  simp only [floor_of_fits fits_isFact]
  exact .rfl

/-- **Use.** A claim is a closed weakest precondition for its call, with its functional
postcondition, at the decoder of the development, at the level `Rank.succ r`. -/
theorem isFact_pwp :
    isFact (B := B) r f n ⊢ pwp (below (Rank.succ r)) (factDec r) ∅ ⊥ (below (Rank.succ r))
      hl(v(&f) #(n)) (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) :=
  Claims.known_pwp

/-! ## Landin's knot computing the factorial -/

/-- The factorial through the cell `l`: the recursive call is a call of the content of the
cell. -/
def factV (l : Loc) : Val := hl_val(λ n, if n = #0 then #1 else n * (!#l) (n - #1))

/-- The factorial through the cell, unfolded: the closure value a program builds for it. -/
theorem factV_def : factV l = hl_val(λ n, if n = #0 then #1 else n * (!#l) (n - #1)) := rfl

/-- **`factV l` computes the factorial**, from the handle of the cell, at every argument, with no
induction (`Claims.known_intro_pure_step`): after the β-step, the argument `0` returns `#1`; at
`k + 1` the proof reads the cell, finds a value `f'` with its claims at the knowledge `G` it is
proved against, runs the claim `(f', k)` by the licence (`Claims.gwp_run`), which returns
`#(factorial k)`, and multiplies. -/
theorem fact_isFact : cellInv N r l ⊢ isFact (B := B) r (factV l) n := by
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
    hl_pure
    isimp only [show decide (((k + 1 : Nat) : Int) = 0) = false from decide_eq_false (by omega)]
    hl_pures
    isimp only [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]
    hl_bind
    iapply gwp_load_cell
    isplitl []
    · iexact Hinv
    iintro %f' #Hf'
    hl_bind
    iapply (factClaims (Rank.succ r)).gwp_run (c := (f', k)) Iface.le_union_left
      (NSet.Subset.refl _) rfl
    isplitl []
    · iapply floor_elim
      iapply Hf'
    iintro %v %hv
    subst hv
    hl_pures
    hl_value
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

/-- The knot: the function that calls the content of the cell `l` at its own argument. -/
def knotV (l : Loc) : Val := hl_val(λ n, (!#l) n)

/-- **Partial correctness is not termination.** The knot has every claim of the factorial, from
the handle of the cell: after the β-step it reads the cell and runs the claim `(f', n)` of what
it reads (`Claims.gwp_run_post`). Stored in the cell and called, it diverges. -/
theorem knot_isFact : cellInv N r l ⊢ isFact (B := B) r (knotV l) n := by
  refine (factClaims (Rank.succ r)).known_intro_pure_step
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G _ => ?_
  hl_norm
  iintro #Hinv
  hl_bind
  iapply gwp_load_cell
  isplitl []
  · iexact Hinv
  iintro %f' #Hf'
  iapply (factClaims (Rank.succ r)).gwp_run_post (c := (f', n)) Iface.le_union_left
    (NSet.Subset.refl _) rfl
  iapply floor_elim
  iapply Hf'

/-! ## A closed program: the factorial through the store -/

/-- Allocate a cell holding `#0`, store the factorial through the cell into it, and call the
content of the cell at `#5`. -/
def main : Exp :=
  hl(let r := ref(#0); r ← (λ n, if n = #0 then #1 else n * (!r) (n - #1)); (!r) #5)

/-- Allocation of the invariant of the cell `l` holding `f`, at the decoder of the development,
from the claims of `f`, which may use the handle (`invU_alloc_self`). -/
theorem cellInv_alloc_fact (hN : NSet.Infinite N) :
    iprop(l ↦ f ∗ (cellInv N r l -∗ □ ∀ n, isFact (B := B) r f n)) ⊢
      fupd (below (Rank.succ r)) (factDec r) (below (Rank.succ r)) (below (Rank.succ r))
        (cellInv N r l) := by
  iintro ⟨Hl, Hf⟩
  iapply invU_alloc_self (GF := Over TU RegF) (U := TU) (D := cellDec (factKnow r))
    (CellLabel.cell l) hN (nspace_subset_below (Rank.lt_succ r))
  iintro #Hinv
  iapply cellDec_factKnow.2
  iexists f
  isplitl [Hl]
  · iexact Hl
  · iapply Hf
    iexact Hinv

/-- The program returns `#120` if it returns, at the decoder of the development, at the level
`Rank.succ r`: allocate the cell, store `factV l` into it, allocate the invariant with the claims
of `factV l` (from the handle), and run the claim `(f, 5)` of the content `f` of the cell. -/
theorem main_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (below (Rank.succ r)) (factDec (B := B) r) ∅ ⊥ (below (Rank.succ r)) main
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  rw [← factV_def]
  iapply gwp_store $$ Hl
  iintro Hl
  hl_pures
  imod cellInv_alloc_fact (N := N) (r := r) hN $$ [Hl] with #Hinv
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
    unfold isFact
    iapply floor_elim
    iapply Hf
  iintro %v %hv
  ipureintro
  rw [hv]
  rfl

/-- The closed-world statement: from the empty heap, no thread of the program ever gets stuck,
and if the main thread returns a value, it is `#120` (`pwp_adequacy_heap` at the base `TBase`,
over the names below `1`, with the cell at the rank `0`). -/
theorem main_result (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ ∀ v, es'.head? = some (ofVal v) → v = hl_val(#120) :=
  pwp_adequacy_heap (S := below (Rank.succ (0 : Nat))) (d := factDec (I := Nat) (B := TBase) 0)
    (φ := fun v => v = hl_val(#120)) (main_pwp (N := fun _ => True) NSet.infinite_univ)
    es' σ' hsteps

/-! ## Total correctness: the claims ordered by the argument -/

/-- The order of the claims: by their argument. -/
def factLt (c c' : Val × Nat) : Prop := c.2 < c'.2

/-- The order of the claims is well founded. -/
theorem factLt_wf : WellFounded factLt := (measure (Prod.snd : Val × Nat → Nat)).wf

/-- The knowledge of the development of total correctness: what is known of total correctness at
the level `Rank.succ r`, for the order by the argument. -/
def factKnowT (r : I) : Val × Nat → TProp I B :=
  (factClaims (Rank.succ r)).tknown factLt (below (Rank.succ r))

/-- `f` computes the factorial at `n` and terminates, at the rank `r`: the claim `(f, n)` of the
knowledge of total correctness. -/
def isFactT (r : I) (f : Val) (n : Nat) : TProp I B := factKnowT r (f, n)

/-- The knowledge of total correctness, as claims. -/
theorem factKnowT_eq : factKnowT (B := B) r = fun c => isFactT r c.1 c.2 := rfl

/-- The decoder of the development of total correctness. -/
abbrev factDecT (r : I) : Label I B (Over TU RegF) TU → TProp I B := dec (cellDec (factKnowT r))

/-- A claim of total correctness of the rank `r` fits at `Rank.succ r`. -/
theorem fits_isFactT : Fits (Rank.succ r) (isFactT (B := B) r f n) :=
  (factClaims_atLevel (Rank.succ r)).fits_tknown (f, n)

/-- **The decoder equation** of total correctness at the rank `r`. -/
theorem cellDec_factKnowT :
    cellDec (factKnowT (B := B) r) r (.cell l) ⊣⊢ iprop(∃ f, l ↦ f ∗ □ ∀ n, isFactT r f n) := by
  show iprop(∃ f, l ↦ f ∗ □ ∀ n, floor (Rank.succ r) (isFactT r f n)) ⊣⊢ _
  simp only [floor_of_fits fits_isFactT]
  exact .rfl

/-- **Use.** A claim of total correctness is a closed total weakest precondition for its call,
with its functional postcondition, at the decoder of the development, at the level
`Rank.succ r`: the order by the argument is well founded (`Claims.tknown_twp`). -/
theorem isFactT_twp :
    isFactT (B := B) r f n ⊢ twp (below (Rank.succ r)) (factDecT r) (below (Rank.succ r))
      hl(v(&f) #(n)) (fun v => iprop(⌜v = hl_val(#(factorial n))⌝)) :=
  Claims.tknown_twp factLt_wf (f, n)

/-- **Reading the cell**, total correctness, at the decoder of any knowledge `G`. -/
theorem twp_load_cell {G : Val × Nat → TProp I B} {Φ : Val → TProp I B} :
    cellInv N r l ∗ (∀ f, □ (∀ n, floor (Rank.succ r) (G (f, n))) -∗ Φ f) ⊢
      twp (below (Rank.succ r)) (dec (cellDec G)) (below (Rank.succ r)) hl(!#l) Φ := by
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

/-- **`factV l` computes the factorial and terminates**, from the handle of the cell, at every
argument (`Claims.tknown_intro`): after the β-step, at `k + 1` the proof reads the cell and runs
the claim `(f', k)` of what it reads, which is below `(factV l, k + 1)`, by the hypothesis that
the claims below run (`Claims.RunsBelow`). -/
theorem fact_isFactT : cellInv N r l ⊢ isFactT (B := B) r (factV l) n := by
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
    hl_pure
    isimp only [show decide (((k + 1 : Nat) : Int) = 0) = false from decide_eq_false (by omega)]
    hl_pures
    isimp only [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]
    hl_bind
    iapply twp_load_cell
    isplitl []
    · iexact Hinv
    iintro %f' #Hf'
    hl_bind
    iapply twp_wand
    isplitl []
    · iapply hrun (f', k) (Nat.lt_succ_self k)
      iapply floor_elim
      iapply Hf'
    iintro %v %hv
    subst hv
    hl_pures
    hl_value
    ipureintro
    rw [factorial_succ, Int.natCast_mul]

/-- Allocation of the invariant of the cell `l` holding `f`, at the decoder of the development of
total correctness, from the claims of `f`, which may use the handle (`invU_alloc_self`). -/
theorem cellInv_alloc_factT (hN : NSet.Infinite N) :
    iprop(l ↦ f ∗ (cellInv N r l -∗ □ ∀ n, isFactT (B := B) r f n)) ⊢
      fupd (below (Rank.succ r)) (factDecT r) (below (Rank.succ r)) (below (Rank.succ r))
        (cellInv N r l) := by
  iintro ⟨Hl, Hf⟩
  iapply invU_alloc_self (GF := Over TU RegF) (U := TU) (D := cellDec (factKnowT r))
    (CellLabel.cell l) hN (nspace_subset_below (Rank.lt_succ r))
  iintro #Hinv
  iapply cellDec_factKnowT.2
  iexists f
  isplitl [Hl]
  · iexact Hl
  · iapply Hf
    iexact Hinv

/-- The program terminates and returns `#120`, at the decoder of the development of total
correctness, at the level `Rank.succ r`: the proof of `main_pwp` with the claims of total
correctness. -/
theorem main_twp (hN : NSet.Infinite N) :
    ⊢ twp (below (Rank.succ r)) (factDecT (B := B) r) (below (Rank.succ r)) main
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold main
  hl_bind
  iapply twp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  rw [← factV_def]
  iapply twp_store $$ Hl
  iintro Hl
  hl_pures
  imod cellInv_alloc_factT (N := N) (r := r) hN $$ [Hl] with #Hinv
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
    unfold isFactT
    iapply floor_elim
    iapply Hf
  iintro %v %hv
  ipureintro
  rw [hv]
  rfl

/-- The closed-world statement of total correctness: the run of the program from the empty heap
terminates (`twp_total_heap` at the base `TBase`, over the names below `1`, with the cell at the
rank `0`). -/
theorem main_total : Relation.StronglyNormalizing ErasedStep ([main], (default : State)) :=
  twp_total_heap (S := below (Rank.succ (0 : Nat))) (d := factDecT (I := Nat) (B := TBase) 0)
    (main_twp (N := fun _ => True) NSet.infinite_univ)

end KnotFactorial
end NoStepIndex

end
