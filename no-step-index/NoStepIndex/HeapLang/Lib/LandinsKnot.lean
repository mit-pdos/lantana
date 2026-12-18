module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Landin's knot

Iris-Lean's Landin's knot (`Iris.HeapLang.Lib.LandinsKnot`) at a signature `S`: `landinsKnot F`
ties the functional `F` through a heap cell `r`, which it sets to the function `λ x, F (!r) x`,
and returns that function. The function calls whatever the cell holds, so its specification is a
claim about itself: the cell's invariant stores it as a known call claim, and the knot is
recursion through the heap with no step index.

The cell `l` holds a function `f` that is known to return `Q a` at each argument `arg a`: the
body of the invariant is `∃ f, l ↦ f ∗ □ ∀ a, known(WP f (arg a) {{ v, Q a v }})` (`knotInv`).
The argument is a value, given by an index `a : α`, with no resource: a call claim has no
precondition. The claim of the tied function is known by its first step
(`Theory.known_intro_pure_step`): after it, the claims that the invariant gives at a knowledge `G`
run at `G` (`gwp_run`), and from them `F` gives the claim's postcondition. The specification of
`F`, Iris-Lean's premise of `wp_landinsKnot`, holds at every knowledge `G` and call specification
`J`; the specification of the knot is at what is known, where a known claim runs.

The total version stores total call claims, whose measure `μ a` decreases at each recursive call
(`knotTotalInv`, `landinsKnot_total_spec`): the specification of `F` uses the function only at
the arguments of a smaller measure.

## Main statements
`landinsKnot_spec`, `landinsKnot_total_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.LandinsKnot
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Formula
open scoped Sig

/-- Tie the knot of `f`: a cell holds the function that calls `f` at the content of the cell, and
that function is returned. -/
def landinsKnot : Val := hl_val(λ f, let r := ref(λ x, x); r ← (λ x, f (!r) x); !r)

/-- The namespace of the invariants of the knots. -/
abbrev landinN : Namespace := nroot.@"landin"

variable {S : Sig} {α : Type} (arg : α → Val) {P : α → Val → S.Know → S.iProp}

/-! ## Partial correctness -/

/-- The body of the invariant of the cell `l` of the knot: it holds a function that is known to
return `Q a` at every argument `arg a`. -/
def knotInv (Q : α → Val → S.Code) (l : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val => Code.sep ↑(l ↦ f)
    (Code.box (Code.forallData.{0} fun a : α =>
      known(WP hl(v(&f) v(&(arg a))) {{ v, Q a v }})))

/-- The body means, at `G`, that the cell holds a function of which `G` holds the claims. -/
instance knotInv_reads (Q : α → Val → S.Code) (l : Loc) :
    (knotInv arg Q l).Reads fun G => iprop(∃ f : Val, l ↦ f ∗
      □ ∀ a, known[G](WP hl(v(&f) v(&(arg a))) {{ v, Q a v }})) := by
  unfold knotInv; infer_instance

/-- The knot of `F` returns `Q a` at `arg a` if `F`, given a function that returns `Q a'` at every
`arg a'`, returns `Q a` at `arg a`, at every knowledge `G` and call specification `J` (Iris-Lean's
`wp_landinsKnot`). -/
theorem landinsKnot_spec (Q : α → Val → S.Code) [hQ : ∀ a v, (Q a v).Reads (P a v)] (F : Val)
    (hF : ∀ (G : S.Know) (J : CallSpec S.Base S.GF Exp Val) (f : Val) (a : α)
      (Φ : Val → S.iProp),
      ⊢ (□ ∀ a' (Ψ : Val → S.iProp), (∀ v, P a' v G -∗ Ψ v) -∗
          WP[J] hl(v(&f) v(&(arg a'))) @ G ; ⊤ {{ Ψ }}) -∗
        (∀ v, P a v G -∗ Φ v) -∗ WP[J] hl(v(&F) v(&f) v(&(arg a))) @ G ; ⊤ {{ Φ }})
    (a : α) :
    {{ True }} hl(v(&landinsKnot) v(&F) v(&(arg a))) @ S.known; ⊤
    {{ v, RET v; P a v S.known }} := by
  wp_start
  -- The claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (l : Loc) (a : α), inv landinN (knotInv arg Q l) ⊢
      known(WP hl(v(&(hl_val(λ x, v(&F) (!#l) x))) v(&(arg a))) {{ v, Q a v }}) := by
    intro l a
    refine S.theory.known_intro_pure_step purePrimStep_beta fun G _ => ?_
    iintro #Hinv
    wp_expr_simp
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists f
      iframe Hl Hf
    imodintro
    iapply hF G _ f a
    · iintro !> %a' %Ψ HΨ
      iapply gwp_run (E := ⊤) (p := Q a') CallSpec.le_union_left
        Iris.Std.LawfulSet.subset_refl rfl
      isplitl []
      · iapply Hf
      · iintro %v Hv
        rw [(hQ a' v).pred_eq]
        iapply HΨ $$ Hv
    · iintro %v Hv
      rw [(hQ a v).pred_eq]
      iexact Hv
  iintro %Φ - HΦ
  wp_bind (v(&landinsKnot) _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotInv arg Q l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hl
    iintro !> %a'
    iapply hknown l a' $$ Hinv
  iapply Sig.known_wp_wand (p := Q a) $$ [] HΦ
  iapply hknown l a $$ Hinv

/-! ## Total correctness -/

variable (μ : α → Nat)

/-- The body of the invariant of the cell `l` of the knot, for total correctness: it holds a
function that is known to return `Q a` at every argument `arg a`, by a run of the measure `μ a`. -/
def knotTotalInv (Q : α → Val → S.Code) (l : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val => Code.sep ↑(l ↦ f)
    (Code.box (Code.forallData.{0} fun a : α =>
      known(WP hl(v(&f) v(&(arg a))) [{ v, Q a v }] at (μ a))))

/-- The body means, at `G`, that the cell holds a function of which `G` holds the total
claims. -/
instance knotTotalInv_reads (Q : α → Val → S.Code) (l : Loc) :
    (knotTotalInv arg μ Q l).Reads fun G => iprop(∃ f : Val, l ↦ f ∗
      □ ∀ a, known[G](WP hl(v(&f) v(&(arg a))) [{ v, Q a v }] at (μ a))) := by
  unfold knotTotalInv; infer_instance

/-- The knot of `F` returns `Q a` at `arg a` and terminates if `F`, given a function that returns
`Q a'` at every `arg a'` of a smaller measure and terminates, returns `Q a` at `arg a` and
terminates, at every knowledge `G`. -/
theorem landinsKnot_total_spec (Q : α → Val → S.Code) [hQ : ∀ a v, (Q a v).Reads (P a v)]
    (F : Val)
    (hF : ∀ (G : S.Know) (f : Val) (a : α) (Φ : Val → S.iProp),
      ⊢ (□ ∀ a' (Ψ : Val → S.iProp), ⌜μ a' < μ a⌝ -∗ (∀ v, P a' v G -∗ Ψ v) -∗
          WP hl(v(&f) v(&(arg a'))) @ G ; ⊤ [{ Ψ }]) -∗
        (∀ v, P a v G -∗ Φ v) -∗ WP hl(v(&F) v(&f) v(&(arg a))) @ G ; ⊤ [{ Φ }])
    (a : α) :
    [{ True }] hl(v(&landinsKnot) v(&F) v(&(arg a))) @ S.known; ⊤
    [{ v, RET v; P a v S.known }] := by
  wp_start
  -- The total claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (l : Loc) (a : α), inv landinN (knotTotalInv arg μ Q l) ⊢
      known(WP hl(v(&(hl_val(λ x, v(&F) (!#l) x))) v(&(arg a))) [{ v, Q a v }] at (μ a)) := by
    intro l a
    refine Sig.known_of_twp fun G _ hrun => ?_
    iintro #Hinv
    wp_rec
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists f
      iframe Hl Hf
    imodintro
    iapply hF G f a
    · iintro !> %a' %Ψ %hlt HΨ
      iapply twp_wand
      isplitl []
      · iapply hrun _ _ _ (Q a') hlt
        iapply Hf
      · iintro %v Hv
        rw [(hQ a' v).pred_eq]
        iapply HΨ $$ Hv
    · iintro %v Hv
      iexact Hv
  iintro %Φ - HΦ
  wp_bind (v(&landinsKnot) _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotTotalInv arg μ Q l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hl
    iintro !> %a'
    iapply hknown l a' $$ Hinv
  iapply twp_wand
  isplitl []
  · iapply Sig.known_twp (p := Q a)
    iapply hknown l a $$ Hinv
  · iexact HΦ

end HeapLang.LandinsKnot
end NoStepIndex

end
