module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Landin's knot

Iris-Lean's Landin's knot (`Iris.HeapLang.Lib.LandinsKnot`) at a signature `S`: `landinsKnot F`
ties the functional `F` through a heap cell `r`, which it sets to the function `λ x, F (!r) x`,
and returns that function. The function calls whatever the cell holds, so its specification is a
claim about itself; it is stored in an invariant as a known call claim, and the knot is
recursion through the heap with no step index.

The function `f` stored in the cell is known to return `Q a` at each argument `x a`: the body
of the invariant is `∃ f, r ↦ f ∗ □ ∀ a, known(WP f (x a) {{ u, Q a u }})` (`knotInv`). The
argument is pure, as a call claim has no precondition: an index `a : α` and its value `x a`. The
claim of the tied function is known by its first step (`Theory.known_intro_pure_step`): after it,
the claims that the invariant gives at a knowledge `G` run at `G` (`gwp_run`), and `F` gives the
claim's postcondition from them. The specification of `F`, Iris-Lean's premise of
`wp_landinsKnot`, holds at every knowledge `G` and call specification `J`; the specification of
the knot is at what is known, where a known claim runs.

The total version stores total call claims, whose measure `μ a` decreases at each recursive call
(`knotTotalInv`, `landinsKnot_total_spec`): the specification of `F` uses the function only at
arguments of smaller measure.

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

variable {S : Sig} {α : Type} (x : α → Val) {P : α → Val → S.Know → S.iProp}

/-! ## Partial correctness -/

/-- The body of the invariant of the cell `r` of the knot: it holds a function that is known to
return `Q a` at every argument `x a`. -/
def knotInv (Q : α → Val → S.Code) (r : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val => Code.sep ↑(r ↦ f)
    (Code.box (Code.forallData.{0} fun a : α => known(WP hl(v(&f) v(&(x a))) {{ u, Q a u }})))

/-- The body reads, at `G`, as the cell holding a function of which `G` holds the claims. -/
instance knotInv_reads (Q : α → Val → S.Code) (r : Loc) :
    (knotInv x Q r).Reads fun G => iprop(∃ f : Val, r ↦ f ∗
      □ ∀ a, known[G](WP hl(v(&f) v(&(x a))) {{ u, Q a u }})) := by
  unfold knotInv; infer_instance

/-- The knot of `F` returns `Q a` at `x a` if `F`, given a function that returns `Q a'` at every
`x a'`, returns `Q a` at `x a`, at every knowledge `G` and call specification `J` (Iris-Lean's
`wp_landinsKnot`). -/
theorem landinsKnot_spec (Q : α → Val → S.Code) [hQ : ∀ a u, (Q a u).Reads (P a u)] (F : Val)
    (hF : ∀ (G : S.Know) (J : CallSpec S.Base S.GF Exp Val) (f : Val) (a : α)
      (Φ : Val → S.iProp),
      ⊢ (□ ∀ a' (Ψ : Val → S.iProp), (∀ u, P a' u G -∗ Ψ u) -∗
          WP[J] hl(v(&f) v(&(x a'))) @ G ; ⊤ {{ Ψ }}) -∗
        (∀ u, P a u G -∗ Φ u) -∗ WP[J] hl(v(&F) v(&f) v(&(x a))) @ G ; ⊤ {{ Φ }})
    (a : α) :
    {{ True }} hl(v(&landinsKnot) v(&F) v(&(x a))) @ S.known; ⊤ {{ u, RET u; P a u S.known }} := by
  wp_start
  -- The claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (r : Loc) (a : α), inv landinN (knotInv x Q r) ⊢
      known(WP hl(v(&(hl_val(λ x, v(&F) (!#r) x))) v(&(x a))) {{ u, Q a u }}) := by
    intro r a
    refine S.theory.known_intro_pure_step purePrimStep_beta fun G _ => ?_
    iintro #Hinv
    wp_expr_simp
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hr, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hr]
    · iexists f
      iframe Hr Hf
    imodintro
    iapply hF G _ f a
    · iintro !> %a' %Ψ HΨ
      iapply gwp_run (E := ⊤) (p := Q a') CallSpec.le_union_left
        Iris.Std.LawfulSet.subset_refl rfl
      isplitl []
      · iapply Hf
      · iintro %u Hu
        rw [(hQ a' u).pred_eq]
        iapply HΨ $$ Hu
    · iintro %u Hu
      rw [(hQ a u).pred_eq]
      iexact Hu
  iintro %Φ - HΦ
  wp_bind (v(&landinsKnot) _)
  wp_rec
  wp_alloc r with Hr
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotInv x Q r) $$ [Hr] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hr
    iintro !> %a'
    iapply hknown r a' $$ Hinv
  iapply Sig.known_wp_wand (p := Q a) $$ [] HΦ
  iapply hknown r a $$ Hinv

/-! ## Total correctness -/

variable (μ : α → Nat)

/-- The body of the invariant of the cell `r` of the knot, for total correctness: it holds a
function that is known to return `Q a` at every argument `x a`, by a run of the measure `μ a`. -/
def knotTotalInv (Q : α → Val → S.Code) (r : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val => Code.sep ↑(r ↦ f)
    (Code.box (Code.forallData.{0} fun a : α =>
      known(WP hl(v(&f) v(&(x a))) [{ u, Q a u }] at (μ a))))

/-- The body reads, at `G`, as the cell holding a function of which `G` holds the total claims. -/
instance knotTotalInv_reads (Q : α → Val → S.Code) (r : Loc) :
    (knotTotalInv x μ Q r).Reads fun G => iprop(∃ f : Val, r ↦ f ∗
      □ ∀ a, known[G](WP hl(v(&f) v(&(x a))) [{ u, Q a u }] at (μ a))) := by
  unfold knotTotalInv; infer_instance

/-- The knot of `F` returns `Q a` at `x a` and terminates if `F`, given a function that returns
`Q a'` at every `x a'` of smaller measure and terminates, returns `Q a` at `x a` and terminates,
at every knowledge `G`. -/
theorem landinsKnot_total_spec (Q : α → Val → S.Code) [hQ : ∀ a u, (Q a u).Reads (P a u)]
    (F : Val)
    (hF : ∀ (G : S.Know) (f : Val) (a : α) (Φ : Val → S.iProp),
      ⊢ (□ ∀ a' (Ψ : Val → S.iProp), ⌜μ a' < μ a⌝ -∗ (∀ u, P a' u G -∗ Ψ u) -∗
          WP hl(v(&f) v(&(x a'))) @ G ; ⊤ [{ Ψ }]) -∗
        (∀ u, P a u G -∗ Φ u) -∗ WP hl(v(&F) v(&f) v(&(x a))) @ G ; ⊤ [{ Φ }])
    (a : α) :
    [{ True }] hl(v(&landinsKnot) v(&F) v(&(x a))) @ S.known; ⊤
    [{ u, RET u; P a u S.known }] := by
  wp_start
  -- The total claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (r : Loc) (a : α), inv landinN (knotTotalInv x μ Q r) ⊢
      known(WP hl(v(&(hl_val(λ x, v(&F) (!#r) x))) v(&(x a))) [{ u, Q a u }] at (μ a)) := by
    intro r a
    refine Sig.known_of_twp fun G _ hrun => ?_
    iintro #Hinv
    wp_rec
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hr, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hr]
    · iexists f
      iframe Hr Hf
    imodintro
    iapply hF G f a
    · iintro !> %a' %Ψ %hlt HΨ
      iapply twp_wand
      isplitl []
      · iapply hrun _ _ _ (Q a') hlt
        iapply Hf
      · iintro %u Hu
        rw [(hQ a' u).pred_eq]
        iapply HΨ $$ Hu
    · iintro %u Hu
      iexact Hu
  iintro %Φ - HΦ
  wp_bind (v(&landinsKnot) _)
  wp_rec
  wp_alloc r with Hr
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotTotalInv x μ Q r) $$ [Hr] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hr
    iintro !> %a'
    iapply hknown r a' $$ Hinv
  iapply twp_wand
  isplitl []
  · iapply Sig.known_twp (p := Q a)
    iapply hknown r a $$ Hinv
  · iexact HΦ

end HeapLang.LandinsKnot
end NoStepIndex

end
