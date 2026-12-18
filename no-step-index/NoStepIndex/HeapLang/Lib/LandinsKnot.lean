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
(`Sig.known_intro_pure_step`): after it, at a generated knowledge `G`, the invariant gives the
claims of `G` of the function in the cell, and `F` returns the claim's postcondition from them.
The specification of `F`, Iris-Lean's premise of `wp_landinsKnot`, takes the claims of `G` of the
function it is given as its precondition, at every generated knowledge `G`, where they run
(`Sig.known_wp`); so does the specification of the knot, at the claims that what is known brings
to `G` (`Sig.known_le`).

The total version stores total call claims, whose measure `μ a` decreases at each recursive call
(`knotTotalInv`, `landinsKnot_total_spec`): the specification of `F` uses the function only at
the arguments of a smaller measure. A total call claim runs at what is known (`Sig.known_twp`),
and those of a generated knowledge `G` of smaller measures in the proof of a claim of `G`
(`Sig.known_of_twp`): the specification of `F` takes the total weakest preconditions of the
function, and the knot's is at what is known.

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
instance knotInv_means (Q : α → Val → S.Code) (l : Loc) :
    (knotInv arg Q l).Means fun G => iprop(∃ f : Val, l ↦ f ∗
      □ ∀ a, known[G](WP hl(v(&f) v(&(arg a))) {{ v, Q a v }})) := by
  unfold knotInv; infer_instance

/-- The knot of `F` returns `Q a` at `arg a`, at every generated knowledge `G`, if `F`, given a
function `f` of which `G` holds the claims that it returns `Q a'` at every `arg a'`, returns `Q a`
at `arg a` (Iris-Lean's `wp_landinsKnot`, whose premise takes the specification of `f`). -/
theorem landinsKnot_spec (Q : α → Val → S.Code) [hQ : ∀ a v, (Q a v).Means (P a v)] (F : Val)
    (hF : ∀ {G : S.Know} [S.Generated G] (f : Val) (a : α),
      {{ □ ∀ a', known[G](WP hl(v(&f) v(&(arg a'))) {{ v, Q a' v }}) }}
        hl(v(&F) v(&f) v(&(arg a))) @ G ; ⊤ {{ v, RET v; P a v G }})
    {G : S.Know} [S.Generated G] (a : α) :
    {{ True }} hl(v(&landinsKnot) v(&F) v(&(arg a))) @ G ; ⊤ {{ v, RET v; P a v G }} := by
  wp_start
  -- The claims of the tied function, from the invariant of its cell: known, so at `G`.
  have hknown : ∀ (l : Loc) (a : α), inv landinN (knotInv arg Q l) ⊢
      known[G](WP hl(v(&(hl_val(λ x, v(&F) (!#l) x))) v(&(arg a))) {{ v, Q a v }}) := by
    intro l a
    refine .trans ?_ (Sig.known_le _)
    refine Sig.known_intro_pure_step fun G _ => ?_
    iintro #Hinv
    wp_expr_simp
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists f
      iframe Hl Hf
    imodintro
    wp_apply hF $$ Hf
    iintro %v Hv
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
  ihave Hc := hknown l a $$ Hinv
  wp_apply Sig.known_wp $$ Hc HΦ

/-! ## Total correctness -/

variable (μ : α → Nat)

/-- The body of the invariant of the cell `l` of the knot, for total correctness: it holds a
function that is known to return `Q a` at every argument `arg a`, by a run of the measure `μ a`. -/
def knotTotalInv (Q : α → Val → S.Code) (l : Loc) : S.Code :=
  Code.existsData.{0} fun f : Val => Code.sep ↑(l ↦ f)
    (Code.box (Code.forallData.{0} fun a : α =>
      known(WP hl(v(&f) v(&(arg a))) [{ v, Q a v }] at μ a)))

/-- The body means, at `G`, that the cell holds a function of which `G` holds the total
claims. -/
instance knotTotalInv_means (Q : α → Val → S.Code) (l : Loc) :
    (knotTotalInv arg μ Q l).Means fun G => iprop(∃ f : Val, l ↦ f ∗
      □ ∀ a, known[G](WP hl(v(&f) v(&(arg a))) [{ v, Q a v }] at μ a)) := by
  unfold knotTotalInv; infer_instance

/-- The knot of `F` returns `Q a` at `arg a` and terminates if `F`, given a function that returns
`Q a'` at every `arg a'` of a smaller measure and terminates, returns `Q a` at `arg a` and
terminates, at every generated knowledge `G`. -/
theorem landinsKnot_total_spec (Q : α → Val → S.Code) [hQ : ∀ a v, (Q a v).Means (P a v)]
    (F : Val)
    (hF : ∀ {G : S.Know} [S.Generated G] (f : Val) (a : α),
      [{ □ ∀ a' (Ψ : Val → S.iProp), ⌜μ a' < μ a⌝ -∗ (∀ v, P a' v G -∗ Ψ v) -∗
          WP hl(v(&f) v(&(arg a'))) @ G ; ⊤ [{ Ψ }] }]
        hl(v(&F) v(&f) v(&(arg a))) @ G ; ⊤ [{ v, RET v; P a v G }])
    (a : α) :
    [{ True }] hl(v(&landinsKnot) v(&F) v(&(arg a))) @ S.known ; ⊤
    [{ v, RET v; P a v S.known }] := by
  wp_start
  -- The total claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (l : Loc) (a : α), inv landinN (knotTotalInv arg μ Q l) ⊢
      known(WP hl(v(&(hl_val(λ x, v(&F) (!#l) x))) v(&(arg a))) [{ v, Q a v }] at μ a) := by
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
    wp_apply hF $$ []
    · iintro !> %a' %Ψ %hlt HΨ
      iapply twp_wand
      isplitl []
      · iapply hrun _ _ _ (Q a') hlt
        iapply Hf
      · iexact HΨ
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
