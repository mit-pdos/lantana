module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Landin's knot

Iris-Lean's Landin's knot (`Iris.HeapLang.Lib.LandinsKnot`) at a signature `S`: `landinsKnot F`
ties the functional `F` through a heap cell `r`, which it sets to the function `λ x, F (!r) x`,
and returns that function. The function calls whatever the cell holds, so its specification is a
claim about itself: the cell's invariant stores it as a known triple claim, and the knot is
recursion through the heap with no step index.

The specification is Iris-Lean's, at a precondition `p v` and a postcondition `q u v` that are
codes, which mean `P v` and `Q u v`. The cell `l` holds a function with its claims at every
argument: the invariant is `inv landinN (∃ f, l ↦ f ∗ □ ∀ v, known({{ p v }} f v {{ u, q u v }}))`
(`knotInv`). The claim of the tied function is known by its first step
(`Sig.known_intro_pure_step_triple`): after it, at a generated knowledge `G`, the invariant gives
the claims of `G` of the function in the cell, from which `F` runs. The specification of `F` is
taken in two forms:
- a hypothesis, a triple at every generated knowledge `G` whose precondition holds the claims of
  `G` of the function it is given (`landinsKnot_spec`);
- Iris-Lean's (`wp_landinsKnot`), in the precondition of the knot: a known triple claim of `F` at
  every function and argument, whose precondition holds the claims of the function, and which
  runs at `G` (`Sig.known_le`, `Sig.known_wp_triple`).
In both, `F` is given the claims of the function, where Iris-Lean's is given its triples: a claim
gives the triple (`Sig.known_wp_triple`), and a functional that stores the function it is given,
in an invariant, needs its claims, since a weakest precondition is not stored.

The total version stores total triple claims, whose measure `μ v` decreases at each recursive call
(`knotTotalInv`, `landinsKnot_total_spec`). A total triple claim runs at what is known
(`Sig.known_twp_triple`), and those of a generated knowledge `G` of smaller measures in the proof
of a claim of `G` (`Sig.known_of_twp_triple`): the specification of `F` takes the total triples at
`G` of the function at the arguments of a smaller measure, in its precondition (a triple in a
proposition, `HeapLang/Sig/Notation.lean`), and the knot's is at what is known.

## Main statements
`landinsKnot_spec`, `wp_landinsKnot`, `landinsKnot_total_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.LandinsKnot
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open scoped Sig

/-- Tie the knot of `f`: a cell holds the function that calls `f` at the content of the cell, and
that function is returned. -/
def landinsKnot : Val := hl_val(λ f, let r := ref(λ x, x); r ← (λ x, f (!r) x); !r)

/-- The namespace of the invariants of the knots. -/
abbrev landinN : Namespace := nroot.@"landin"

variable {S : Sig} (p : Val → S.Code) (q : Val → Val → S.Code) {P : Val → S.Know → S.iProp}
  {Q : Val → Val → S.Know → S.iProp} [∀ v, (p v).Means (P v)] [∀ u v, (q u v).Means (Q u v)]

/-! ## Partial correctness -/

/-- The body of the invariant of the cell `l` of the knot: it holds a function with its claims at
every argument. -/
abbrev knotInv (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ ∀ v : Val, known({{ p v }} hl(v(&f) v(&v)) {{ u, q u v }}))

/-- The knot of `F` runs from `P v` at `v` and returns `u` with `Q u v`, at every generated
knowledge `G`, if `F`, given a function `f` of which `G` holds the claims at every argument, does
so at `f v`. -/
theorem landinsKnot_spec (F : Val)
    (hF : ∀ {G : S.Know} [S.Generated G] (f v : Val),
      {{ (□ ∀ v', known[G]({{ p v' }} hl(v(&f) v(&v')) {{ u, q u v' }})) ∗ P v G }}
        hl(v(&F) v(&f) v(&v)) @ G ; ⊤ {{ u, RET u; Q u v G }})
    {G : S.Know} [S.Generated G] (v : Val) :
    {{ P v G }} hl(v(&landinsKnot) v(&F) v(&v)) @ G ; ⊤ {{ u, RET u; Q u v G }} := by
  -- The claims of the tied function, from the invariant of its cell: known, so at `G`.
  have hknown : ∀ (l : Loc) (v : Val), inv landinN (knotInv p q l) ⊢
      known[G]({{ p v }} hl(v(&(hl_val(λ x, v(&F) (!#l) x))) v(&v)) {{ u, q u v }}) := by
    intro l v
    refine .trans ?_ (Sig.known_le _)
    refine Sig.known_intro_pure_step_triple fun G _ => ?_
    iintro #Hinv HP
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists f
      iframe Hl Hf
    imodintro
    wp_apply hF $$ [HP]
    · iframe Hf HP
    iintro %u Hu
    iexact Hu
  wp_start
  iintro %Φ HP HΦ
  wp_bind (v(&landinsKnot) _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotInv p q l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hl
    iintro !> %v'
    iapply hknown l v' $$ Hinv
  ihave Hc := hknown l v $$ Hinv
  wp_apply Sig.known_wp_triple $$ Hc HP HΦ

/-- Iris-Lean's `wp_landinsKnot`: the knot of `F` runs from `P v` at `v` and returns `u` with
`Q u v`, at every generated knowledge, from the known claims of `F` at every function `f` and
argument `v'`, whose precondition holds the claims of `f` at every argument. -/
theorem wp_landinsKnot (F : Val) {G : S.Know} [S.Generated G] (v : Val) :
    {{ (□ ∀ f v', known({{ (□ ∀ v'', known({{ p v'' }} hl(v(&f) v(&v'')) {{ u, q u v'' }})) ∗
          p v' }} hl(v(&F) v(&f) v(&v')) {{ u, q u v' }})) ∗
        P v G }}
      hl(v(&landinsKnot) v(&F) v(&v)) @ G ; ⊤ {{ u, RET u; Q u v G }} := by
  -- The claims of the tied function, from the invariant of its cell and those of `F`.
  have hknown : ∀ (l : Loc) (v : Val),
      inv landinN (knotInv p q l) ∗ (□ ∀ f v', known({{ (□ ∀ v'', known({{ p v'' }}
        hl(v(&f) v(&v'')) {{ u, q u v'' }})) ∗ p v' }} hl(v(&F) v(&f) v(&v')) {{ u, q u v' }})) ⊢
      known[G]({{ p v }} hl(v(&(hl_val(λ x, v(&F) (!#l) x))) v(&v)) {{ u, q u v }}) := by
    intro l v
    refine .trans ?_ (Sig.known_le _)
    refine Sig.known_intro_pure_step_triple fun G _ => ?_
    iintro ⟨#Hinv, #HF⟩ HP
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists f
      iframe Hl Hf
    imodintro
    ihave HFf := HF $$ %f %v
    ihave HFf := Sig.known_le (G := G) _ $$ HFf
    wp_apply Sig.known_wp_triple $$ HFf [HP]
    · iframe Hf HP
    iintro %u Hu
    iexact Hu
  wp_start
  iintro %Φ ⟨#HF, HP⟩ HΦ
  wp_bind (v(&landinsKnot) _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotInv p q l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hl
    iintro !> %v'
    iapply hknown l v' $$ [Hinv HF]
    iframe Hinv HF
  ihave Hc := hknown l v $$ [Hinv HF]
  · iframe Hinv HF
  wp_apply Sig.known_wp_triple $$ Hc HP HΦ

/-! ## Total correctness -/

variable (μ : Val → Nat)

/-- The body of the invariant of the cell `l` of the knot, for total correctness: it holds a
function with its total claims at every argument `v`, of the measure `μ v`. -/
abbrev knotTotalInv (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ ∀ v : Val, known([{ p v }] hl(v(&f) v(&v)) [{ u, q u v }] at μ v))

include p q in
/-- The knot of `F` runs from `P v` at `v`, returns `u` with `Q u v` and terminates, if `F`, given
a function that does so at every argument of a smaller measure, does so at every generated
knowledge `G`. -/
theorem landinsKnot_total_spec (F : Val)
    (hF : ∀ {G : S.Know} [S.Generated G] (f v : Val),
      [{ (□ ∀ v', [{ ⌜μ v' < μ v⌝ ∗ P v' G }] hl(v(&f) v(&v')) @ G ; ⊤
          [{ u, RET u; Q u v' G }]) ∗ P v G }]
        hl(v(&F) v(&f) v(&v)) @ G ; ⊤ [{ u, RET u; Q u v G }])
    (v : Val) :
    [{ P v S.known }] hl(v(&landinsKnot) v(&F) v(&v)) @ S.known ; ⊤
    [{ u, RET u; Q u v S.known }] := by
  -- The total claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (l : Loc) (v : Val), inv landinN (knotTotalInv p q μ l) ⊢
      known([{ p v }] hl(v(&(hl_val(λ x, v(&F) (!#l) x))) v(&v)) [{ u, q u v }] at μ v) := by
    intro l v
    refine Sig.known_of_twp_triple fun G _ hrun => ?_
    iintro #Hinv HP
    wp_rec
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists f
      iframe Hl Hf
    imodintro
    wp_apply hF $$ [HP]
    · iframe HP
      iintro !> %v' !> %Ψ ⟨%hlt, HP'⟩ HΨ
      ihave Hc := Hf $$ %v'
      iapply hrun hlt $$ Hc HP' HΨ
    iintro %u Hu
    iexact Hu
  wp_start
  iintro %Φ HP HΦ
  wp_bind (v(&landinsKnot) _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotTotalInv p q μ l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hl
    iintro !> %v'
    iapply hknown l v' $$ Hinv
  ihave Hc := hknown l v $$ Hinv
  wp_apply Sig.known_twp_triple $$ Hc HP HΦ

end HeapLang.LandinsKnot
end NoStepIndex

end
