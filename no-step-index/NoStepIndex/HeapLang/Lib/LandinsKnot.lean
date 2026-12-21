module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Landin's knot

Iris-Lean's Landin's knot (`Iris.HeapLang.Lib.LandinsKnot`): recursion through a heap cell. The
invariant of the cell, `knotInv`, stores the function with its known triple claims at every
argument; the claim of the tied function is known by its first step
(`Sig.known_intro_pure_step_triple`), where Iris-Lean uses Löb induction. `F` is given the claims
of the function where Iris-Lean's is given its triples, as an invariant stores claims and no
weakest precondition. The claims of the total version carry a measure `μ v` that decreases at each
recursive call.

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

/-- Tie the knot of `f`: a cell holds the function that calls `f` at the content of the cell; return
that function. -/
def landinsKnot : Val := hl_val(λ f, let r := ref(λ x, x); r ← (λ x, f (!r) x); !r)

/-- The namespace of the invariants of the knots. -/
abbrev landinN : Namespace := nroot.@"landin"

variable {S : Sig} (p : Val → S.Code) (q : Val → Val → S.Code) {P : Val → S.Know → S.iProp}
  {Q : Val → Val → S.Know → S.iProp} [∀ v, (p v).Means (P v)] [∀ u v, (q u v).Means (Q u v)]

/-! ## Partial correctness -/

/-- The body of the invariant of the cell `l` of the knot. -/
abbrev knotInv (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ ∀ v : Val, known({{ p v }} hl(&f &v) {{ u, q u v }}))

theorem landinsKnot_spec (F : Val)
    (hF : ∀ {G : S.Know} [S.Generated G] (f v : Val),
      {{ (□ ∀ (v' : Val), known[G]({{ p v' }} hl(&f &v') {{ u, q u v' }})) ∗ P v G }}
        hl(&F &f &v) @ G ; ⊤ {{ u, RET u; Q u v G }})
    {G : S.Know} [S.Generated G] (v : Val) :
    {{ P v G }} hl(&landinsKnot &F &v) @ G ; ⊤ {{ u, RET u; Q u v G }} := by
  -- The claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (l : Loc) (v : Val), inv landinN (knotInv p q l) ⊢
      known({{ p v }} hl(v(λ x, &F (!#l) x) &v) {{ u, q u v }}) := by
    intro l v
    refine Sig.known_intro_pure_step_triple fun G _ => ?_
    wp_start
    iintro %Φ ⟨#Hinv, HP⟩ HΦ
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩
    wp_load
    iintro !> {$Hl $Hf}
    wp_apply hF $$ [$Hf $HP] HΦ
  wp_start
  iintro %Φ HP HΦ
  wp_bind (&landinsKnot _)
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

theorem wp_landinsKnot (F : Val) {G : S.Know} [S.Generated G] (v : Val) :
    {{ (□ ∀ (f v' : Val),
          known({{ (□ ∀ (v'' : Val), known({{ p v'' }} hl(&f &v'') {{ u, q u v'' }})) ∗ p v' }}
            hl(&F &f &v') {{ u, q u v' }})) ∗
        P v G }}
      hl(&landinsKnot &F &v) @ G ; ⊤ {{ u, RET u; Q u v G }} := by
  -- The claims of the tied function, from the invariant of its cell and those of `F`.
  have hknown : ∀ (l : Loc) (v : Val),
      inv landinN (knotInv p q l) ∗ (□ ∀ (f v' : Val),
        known({{ (□ ∀ (v'' : Val), known({{ p v'' }} hl(&f &v'') {{ u, q u v'' }})) ∗ p v' }}
          hl(&F &f &v') {{ u, q u v' }})) ⊢
      known({{ p v }} hl(v(λ x, &F (!#l) x) &v) {{ u, q u v }}) := by
    intro l v
    refine Sig.known_intro_pure_step_triple fun G _ => ?_
    wp_start
    iintro %Φ ⟨⟨#Hinv, #HF⟩, HP⟩ HΦ
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩
    wp_load
    iintro !> {$Hl $Hf}
    ihave HFf := HF $$ %f %v
    wp_apply Sig.known_wp_triple $$ HFf [$Hf $HP] HΦ
  wp_start
  iintro %Φ ⟨#HF, HP⟩ HΦ
  wp_bind (&landinsKnot _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod Sig.inv_alloc_self landinN (knotInv p q l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists _
    iframe Hl
    iintro !> %v'
    iapply hknown l v' $$ [$Hinv $HF]
  ihave Hc := hknown l v $$ [$Hinv $HF]
  wp_apply Sig.known_wp_triple $$ Hc HP HΦ

/-! ## Total correctness -/

variable (μ : Val → Nat)

/-- The body of the invariant of the cell `l` of the knot, for total correctness. -/
abbrev knotTotalInv (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ ∀ v : Val, known([{ p v }] hl(&f &v) [{ u, q u v }] at μ v))

include p q in
theorem landinsKnot_total_spec (F : Val)
    (hF : ∀ {G : S.Know} [S.Generated G] (f v : Val),
      [{ (□ ∀ (v' : Val), [{ ⌜μ v' < μ v⌝ ∗ P v' G }] hl(&f &v') @ G ; ⊤
          [{ u, RET u; Q u v' G }]) ∗ P v G }]
        hl(&F &f &v) @ G ; ⊤ [{ u, RET u; Q u v G }])
    (v : Val) :
    [{ P v S.known }] hl(&landinsKnot &F &v) @ S.known ; ⊤
    [{ u, RET u; Q u v S.known }] := by
  -- The total claims of the tied function, from the invariant of its cell.
  have hknown : ∀ (l : Loc) (v : Val), inv landinN (knotTotalInv p q μ l) ⊢
      known([{ p v }] hl(v(λ x, &F (!#l) x) &v) [{ u, q u v }] at μ v) := by
    intro l v
    refine Sig.known_of_twp_triple fun G _ hrun => ?_
    iintro %Φ ⟨#Hinv, HP⟩ HΦ
    wp_rec
    wp_bind (!_)
    iinv Hinv with ⟨%f, Hl, #Hf⟩
    wp_load
    iintro !> {$Hl $Hf}
    wp_apply hF $$ [$HP] HΦ
    iintro !> %v' !> %Ψ ⟨%hlt, HP'⟩ HΨ
    ihave Hc := Hf $$ %v'
    iapply hrun hlt $$ Hc HP' HΨ
  wp_start
  iintro %Φ HP HΦ
  wp_bind (&landinsKnot _)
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
