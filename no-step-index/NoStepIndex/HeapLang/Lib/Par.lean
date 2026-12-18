module

public import NoStepIndex.HeapLang.Lib.Spawn

/-! # Parallel composition

Iris-Lean's parallel composition (`Iris.HeapLang.Lib.Par`) at a signature `S` whose base has
the tokens of `Lib/Token.lean`: `par f₁ f₂` spawns `f₁ #()` (`HeapLang/Lib/Spawn.lean`), runs
`f₂ #()`, joins the first, and returns the pair of the results; `e₁ ‖ e₂` is `par` at two thunks.

The specifications are Iris-Lean's, as triples at the knowledge `G`: the precondition is the
weakest precondition at `G` of each side. The postcondition of the first side is a family of
codes, `Ψ₁ : Val → S.Code`, with its meaning `P₁`, as its result is stored in the invariant of
the cell of its thread (`spawn_spec`); the second side's, `Ψ₂`, is a family of propositions, as
its result is not stored. Iris-Lean's `par_spec` takes the postcondition `Φ` of the pair under
two laters; the triple has none, as this logic has no step index.

## Main statements
`par_spec`, `wp_par` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Par
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic
open Iris.HeapLang (Exp Loc Val)
open HeapLangNotation
open Formula
open scoped Sig
open Spawn

/-- The namespace of the invariants of the threads of `par`. -/
abbrev parN : Namespace := nroot.@"par"

/-- Run `f₁ #()` in a thread of its own and `f₂ #()` in this one, and return the pair of their
results. -/
def par : Val :=
  hl_val(λ f₁ f₂,
    let handle := v(&spawn) f₁;
    let v₂ := f₂ #();
    let v₁ := v(&join) handle;
    (v₁, v₂))

/-- Parallel composition: `e₁ ‖ e₂` is `par` applied to two thunks. -/
syntax:55 hl_exp:56 " ‖ " hl_exp:55 : hl_exp

macro_rules
  | `(hl($e₁ ‖ $e₂)) => `(hl(v(&par) (λ _, $e₁) (λ _, $e₂)))

section Specs

variable {S : Sig} [Component (GenMap TokenR) S.Base] {G : S.Know}

/-- Running `f₁ #()` and `f₂ #()` in parallel gives the pair of their results, with the meaning
of `Ψ₁` at the first and `Ψ₂` at the second. -/
theorem par_spec (Ψ₁ : Val → S.Code) {P₁ : Val → S.Know → S.iProp} [∀ v, (Ψ₁ v).Means (P₁ v)]
    (Ψ₂ : Val → S.iProp) (f₁ f₂ : Val) :
    {{ WP hl(v(&f₁) #()) @ G ; ⊤ {{ v, P₁ v G }} ∗ WP hl(v(&f₂) #()) @ G ; ⊤ {{ v, Ψ₂ v }} }}
      hl(v(&par) v(&f₁) v(&f₂)) @ G ; ⊤
    {{ v₁ v₂, RET hl_val((&v₁, &v₂)); P₁ v₁ G ∗ Ψ₂ v₂ }} := by
  wp_start
  iintro %Φ ⟨Hf₁, Hf₂⟩ HΦ
  unfold par
  wp_pures
  wp_apply spawn_spec parN Ψ₁ f₁ $$ Hf₁ with %l Hl
  wp_pures
  wp_bind (v(&f₂) #())
  iapply gwp_wand
  iframe Hf₂
  iintro %v₂ H₂
  wp_pures
  wp_apply join_spec parN Ψ₁ l $$ Hl with %v₁ H₁
  wp_pures
  iapply HΦ
  iframe

/-- Running `e₁` and `e₂` in parallel gives the pair of their results, with the meaning of `Ψ₁`
at the first and `Ψ₂` at the second: `e₁ ‖ e₂` once its thunks are closures. -/
theorem wp_par (Ψ₁ : Val → S.Code) {P₁ : Val → S.Know → S.iProp} [∀ v, (Ψ₁ v).Means (P₁ v)]
    (Ψ₂ : Val → S.iProp) (e₁ e₂ : Exp) :
    {{ WP hl(&e₁) @ G ; ⊤ {{ v, P₁ v G }} ∗ WP hl(&e₂) @ G ; ⊤ {{ v, Ψ₂ v }} }}
      hl(v(&par) v(λ _, &e₁) v(λ _, &e₂)) @ G ; ⊤
    {{ v₁ v₂, RET hl_val((&v₁, &v₂)); P₁ v₁ G ∗ Ψ₂ v₂ }} := by
  wp_start
  iintro %Φ ⟨H₁, H₂⟩ HΦ
  wp_apply par_spec Ψ₁ Ψ₂ $$ [H₁ H₂] with %v₁ %v₂ H
  · isplitl [H₁]
    · wp_pures; iexact H₁
    · wp_pures; iexact H₂
  iapply HΦ $$ H

end Specs

end HeapLang.Par
end NoStepIndex

end
