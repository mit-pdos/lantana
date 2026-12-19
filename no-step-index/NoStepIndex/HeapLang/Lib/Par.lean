module

public import NoStepIndex.HeapLang.Lib.Spawn

/-! # Parallel composition

Iris-Lean's parallel composition (`Iris.HeapLang.Lib.Par`): `par f₁ f₂` spawns `f₁ #()`
(`HeapLang/Lib/Spawn.lean`), runs `f₂ #()` and joins the first. The postcondition of the first
side is a family of codes, as its result is stored in an invariant; the second's is a family of
propositions. Iris-Lean's `par_spec` takes the postcondition of the pair under two laters; here it
has none. The conclusion is at all hypotheses of coinduction, `WP[r, g]`, so that the rule applies
inside a loop.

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
    let handle := &spawn f₁;
    let v₂ := f₂ #();
    let v₁ := &join handle;
    (v₁, v₂))

/-- Parallel composition: `e₁ ‖ e₂` is `par` applied to two thunks. -/
syntax:55 hl_exp:56 " ‖ " hl_exp:55 : hl_exp

macro_rules
  | `(hl($e₁ ‖ $e₂)) => `(hl(&par (λ _, $e₁) (λ _, $e₂)))

section Specs

variable {S : Sig} [Component (GenMap TokenR) S.Base] {G : S.Know}

theorem par_spec (Ψ₁ : Val → S.Code) {P₁ : Val → S.Know → S.iProp} [∀ v, (Ψ₁ v).Means (P₁ v)]
    (Ψ₂ : Val → S.iProp) (f₁ f₂ : Val) {r g : Conf S.Base S.GF Exp Val → S.iProp}
    (Φ : Val → S.iProp) :
    ⊢ WP hl(&f₁ #()) @ G ; ⊤ {{ v, P₁ v G }} -∗
      WP hl(&f₂ #()) @ G ; ⊤ {{ v, Ψ₂ v }} -∗
      (∀ v₁ v₂, P₁ v₁ G ∗ Ψ₂ v₂ -∗ Φ hl_val((&v₁, &v₂))) -∗
      WP[r, g] hl(&par &f₁ &f₂) @ G ; ⊤ {{ Φ }} := by
  iintro Hf₁ Hf₂ HΦ
  iapply Sig.gwp_of_wp
  unfold par
  wp_smart_apply spawn_spec parN Ψ₁ $$ Hf₁ with %l Hl
  wp_pures
  wp_apply Sig.wp_wand $$ Hf₂ with %v₂ H₂
  wp_smart_apply join_spec $$ Hl with %v₁ H₁
  ispecialize HΦ $$ [$H₁ $H₂]
  wp_pures
  iexact HΦ

/-- The rule of `e₁ ‖ e₂`, once its thunks are closures. -/
theorem wp_par (Ψ₁ : Val → S.Code) {P₁ : Val → S.Know → S.iProp} [∀ v, (Ψ₁ v).Means (P₁ v)]
    (Ψ₂ : Val → S.iProp) (e₁ e₂ : Exp) {r g : Conf S.Base S.GF Exp Val → S.iProp}
    (Φ : Val → S.iProp) :
    ⊢ WP hl(&e₁) @ G ; ⊤ {{ v, P₁ v G }} -∗
      WP hl(&e₂) @ G ; ⊤ {{ v, Ψ₂ v }} -∗
      (∀ v₁ v₂, P₁ v₁ G ∗ Ψ₂ v₂ -∗ Φ hl_val((&v₁, &v₂))) -∗
      WP[r, g] hl(&par v(λ _, &e₁) v(λ _, &e₂)) @ G ; ⊤ {{ Φ }} := by
  iintro H₁ H₂ H
  iapply par_spec Ψ₁ Ψ₂ $$ [H₁] [H₂] [$]
  · wp_pures; iexact H₁
  · wp_pures; iexact H₂

end Specs

end HeapLang.Par
end NoStepIndex

end
