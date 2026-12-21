/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProgramLogic.EctxiLanguage
public import Lantana.Init

/-! # Lantana's additions to Iris-Lean's language interface

Lantana's languages are Iris-Lean's.  This module adds the crashed threads of a language
(`Crash`), the composition of evaluation contexts, and the context that a reducible expression
determines.
-/

@[expose] public section

namespace Lantana

open Iris.ProgramLogic Iris.ProgramLogic.Language.Notation

variable {Expr State Event Val Ectx : Type}

/-! ## Crashed threads -/

/-- The crashed threads of a language. -/
class Crash (Expr State : Type) (Event Val : outParam Type) [Language Expr State Event Val] where
  /-- The thread running `e` is crashed in the state `σ`. -/
  crashed : Expr → State → Prop
  /-- A finished thread is not crashed. -/
  crashed_not_val {e : Expr} {σ : State} : crashed e σ → toVal e = none

/-! ## Evaluation contexts -/

namespace Language.Context

variable [Language Expr State Event Val]

/-- Evaluation contexts compose. -/
instance comp (K₁ K₂ : Expr → Expr) [Language.Context K₁] [Language.Context K₂] :
    Language.Context (K₁ ∘ K₂) where
  toVal_eq_none_fill h := Language.Context.toVal_eq_none_fill (K := K₁)
    (Language.Context.toVal_eq_none_fill (K := K₂) h)
  primStep_fill h :=
    Language.Context.primStep_fill (K := K₁) (Language.Context.primStep_fill (K := K₂) h)
  primStep_fill_inv hv h := by
    obtain ⟨e₁, rfl, h₁⟩ := Language.Context.primStep_fill_inv (K := K₁)
      (Language.Context.toVal_eq_none_fill (K := K₂) hv) h
    obtain ⟨e₂, rfl, h₂⟩ := Language.Context.primStep_fill_inv (K := K₂) hv h₁
    exact ⟨e₂, rfl, h₂⟩

variable [EvContext Expr Ectx]

/-- The empty context is an evaluation context. -/
instance fillEmpty : Language.Context (fill (Expr := Expr) (empty : Ectx)) :=
  (funext (EvContext.fill_empty (Ectx := Ectx)) : fill (Expr := Expr) (empty : Ectx) = id) ▸
    Language.instContext_id

/-- The composition of two evaluation contexts is an evaluation context. -/
instance fillComp (K₁ K₂ : Ectx) [Language.Context (fill (Expr := Expr) K₁)]
    [Language.Context (fill (Expr := Expr) K₂)] :
    Language.Context (fill (Expr := Expr) (EvContextOps.comp K₁ K₂)) :=
  (funext fun e => (EvContext.fill_comp K₁ K₂ e).symm :
      fill (Expr := Expr) (EvContextOps.comp K₁ K₂) = fill K₁ ∘ fill K₂) ▸ comp _ _

end Language.Context

/-! ## Contexts of a reducible expression -/

namespace EctxItemLanguage

variable {EctxItem : Type} [Iris.ProgramLogic.EctxItemLanguage Expr EctxItem State Event Val]

theorem fill_ctx_step_inj {K₁ K₂ : List EctxItem} {e : Expr} {σ : State} {es : List Event}
    {e' : Expr} {σ' : State} {efs : List Expr} (h : (e, σ) -<es>-> (e', σ', efs))
    (heq : fill K₁ e = fill K₂ e) : K₁ = K₂ := by
  obtain ⟨hs⟩ := h
  rw [← Iris.ProgramLogic.EctxItemLanguage.fill_append,
    ← Iris.ProgramLogic.EctxItemLanguage.fill_append] at heq
  have hK := (EctxLanguage.base_redex_unique heq ⟨_, _, _, _, hs⟩ ⟨_, _, _, _, hs⟩).1
  exact List.append_cancel_left (hK.trans (List.nil_append _))

end EctxItemLanguage

end Lantana
