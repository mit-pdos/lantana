/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProgramLogic.EctxiLanguage
public import Lantana.Init

/-! # Lantana's additions to Iris-Lean's language interface

Lantana's languages are Iris-Lean's.  This module adds the crashed threads of a language
(`Crash`), the reducibility and the safety that a stuckness requires of a step and of a pure step,
the composition of evaluation contexts, and the context that a reducible expression determines.
See `docs/program-logic.md`, §1.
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

/-! ## Reducibility required by a stuckness -/

section Stuckness
variable [Language Expr State Event Val]

/-- The reducibility that a stuckness requires: Iris-Lean's `Stuckness.MaybeReducible`
(`Iris.ProgramLogic.WeakestPre`, which Lantana does not import), with the same signature. -/
def _root_.Iris.Stuckness.MaybeReducible : Iris.Stuckness → Expr × State → Prop
  | .NotStuck, ρ => PrimStep.Reducible ρ
  | .MaybeStuck, _ => True

theorem _root_.Iris.Stuckness.maybeReducible_mono {s₁ s₂ : Iris.Stuckness} (hs : s₁ ≤ s₂)
    {ρ : Expr × State} (h : s₁.MaybeReducible ρ) : s₂.MaybeReducible ρ := by
  cases s₁ <;> cases s₂ <;> simp_all [Iris.Stuckness.MaybeReducible, LE.le]

/-- The safety condition of the pure lifting lemmas. -/
def _root_.Iris.Stuckness.PureSafe : Iris.Stuckness → Expr → State → Prop
  | .NotStuck, e, σ => PrimStep.Reducible (e, σ)
  | .MaybeStuck, e, _ => toVal e = none

theorem _root_.Iris.Stuckness.PureSafe.toVal_eq_none {s : Iris.Stuckness} {e : Expr} {σ : State}
    (h : s.PureSafe e σ) : toVal e = none := by
  cases s
  · exact Language.toVal_none_of_reducible h
  · exact h

theorem _root_.Iris.Stuckness.PureSafe.maybeReducible {s : Iris.Stuckness} {e : Expr} {σ : State}
    (h : s.PureSafe e σ) : s.MaybeReducible (e, σ) := by
  cases s
  · exact h
  · trivial

theorem _root_.Iris.Stuckness.pureSafe_of_pureStep [Inhabited State] {s : Iris.Stuckness}
    {e₁ e₂ : Expr} (h : Language.PurePrimStep e₁ e₂) (σ : State) : s.PureSafe e₁ σ := by
  cases s
  · exact Language.reducible_of_reducibleNoObs (h.safe σ)
  · exact Language.toVal_none_of_reducible (Language.reducible_of_reducibleNoObs (h.safe default))

end Stuckness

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

/-- A reducible expression determines its context. -/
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
