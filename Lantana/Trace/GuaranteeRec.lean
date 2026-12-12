/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeInfer

/-! # Guarantees of fixpoints

Guarantees at a level of the fixpoints of trace properties (`guarAt_gfp_coind`,
`guarAt_gfp_canon`, `guarAt_lfp_rank`, `guarAt_lfp_fold`). On traces, the greatest fixpoint
`ν X. ◇ (G ∧ X)` of a renewed eventuality is just `◇ G` (`TrProp.gfp_renewBody_subset`,
`TrProp.eventually_subset_gfp_renewBody`). The forms at the rank of the content, and "infinitely
often" as the guarantee of an always over a finally, are in `Lantana.Trace.Ranks.GuaranteeRec`.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

/-! ## Fixpoints of trace properties -/

namespace TrProp

variable {C : Type _}

/-- Introduction of a least fixpoint by a ranking: each rank is below the body at the smaller
ranks. -/
theorem lfp_rank {Φ : TrProp C → TrProp C} (hΦ : Mono Φ) (H : Fuel → TrProp C)
    (hH : ∀ α, H α ⊆ Φ (∃ₜ b : { β : Fuel // β < α }, H b.1)) (α : Fuel) : H α ⊆ lfp Φ := by
  induction α using Ordinals.Ordinal.lt_wf.induction with
  | _ α ih =>
  intro τ hτ
  exact lfp_unfold_right hΦ τ (hΦ _ _ (fun τ' ⟨b, h⟩ => ih b.1 b.2 τ' h) τ (hH α τ hτ))

/-- The body of a renewed eventuality: eventually `G`, and again. -/
def renewBody (G X : TrProp C) : TrProp C := ◇ₜ (G ∧ₜ X)

/-- On traces, `ν X. ◇ (G ∧ X)` is `◇ G`: the eventuality is not strict. -/
theorem gfp_renewBody_subset (G : TrProp C) : gfp (renewBody G) ⊆ ◇ₜ G := by
  rintro τ ⟨R, hR, hτ⟩
  obtain ⟨m, hm, ⟨hG, -⟩, -⟩ := hR τ hτ
  exact ⟨m, hm, hG, fun _ _ _ => trivial⟩

theorem eventually_subset_gfp_renewBody (G : TrProp C) : (◇ₜ G) ⊆ gfp (renewBody G) := by
  rintro τ ⟨m, hm, hG, -⟩
  refine ⟨fun τ' => ∃ m', τ'.pos ≤ m' ∧ G { τ' with pos := m' }, ?_, m, hm, hG⟩
  rintro τ' ⟨m', hm', hG'⟩
  exact ⟨m', hm', ⟨hG', m', Nat.le_refl _, hG'⟩, fun _ _ _ => trivial⟩

end TrProp

variable {Expr State Event Val : Type} {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [DecGS PROP K] [ModelGS Idx GS]
  [TemporalGS Expr State Event Lv GS] [StateInterp Expr State Event PROP]
  [Fairness.Assumptions Idx Expr State]

/-! ## Guarantees of fixpoints -/

section Fixpoints
variable (F : TrProp (EventCfg Expr State Event) → TrProp (EventCfg Expr State Event))
  {P : PROP} {s : Lv}

theorem guarAt_gfp_coind {H : TrProp (EventCfg Expr State Event)} (hH : H ⊆ F H) :
    (P ⊨ₜ[s] H) ⊢ P ⊨ₜ[s] TrProp.gfp F :=
  guarAt_weaken (TrProp.gfp_coind hH)

/-- A proposition that guarantees the body at its own canonical property at a level guarantees
the greatest fixpoint there. -/
theorem guarAt_gfp_canon [BIPersistentlyForall PROP]
    (hP : ⊢ P ⊨ₜ[s] F (TrProp.canonAt s P)) : ⊢ P ⊨ₜ[s] TrProp.gfp F :=
  (guarAt_canon s P).trans (guarAt_weaken (TrProp.gfp_coind (TrProp.canonAt_le hP)))

theorem guarAt_lfp_rank (hF : TrProp.Mono F) (H : Fuel → TrProp (EventCfg Expr State Event))
    (hH : ∀ α, H α ⊆ F (∃ₜ b : { β : Fuel // β < α }, H b.1)) (α : Fuel) :
    (P ⊨ₜ[s] H α) ⊢ P ⊨ₜ[s] TrProp.lfp F :=
  guarAt_weaken (TrProp.lfp_rank hF H hH α)

/-- Introduction without a ranking. -/
theorem guarAt_lfp_fold (hF : TrProp.Mono F) :
    (P ⊨ₜ[s] F (TrProp.lfp F)) ⊢ P ⊨ₜ[s] TrProp.lfp F :=
  guarAt_weaken (TrProp.lfp_unfold_right hF)

end Fixpoints

end Lantana
