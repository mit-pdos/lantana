/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.GuaranteeRules

/-! # Guarantees of fixed points

The guarantees, under a bound at a decoder at a level, of the greatest and least fixed points of
trace properties: by coinduction, through the canonical property of the proposition, and by a
ranking in the fuel. On traces, the greatest fixed point `ν X. ◇ (G ∧ X)` of a renewed
eventuality is just `◇ G`. See `docs/adequacy.md`, §2.

## Main statements
`TrProp.lfp_rank`, `TrProp.renewBody`, `TrProp.gfp_renewBody_subset`, `guarAt_gfp_coind`,
`guarAt_gfp_canon`, `guarAt_lfp_rank`, `guarAt_lfp_fold` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## Fixed points of trace properties -/

namespace TrProp

variable {C : Type _}

/-- A ranked family below the least fixed point: each member is in the unfolding of the members
of a lower rank. -/
theorem lfp_rank {Φ : TrProp C → TrProp C} (hΦ : Mono Φ) (H : Fuel → TrProp C)
    (hH : ∀ α, H α ⊆ Φ (∃ₜ b : { a : Fuel // a < α }, H b.1)) (α : Fuel) : H α ⊆ lfp Φ := by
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

/-- The converse of `gfp_renewBody_subset`. -/
theorem eventually_subset_gfp_renewBody (G : TrProp C) : (◇ₜ G) ⊆ gfp (renewBody G) := by
  rintro τ ⟨m, hm, hG, -⟩
  refine ⟨fun τ' => ∃ m', τ'.pos ≤ m' ∧ G { τ' with pos := m' }, ?_, m, hm, hG⟩
  rintro τ' ⟨m', hm', hG'⟩
  exact ⟨m', hm', ⟨hG', m', Nat.le_refl _, hG'⟩, fun _ _ _ => trivial⟩

end TrProp

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U]
  {Expr State Event Val : Type} {Idx : Type} [ModelIn Idx B] [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## Guarantees of fixed points -/

section Fixpoints
variable (F : TrProp (EventCfg Expr State Event) → TrProp (EventCfg Expr State Event))
  {P : iProp B GF} {s : Ordinal.{0}}

/-- A guarantee of a post-fixed point of `F` is one of its greatest fixed point. -/
theorem guarAt_gfp_coind {H : TrProp (EventCfg Expr State Event)} (hH : H ⊆ F H) :
    guarAt β d s P H ⊢ guarAt β d s P (TrProp.gfp F) :=
  guarAt_weaken (TrProp.gfp_coind hH)

/-- Coinduction through the canonical property: if `P` guarantees `F` of its canonical property,
it guarantees the greatest fixed point of `F`. -/
theorem guarAt_gfp_canon (hP : ⊢ guarAt β d s P (F (TrProp.canonAt β d s P))) :
    ⊢ guarAt β d s P (TrProp.gfp F) :=
  (guarAt_canon s P).trans (guarAt_weaken (TrProp.gfp_coind (TrProp.canonAt_le hP)))

/-- A guarantee of a member of a ranked family below the least fixed point of `F` is one of the
least fixed point. -/
theorem guarAt_lfp_rank (hF : TrProp.Mono F) (H : Fuel → TrProp (EventCfg Expr State Event))
    (hH : ∀ α, H α ⊆ F (∃ₜ b : { a : Fuel // a < α }, H b.1)) (α : Fuel) :
    guarAt β d s P (H α) ⊢ guarAt β d s P (TrProp.lfp F) :=
  guarAt_weaken (TrProp.lfp_rank hF H hH α)

/-- Introduction without a ranking: a guarantee of the unfolding of the least fixed point. -/
theorem guarAt_lfp_fold (hF : TrProp.Mono F) :
    guarAt β d s P (F (TrProp.lfp F)) ⊢ guarAt β d s P (TrProp.lfp F) :=
  guarAt_weaken (TrProp.lfp_unfold_right hF)

end Fixpoints

end Lantana
