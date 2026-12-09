/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeInfer

/-! # Guarantees of fixpoints

Guarantees of the fixpoints of trace properties (`guar_gfp_coind`, `guar_gfp_canon`,
`guar_lfp_rank`, `guar_lfp_fold`), and "infinitely often" as the guarantee of an always over a
finally (`guar_always_finally`). On traces, the greatest fixpoint `ν X. ◇ (G ∧ X)` of a renewed
eventuality is just `◇ G` (`TrProp.gfp_renewBody_subset`, `TrProp.eventually_subset_gfp_renewBody`).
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

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-! ## Guarantees of fixpoints -/

section Fixpoints
variable (F : TrProp (EventCfg Expr State Event) → TrProp (EventCfg Expr State Event))
  {P : IProp GF} {s : GF.I} [HasRank P s]

theorem guar_gfp_coind {H : TrProp (EventCfg Expr State Event)} (hH : H ⊆ F H) :
    (P ⊨ₜ H) ⊢ P ⊨ₜ TrProp.gfp F :=
  guar_weaken (TrProp.gfp_coind hH)

/-- A proposition that guarantees the body at its own canonical property guarantees the
greatest fixpoint. -/
theorem guar_gfp_canon (hP : ⊢ P ⊨ₜ F (TrProp.canon P)) : ⊢ P ⊨ₜ TrProp.gfp F :=
  (guar_canon P).trans (guar_weaken (TrProp.gfp_coind (TrProp.canon_le hP)))

theorem guar_lfp_rank (hF : TrProp.Mono F) (H : Fuel → TrProp (EventCfg Expr State Event))
    (hH : ∀ α, H α ⊆ F (∃ₜ b : { β : Fuel // β < α }, H b.1)) (α : Fuel) :
    (P ⊨ₜ H α) ⊢ P ⊨ₜ TrProp.lfp F :=
  guar_weaken (TrProp.lfp_rank hF H hH α)

/-- Introduction without a ranking. -/
theorem guar_lfp_fold (hF : TrProp.Mono F) : (P ⊨ₜ F (TrProp.lfp F)) ⊢ P ⊨ₜ TrProp.lfp F :=
  guar_weaken (TrProp.lfp_unfold_right hF)

end Fixpoints

/-! ## Infinitely often -/

/-- An always over a finally guarantees "infinitely often". -/
theorem guar_always_finally [StateInterpRank Expr State Event GF] (N N' : Namespace) (q : Qp)
    (Q : IProp GF) {r : GF.I} [HasRank Q r] :
    ⊢@{IProp GF} alwaysI (Expr := Expr) (State := State) N
      iprop(∃ k : OblId, finallyI (Expr := Expr) (State := State) N' k q Q) ⊨ₜ
      □ₜ ◇ₜ TrProp.canon Q :=
  guar_alwaysI_valid (Rank.lt_succ _)
    ((forall_intro fun _ => guar_finallyI_valid (Rank.lt_succ _) guar_true (guar_canon Q)).trans
      (guar_exists_ghost _))

end Lantana
