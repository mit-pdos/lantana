/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRun
public import Lantana.Trace.Ranks.TemporalFormulaRules

/-! # The guarantees of the temporal formulas at the rank of the content

A registered `alwaysI` or `untilI` guarantees its formula, read with canonical properties, at
every level above its own (`guarAt_alwaysI`, `guarAt_untilI`), as instances of the guarantees of
`Lantana.Trace.TemporalFormulaRun`; at the rank found for the formula these are guarantees `⊨ₜ`.
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G] [StateInterp_gen Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-! ## Reading the registered formulas off a run -/

section Loops

/-! ### The guarantees of `alwaysI` -/

section Always
variable {N : Namespace} {P : IProp GF} {s t : GF.I} [HasRank P s]

theorem guarAt_alwaysIAs {V : IProp GF} {r : GF.I} [HasRank V r] (hst : s < t) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ[t] □ₜ TrProp.canon V := by
  rw [alwaysIAs_eq]
  exact guarAt_alwaysIGuarAt hst

theorem guarAt_alwaysI (hst : s < t) :
    ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ TrProp.canon P := by
  rw [alwaysI_eq]
  exact guarAt_alwaysIGuarAt hst

theorem guarAt_alwaysIAs_valid {V : IProp GF} {r : GF.I} [HasRank V r]
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) (hG : ⊢ V ⊨ₜ[r] G) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ[t] □ₜ G :=
  (guarAt_alwaysIAs hst).trans (guarAt_weaken (TrProp.always_mono (TrProp.canon_le hG)))

theorem guarAt_alwaysI_valid {G : TrProp (EventCfg Expr State Event)} (hst : s < t)
    (hG : ⊢ P ⊨ₜ[s] G) : ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ G :=
  (guarAt_alwaysI hst).trans (guarAt_weaken (TrProp.always_mono (TrProp.canon_le hG)))

end Always

/-! ### The guarantees of `untilI` and `untilIDone` -/

section Until
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s t : GF.I}

theorem guarAt_untilI [HasRank P r] [HasRank Q r'] (hst : max r r' < t) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ[t]
      (TrProp.canon P Uₜ TrProp.canon Q) := by
  rw [untilI_eq]
  exact guarAt_untilIGuar hst

theorem guarAt_untilI_valid [HasRank P r] [HasRank Q r']
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hst : max r r' < t) (hG₁ : ⊢ P ⊨ₜ[r] G₁) (hG₂ : ⊢ Q ⊨ₜ[r'] G₂) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ[t] (G₁ Uₜ G₂) :=
  (guarAt_untilI hst).trans
    (guarAt_weaken (TrProp.until_mono (TrProp.canon_le hG₁) (TrProp.canon_le hG₂)))

theorem guarAt_untilIDone [HasRank Q r'] (h : r' ≤ t) (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ[t] (G₁ Uₜ TrProp.canon Q) := by
  rw [untilIDone_eq]
  exact guarAt_untilIDoneGuar h G₁

theorem guarAt_untilIDone_finally [HasRank Q r'] (h : r' ≤ t) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ[t]
      ◇ₜ (TrProp.canon (Expr := Expr) (State := State) Q) :=
  guarAt_untilIDone h ⌜True⌝ₜ

theorem guarAt_untilIDone_valid [HasRank Q r'] (h : r' ≤ t)
    (G₁ : TrProp (EventCfg Expr State Event))
    {G₂ : TrProp (EventCfg Expr State Event)} (hG₂ : ⊢ Q ⊨ₜ[r'] G₂) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ[t] (G₁ Uₜ G₂) :=
  (guarAt_untilIDone h G₁).trans
    (guarAt_weaken (TrProp.until_mono (fun _ h => h) (TrProp.canon_le hG₂)))

/-- `finallyI` as the until of `True`, whose rank is `Rank.zero`. -/
theorem guarAt_finallyI_valid [HasRank Q r'] (hst : r' < t)
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hG₁ : ⊢ (iprop(True) : IProp GF) ⊨ₜ[Rank.zero] G₁) (hG₂ : ⊢ Q ⊨ₜ[r'] G₂) :
    ⊢ finallyI (Expr := Expr) (State := State) N k q Q ⊨ₜ[t] (G₁ Uₜ G₂) :=
  guarAt_untilI_valid ((Rank.max_zero_left r').symm ▸ hst) hG₁ hG₂

end Until

end Loops

end Lantana
