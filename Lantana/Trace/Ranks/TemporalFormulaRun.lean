/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRun
public import Lantana.Trace.Ranks.TemporalFormulaRules

/-! # The guarantees of the temporal formulas at the rank of the content

A registered `alwaysI` or `untilI` guarantees its formula at every level above its own
(`guarAt_alwaysIGuar`, `guarAt_untilI`), and at the rank found (`guar_alwaysIGuar`,
`guar_untilI`), as instances of the guarantees of `Lantana.Trace.TemporalFormulaRun`.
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

/-- A registered always guarantees the always of its property at every level above the rank of
its content. -/
theorem guarAt_alwaysIGuar {G : TrProp (EventCfg Expr State Event)} (hst : s < t) :
    ⊢ alwaysIGuar (Expr := Expr) (State := State) N P G ⊨ₜ[t] □ₜ G :=
  guarAt_alwaysIGuarAt hst

theorem guarAt_alwaysIAs {V : IProp GF} {r : GF.I} [HasRank V r] (hst : s < t) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ[t] □ₜ TrProp.canon V := by
  rw [alwaysIAs_eq]
  exact guarAt_alwaysIGuar hst

theorem guarAt_alwaysI (hst : s < t) :
    ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ TrProp.canon P := by
  rw [alwaysI_eq]
  exact guarAt_alwaysIGuar hst

theorem guarAt_alwaysIAs_valid {V : IProp GF} {r : GF.I} [HasRank V r]
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) (hG : ⊢ V ⊨ₜ[r] G) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ[t] □ₜ G :=
  (guarAt_alwaysIAs hst).trans (guarAt_weaken (TrProp.always_mono (TrProp.canon_le hG)))

theorem guarAt_alwaysI_valid {G : TrProp (EventCfg Expr State Event)} (hst : s < t)
    (hG : ⊢ P ⊨ₜ[s] G) : ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ G :=
  (guarAt_alwaysI hst).trans (guarAt_weaken (TrProp.always_mono (TrProp.canon_le hG)))

/-! The same at the rank found for the formula. -/

theorem guar_alwaysIGuar {G : TrProp (EventCfg Expr State Event)}
    [HasRank (alwaysIGuar (Expr := Expr) (State := State) N P G) t] (hst : s < t) :
    ⊢ alwaysIGuar (Expr := Expr) (State := State) N P G ⊨ₜ □ₜ G :=
  guarAt_alwaysIGuar hst

theorem guar_alwaysIAs {V : IProp GF} {r : GF.I} [HasRank V r]
    [HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t] (hst : s < t) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ □ₜ TrProp.canon V :=
  guarAt_alwaysIAs hst

theorem guar_alwaysI [HasRank (alwaysI (Expr := Expr) (State := State) N P) t] (hst : s < t) :
    ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ □ₜ TrProp.canon P :=
  guarAt_alwaysI hst

theorem guar_alwaysIAs_valid {V : IProp GF} {r : GF.I} [HasRank V r]
    [HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t]
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) (hG : ⊢ V ⊨ₜ G) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ □ₜ G :=
  guarAt_alwaysIAs_valid hst hG

theorem guar_alwaysI_valid [HasRank (alwaysI (Expr := Expr) (State := State) N P) t]
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) (hG : ⊢ P ⊨ₜ G) :
    ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ □ₜ G :=
  guarAt_alwaysI_valid hst hG

end Always

/-! ### The guarantees of `untilI` and `untilIDone` -/

section Until
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s t : GF.I}

theorem guarAt_untilI [HasRank P r] [HasRank Q r'] (hst : Rank.max r r' < t) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ[t]
      (TrProp.canon P Uₜ TrProp.canon Q) := by
  rw [untilI_eq]
  exact guarAt_untilIGuar hst

theorem guarAt_untilI_valid [HasRank P r] [HasRank Q r']
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hst : Rank.max r r' < t) (hG₁ : ⊢ P ⊨ₜ[r] G₁) (hG₂ : ⊢ Q ⊨ₜ[r'] G₂) :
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

/-! The same at the rank found for the formula. -/

theorem guar_untilIGuar [HasRank P r] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    [HasRank (untilIGuar (Expr := Expr) (State := State) s N k q P Q G₁ G₂) t]
    (hst : s < t) :
    ⊢ untilIGuar (Expr := Expr) (State := State) s N k q P Q G₁ G₂ ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilIGuar hst

theorem guar_untilI [HasRank P r] [HasRank Q r']
    [HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t]
    (hst : Rank.max r r' < t) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ
      (TrProp.canon P Uₜ TrProp.canon Q) :=
  guarAt_untilI hst

theorem guar_untilI_valid [HasRank P r] [HasRank Q r']
    [HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hst : Rank.max r r' < t)
    (hG₁ : ⊢ P ⊨ₜ G₁) (hG₂ : ⊢ Q ⊨ₜ G₂) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilI_valid hst hG₁ hG₂

theorem guar_untilIDoneGuar {G₂ : TrProp (EventCfg Expr State Event)}
    [HasRank (untilIDoneGuar (Expr := Expr) (State := State) s k Q G₂) t] (hst : s ≤ t)
    (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ untilIDoneGuar (Expr := Expr) (State := State) s k Q G₂ ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilIDoneGuar hst G₁

theorem guar_untilIDone [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t]
    (h : r' ≤ t) (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ TrProp.canon Q) :=
  guarAt_untilIDone h G₁

theorem guar_untilIDone_finally [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t] (h : r' ≤ t) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ
      ◇ₜ (TrProp.canon (Expr := Expr) (State := State) Q) :=
  guarAt_untilIDone_finally h

theorem guar_untilIDone_valid [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t]
    (h : r' ≤ t) (G₁ : TrProp (EventCfg Expr State Event))
    {G₂ : TrProp (EventCfg Expr State Event)} (hG₂ : ⊢ Q ⊨ₜ G₂) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilIDone_valid h G₁ hG₂

/-- `finallyI` as the until of `True`, at the rank of its right formula. -/
theorem guar_finallyI_valid [HasRank Q r']
    [HasRank (finallyI (Expr := Expr) (State := State) N k q Q) t] (hst : r' < t)
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hG₁ : ⊢ (iprop(True) : IProp GF) ⊨ₜ G₁) (hG₂ : ⊢ Q ⊨ₜ G₂) :
    ⊢ finallyI (Expr := Expr) (State := State) N k q Q ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_finallyI_valid hst hG₁ hG₂

end Until

end Loops

end Lantana
