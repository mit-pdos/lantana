/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeRules
public import Lantana.Trace.Ranks.Guarantee

/-! # Rules for temporal guarantees at the rank of the content

The rules of `P ⊨ₜ[s] G` (`Lantana.Trace.GuaranteeRules`) apply to `P ⊨ₜ G` as they stand. Here
are the rules whose parts have ranks below the rank of the whole, with these as side conditions
(`guar_sep`), and the canonical property `TrProp.canon` with its completeness. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [Crash Expr State Event Val] {Idx : Type} [InvGS GF]
  [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G]
  [StateInterp_gen Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-! ## The rules at the rank found for the whole

The rule at one rank, after `guarAt_mono_rank` on the parts whose rank is below it. -/

section Found
variable {P Q : IProp GF} {G G₁ G₂ : TrProp (EventCfg Expr State Event)}

/-- Weakening of the content, at a rank at least the rank of the guarantee. -/
theorem guar_mono {s t : GF.I} [HasRank P s] [HasRank Q t] (hst : s ≤ t) :
    □ (Q -∗ P) ⊢ (P ⊨ₜ G) -∗ Q ⊨ₜ G :=
  guarAt_mono.trans (wand_mono .rfl (guarAt_mono_rank hst))

/-- A conjunction guarantees the conjunction, at a rank above the ranks of both parts. -/
theorem guar_and {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∧ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∧ Q) ⊨ₜ (G₁ ∧ₜ G₂) :=
  (guarAt_mono_rank h₁).trans (guarAt_and.trans (wand_mono (guarAt_mono_rank h₂) .rfl))

/-- A separating conjunction guarantees the conjunction, at a rank above the ranks of both
parts. -/
theorem guar_sep {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∗ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∗ Q) ⊨ₜ (G₁ ∧ₜ G₂) :=
  (guarAt_mono_rank h₁).trans (guarAt_sep.trans (wand_mono (guarAt_mono_rank h₂) .rfl))

/-- A disjunction guarantees the disjunction, at a rank above the ranks of both parts. -/
theorem guar_or {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∨ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∨ Q) ⊨ₜ (G₁ ∨ₜ G₂) :=
  (guarAt_mono_rank h₁).trans (guarAt_or.trans (wand_mono (guarAt_mono_rank h₂) .rfl))

/-- A proposition of rank `s` with a valid guarantee: such propositions can be stored in
invariants and quantified over. -/
theorem guar_packed (s : GF.I) (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : {P : IProp GF // Fits s P}, P.1 ∗ ⌜⊢ P.1 ⊨ₜ G⌝) ⊨ₜ G := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %P, HP, %hG⟩
  iapply guarAt_elim s P.1 G h n σ tp m i Ω W FW tc crashed $$ [] [HI MI HP]
  · iapply hG
  · iframe

/-- A persistent token `C` excluding `A`: a guarantee of `B` is one of `A ∨ B`, at a rank above
the rank of `B`. -/
theorem guar_or_excl (A B C : IProp GF) {b t : GF.I} [HasRank B b] [HasRank iprop(A ∨ B) t]
    [Persistent C] (hb : b ≤ t) (hexcl : C ∗ A ⊢ False) :
    C ⊢ (B ⊨ₜ G) -∗ iprop(A ∨ B) ⊨ₜ G :=
  (guarAt_or_excl A B C hexcl).trans (wand_mono (guarAt_mono_rank hb) .rfl)

/-- An implication whose antecedent is the atom of `φ`, decided by the state where the guarantee
is used: where `φ` holds, `P` gives `Q` beside the state interpretation. -/
theorem guar_imp_stateEvents (φ : State → List Event → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : IProp GF) {r s : GF.I} [HasRank P s]
    [HasRank Q r] (hrs : r ≤ s)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrProp.stateEvents φ →ₜ G) :=
  (guarAt_mono_rank hrs).trans (guarAt_imp_stateEvents φ P Q hφ)

/-- An implication whose antecedent is the state atom of `φ`: where `φ` holds, `P` gives `Q` beside
the state interpretation. -/
theorem guar_imp_state (φ : State → ThreadPool Expr → Prop) {G : TrProp (EventCfg Expr State Event)}
    (P Q : IProp GF) {r s : GF.I} [HasRank P s] [HasRank Q r] (hrs : r ≤ s)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrProp.state φ →ₜ G) :=
  (guarAt_mono_rank hrs).trans (guarAt_imp_state φ P Q hφ)

end Found

/-! ## The canonical property -/

section FoundCanon

theorem guar_canon (Q : IProp GF) {s : GF.I} [HasRank Q s] :
    ⊢@{IProp GF} Q ⊨ₜ TrProp.canon (Expr := Expr) (State := State) Q :=
  guarAt_canon s Q

/-- The canonical property of `Q` is guaranteed at every level above the rank of `Q`. -/
theorem guarAt_canon_of_le (Q : IProp GF) {s t : GF.I} [HasRank Q s] (hst : s ≤ t) :
    ⊢@{IProp GF} Q ⊨ₜ[t] TrProp.canon (Expr := Expr) (State := State) Q :=
  (guarAt_canon s Q).trans (guarAt_mono_rank hst)

theorem TrProp.canon_le {Q : IProp GF} {s : GF.I} [HasRank Q s]
    {G : TrProp (EventCfg Expr State Event)} (h : ⊢ Q ⊨ₜ G) : TrProp.canon Q ⊆ G :=
  TrProp.canonAt_le h

/-- `TrProp.canon Q` is the greatest lower bound of what `Q` validly guarantees: through it,
the rules are complete up to in-logic entailment. -/
theorem guar_canon_complete (Q : IProp GF) {s : GF.I} [HasRank Q s]
    (G : TrProp (EventCfg Expr State Event)) : (⊢ Q ⊨ₜ G) ↔ TrProp.canon Q ⊆ G :=
  guarAt_canon_complete s Q G

end FoundCanon

end Lantana
