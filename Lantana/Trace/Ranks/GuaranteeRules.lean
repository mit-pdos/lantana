/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeRules
public import Lantana.Trace.Ranks.Guarantee

/-! # Rules for temporal guarantees at the rank of the content

The rules of `P ⊨ₜ G`, at the rank found for `P`, are the rules of `P ⊨ₜ[s] G`
(`Lantana.Trace.GuaranteeRules`) at that rank, with the ranks of the parts below the rank of the
whole as side conditions (`guar_sep`), and the canonical property `TrProp.canon` with its
completeness. -/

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

/-! ## The rules at the rank found

Each rule of `P ⊨ₜ G` is the rule at one rank, at the rank found for the whole, after
`guarAt_mono_rank` on the parts whose rank is below it. -/

section Found
variable {P Q : IProp GF} {G G₁ G₂ H : TrProp (EventCfg Expr State Event)}

theorem guar_weaken {s : GF.I} [HasRank P s] (h : G ⊆ H) : (P ⊨ₜ G) ⊢ P ⊨ₜ H :=
  guarAt_weaken h

/-- Weakening of the content, at a rank at least the rank of the guarantee. -/
theorem guar_mono {s t : GF.I} [HasRank P s] [HasRank Q t] (hst : s ≤ t) :
    □ (Q -∗ P) ⊢ (P ⊨ₜ G) -∗ Q ⊨ₜ G :=
  guarAt_mono.trans (wand_mono .rfl (guarAt_mono_rank hst))

theorem guar_true {s : GF.I} [HasRank P s] :
    ⊢ P ⊨ₜ (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  guarAt_true

theorem guar_false : ⊢@{IProp GF} iprop(False) ⊨ₜ G :=
  guarAt_false

theorem guar_pure (φ : Prop) :
    ⊢@{IProp GF} iprop(⌜φ⌝) ⊨ₜ (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  guarAt_pure φ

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

/-- An until fulfilled now. -/
theorem guar_until_now {s : GF.I} [HasRank P s] : (P ⊨ₜ G₂) ⊢ P ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_until_now

/-- Universal quantification over any type. -/
theorem guar_forall {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∀ x, P x) ⊨ₜ ∀ₜ x, G x :=
  guarAt_forall P G

/-- Trace-visible existential quantification. -/
theorem guar_exists {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∃ x, P x) ⊨ₜ ∃ₜ x, G x :=
  guarAt_exists P G

/-- A ghost existential: the witness is not trace-visible. -/
theorem guar_exists_ghost {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r] :
    (∀ x, P x ⊨ₜ G) ⊢ iprop(∃ x, P x) ⊨ₜ G :=
  guarAt_exists_ghost P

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

theorem guar_persistently {s : GF.I} [HasRank P s] : (P ⊨ₜ G) ⊢ iprop(□ P) ⊨ₜ G :=
  guarAt_persistently

/-- A persistent token `C` excluding `A`: a guarantee of `B` is one of `A ∨ B`, at a rank above
the rank of `B`. -/
theorem guar_or_excl (A B C : IProp GF) {b t : GF.I} [HasRank B b] [HasRank iprop(A ∨ B) t]
    [Persistent C] (hb : b ≤ t) (hexcl : C ∗ A ⊢ False) :
    C ⊢ (B ⊨ₜ G) -∗ iprop(A ∨ B) ⊨ₜ G :=
  (guarAt_or_excl A B C hexcl).trans (wand_mono (guarAt_mono_rank hb) .rfl)

theorem guar_imp_weaken {s : GF.I} [HasRank P s] (A : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ P ⊨ₜ (A →ₜ G) :=
  guarAt_imp_weaken A

/-- A pure antecedent is decided outside the logic (classical). -/
theorem guar_imp {s : GF.I} [HasRank P s] (φ : Prop) :
    (P ⊨ₜ G) ⊢ iprop(⌜φ⌝ → P) ⊨ₜ (⌜φ⌝ₜ →ₜ G) :=
  guarAt_imp φ

/-- The guarantee of `P` at the rank `s` is one at any rank `t` above it; both instances are given,
as inside an instance whose context holds one of them. -/
theorem guar_mono_rank {s t : GF.I} (hs : HasRank P s) (ht : HasRank P t) (hst : s ≤ t) :
    @guar Expr State Event Val GF Idx _ _ _ _ _ _ _ P s hs G ⊢
      @guar Expr State Event Val GF Idx _ _ _ _ _ _ _ P t ht G :=
  guarAt_mono_rank hst

end Found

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

section FoundState

/-- A resource that, with the state interpretation, entails the predicate guarantees its atom. -/
theorem guar_stateEvents (φ : State → List Event → ThreadPool Expr → Prop) (P : IProp GF)
    {s : GF.I} [HasRank P s] (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrProp.stateEvents φ :=
  guarAt_stateEvents φ P hφ

theorem guar_stateEventsFact (P : IProp GF) {s : GF.I} [HasRank P s]
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFact P φ] :
    ⊢@{IProp GF} P ⊨ₜ TrProp.stateEvents φ :=
  guarAt_stateEventsFact P φ

/-- The state atom is the case of `guar_stateEvents` that ignores the events. -/
theorem guar_state (φ : State → ThreadPool Expr → Prop) (P : IProp GF) {s : GF.I} [HasRank P s]
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrProp.state φ :=
  guarAt_state φ P hφ

theorem guar_stateFact (P : IProp GF) {s : GF.I} [HasRank P s] (φ : State → ThreadPool Expr → Prop)
    [StateFact P φ] : ⊢@{IProp GF} P ⊨ₜ TrProp.state φ :=
  guarAt_stateFact P φ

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

end FoundState

section FoundBigOps

open Iris.Std LawfulPartialMap

theorem guar_bigSepL {A : Type _} {r : GF.I} (l : List A) (Φ : Nat → A → IProp GF)
    [∀ k x, HasRank (Φ k x) r] (G : Nat → A → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗list] k ↦ x ∈ l, Φ k x) ⊨ₜ ∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x) :=
  guarAt_bigSepL l Φ G

theorem guar_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] {r : GF.I} (m : M V)
    (Φ : K → V → IProp GF) [∀ k x, HasRank (Φ k x) r]
    (G : K → V → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗map] k ↦ x ∈ m, Φ k x) ⊨ₜ ∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x) :=
  guarAt_bigSepM m Φ G

theorem guar_bigSepS {S A : Type _} [LawfulFiniteSet S A] {r : GF.I} (X : S) (Φ : A → IProp GF)
    [∀ x, HasRank (Φ x) r] (G : A → TrProp (EventCfg Expr State Event)) :
    (∀ x, Φ x ⊨ₜ G x) ⊢ iprop([∗set] x ∈ X, Φ x) ⊨ₜ ∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x) :=
  guarAt_bigSepS X Φ G

end FoundBigOps

end Lantana
