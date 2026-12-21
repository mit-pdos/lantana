/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Extensions.CrashRegistry.Basic

/-! # Tests of the crash of a crash registry

At a level given as a variable, at a knowledge of the level: a group whose goals are guaranteed
by a fact of any rank, crashed by `crash_acc`, `crash` and `crash_nodes` in order; `crash_open`
with `crash_close`, and with `crash_close_si` for a machine whose state interpretation its own
closing returns, against the shape of the tail of a lifted step with a continuation; the response
property of a group, by `eventually_of_spec` in each group and `leadsTo_of_groups` across the
groups.
See `docs/crash-registry.md`, §7. -/

@[expose] public noncomputable section

namespace LantanaTest.Extensions.CrashRegistry
open Iris Iris.BI Iris.ProofMode Iris.Std ORA NoStepIndex Formula Lantana Lantana.CrashRegistry
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))] [FragmentIn handles.{3} S] [Handles L]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  (N : Namespace) (s : Ordinal.{0}) (G : L.Know) (E : NSet Name)

variable (L) in
/-- A group whose goals are the reading `T` and whose dead state is a persistent fact `D` of rank
zero, with trivial left sides and the link `True`. -/
abbrev factSpec (D : iProp B GF) [Persistent D] [HasRank D Rank.zero]
    (T : TrProp (EventCfg Expr State Event)) : Spec L Bool s where
  N := N
  left _ := ⌜True⌝ₜ
  goal _ := T
  linkSpec _ := ⌜True⌝ₜ
  deadSpec := ⌜True⌝ₜ
  layer _ := 0
  link _ := code(True)
  guar_link _ _ := guarAt_true
  dead := Code.ofProp D
  guar_dead _ := guarAt_true
  dead_persistent _ := inferInstanceAs (Persistent D)

variable (L) in
/-- A group whose link says that, where the state satisfies `p`, a promise tagged `true` is
registered, and whose goals say that the state satisfies `q`; the dead state is `False`. -/
abbrev stateSpec (p q : State → Prop) : Spec L Bool s where
  N := N
  left _ := ⌜True⌝ₜ
  goal _ := TrProp.state fun σ _ => q σ
  linkSpec tags := TrProp.state fun σ _ => p σ → ∃ k, get? tags k = some true
  deadSpec := ⌜False⌝ₜ
  layer _ := 0
  link tags := code(⌜∀ σ, p σ → ∃ k, get? tags k = some true⌝)
  guar_link tags _ := guarAt_state _ _ fun σ _ _ => by
    iintro ⟨-, %h⟩
    ipureintro
    exact h σ
  dead := code(False)
  guar_dead _ := guarAt_false
  dead_persistent _ := inferInstanceAs (Persistent iprop(⌜False⌝))

/-- Across the groups of a run, one at a time: where the state satisfies `p`, it satisfies `q`
then or later, or the escape `D` holds. -/
example (p q : State → Prop) (C : Nat → TrProp (EventCfg Expr State Event))
    (D : TrProp (EventCfg Expr State Event)) :
    (□ₜ (D ∨ₜ ∃ₜ g, C g ∧ₜ spec (stateSpec L (N.@g) s p q))) ⊆
      ((TrProp.state fun σ _ => p σ) ⇝ₜ
        ((TrProp.state (Expr := Expr) (Event := Event) fun σ _ => q σ) ∨ₜ D)) :=
  leadsTo_of_groups (fun g => (stateSpec L (N.@g) s p q).toReadings) C
    (fun τ h => TrProp.eventually_intro τ (Or.inr h.1))
    fun _ τ ⟨hs, _, hT⟩ => eventually_of_spec (fun t => t = true)
      (fun _ _ ⟨hl, hT⟩ => let ⟨k, hk⟩ := hl hT; ⟨k, true, hk, rfl⟩)
      (fun _ _ _ h => Or.inl h) (fun _ ⟨hd, _⟩ => hd.elim) τ ⟨hs, hT⟩

variable [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Bool × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Bool)))) B]

/-- The crash in its three parts: what it takes from the live registry, the forest discharged
with the fact `X`, of any rank, and the emptied nodes handed in. -/
example (X D : iProp B GF) [Persistent D] [HasRank D Rank.zero]
    (T : TrProp (EventCfg Expr State Event)) (hX : ⊢ L.guarAt G s X T) (γ : Names)
    (tags : OblMap Bool) (js : List ThreadId) (hN : ↑N ⊆ E) (tc : Nat) (φ : ThreadId → Prop)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    live (factSpec L N s D T) γ tags ∗ members γ js ∗ X ⊢
      L.mupdAt G E E iprop(X ∗ Th.nodes tc φ ∗ [∗map] k ↦ _t ∈ tags, Obl.discharged k) := by
  have hE : ↑(factSpec L N s D T).oblN ⊆ E := fun i hi => hN i (nclose_subset N "obl" i hi)
  iintro ⟨Ho, Hm, HX⟩
  icases crash_acc $$ Ho Hm with ⟨%R, %C, %l, %⟨hwf, rfl⟩, Hth, HA, HB⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hth with ⟨Ha, Hk⟩
  imod crash hwf hE (fun _ => hX) $$ Hk HA HB HX with ⟨HX, Hk, HD⟩
  imodintro
  iframe HX
  isplitl [Ha Hk]
  · iapply crash_nodes hwf hφ
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe Ha Hk
  · iapply (bigSepM_tagsOf (fun k => Obl.discharged (B := B) (GF := GF) k)).1 $$ HD

/-- A crashing step: before it, the registry is opened and the mask comes down to empty, the dead
case refuted by the killer's state; after the step, the tail is the crash, the hand-in of the
nodes and the continuation `Ψ`. -/
example (Y : Spec L Bool s) (γ : Names) (js : List ThreadId) (K X P Ψ : iProp B GF)
    (hN : ↑Y.N ⊆ E) (hK : K ∗ Y.dead.pred G ⊢ False) (hX : ∀ t, ⊢ L.guarAt G s X (Y.goal t))
    (tc : Nat) (φ φ' : ThreadId → Prop) (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    registry Y γ ∗ members γ js ∗ K ∗ P ∗ (X -∗ Th.nodes tc φ' -∗ L.mupdAt G E E Ψ) ⊢
      L.fupdAt G E ∅ iprop(X ∗ Y.dead.pred G -∗ L.fupdAt G ∅ ∅ iprop(P ∗
        L.mupdAt G ∅ ∅ iprop(Th.nodes tc φ ∗ (Th.nodes tc φ' -∗ L.mupdAt G ∅ E Ψ)))) := by
  iintro ⟨#Hr, Hm, HK, HP, Hk⟩
  imod crash_open hN $$ Hr Hm with (⟨#HD, -⟩ | ⟨%tags, -, Hc⟩)
  · iexfalso
    iapply hK
    iframe HK HD
  imodintro
  iintro ⟨HX, #HD⟩
  imodintro
  iframe HP
  iapply crash_close hN hX hφ $$ Hc HX HD
  iintro HX - Hn
  iapply Hk $$ HX Hn

/-- A crashing step whose machine has a closing of its own, which it keeps before the registry is
opened; after the step, the whole tail, with the state interpretation `P` that the machine's
closing returns. -/
example (Y : Spec L Bool s) (γ : Names) (js : List ThreadId) (K X P Ψ : iProp B GF)
    (E₁ : NSet Name) (hN : ↑Y.N ⊆ E) (hE₁ : ↑Y.oblN ⊆ E₁) (hK : K ∗ Y.dead.pred G ⊢ False)
    (hX : ∀ t, ⊢ L.guarAt G s X (Y.goal t)) (tc : Nat) (φ φ' : ThreadId → Prop)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    registry Y γ ∗ members γ js ∗ K ∗
      L.fupdAt G E₁ E (L.fupdAt G E E₁ iprop(P ∗
        (X -∗ Th.nodes tc φ' -∗ L.mupdAt G E₁ E₁ Ψ))) ⊢
      L.fupdAt G E₁ ∅ iprop(X ∗ Y.dead.pred G -∗ L.fupdAt G ∅ ∅ iprop(P ∗
        L.mupdAt G ∅ ∅ iprop(Th.nodes tc φ ∗ (Th.nodes tc φ' -∗ L.mupdAt G ∅ E₁ Ψ)))) := by
  iintro ⟨#Hr, Hm, HK, Hpre⟩
  imod Hpre with Hcl
  imod crash_open hN $$ Hr Hm with (⟨#HD, -⟩ | ⟨%tags, -, Hc⟩)
  · iexfalso
    iapply hK
    iframe HK HD
  imodintro
  iintro ⟨HX, #HD⟩
  iapply crash_close_si hE₁ hX hφ $$ Hc HX HD
  imod Hcl with ⟨HP, Hk⟩
  imodintro
  iframe HP
  iintro HX - Hn
  iapply Hk $$ HX Hn

end LantanaTest.Extensions.CrashRegistry
