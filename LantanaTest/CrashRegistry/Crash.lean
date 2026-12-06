/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the crash of a crash registry: a group whose goals are guaranteed by a fact `X`,
crashed by `crash_acc`, `crash` and `crash_nodes` in order; `crash_open` composed with
`crash_close`, and with `crash_close_si` for a machine whose state interpretation its own closing
returns, against the tail of `lwp_lift_step_gen_si_late_owned` over an arbitrary `lWP`, with the
dead case refuted by the killer's state; the response property of a group whose link and goal
are state predicates, by `eventually_of_spec` in each group and `leadsTo_of_groups` across the
groups; and the axioms of the main lemmas. -/

namespace LantanaTest.CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Lantana.CrashRegistry
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open scoped Lantana.TrProp Lantana.TrSpec

section Crash

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- A group whose goals are the reading `G` of a fact `X` and whose dead state is a fact `D`:
tags `Bool`, trivial left sides, layer `0`, the link `True`. -/
noncomputable def factSpec (N : Namespace) (X D : IProp GF) [Persistent D] [Timeless D]
    (G : TrSpec Expr State Event GF) (_hX : ⊢ X ⊨ₜ G) : Spec Expr State Event (GF := GF) Bool where
  N := N
  left _ := TrSpec.true
  goal _ := G
  layer _ := 0
  link _ := iprop(True)
  linkSpec _ := TrSpec.true
  guar_link _ := guar_true
  dead := D
  deadSpec := TrSpec.true
  guar_dead := guar_true

variable [CrashRegistryG GF Bool]

/-- The crash in its three parts: what it takes from the opened registry, the forest discharged
with `X` after the later, and the emptied nodes handed in. -/
example (N : Namespace) (X D : IProp GF) [Persistent D] [Timeless D]
    (G : TrSpec Expr State Event GF) (hX : ⊢ X ⊨ₜ G) (γ : Names) (tags : OblMap Bool)
    (js : List ThreadId) (E : CoPset) (hN : ↑N ⊆ E) (tc : Nat) (φ : ThreadId → Prop)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    opened (factSpec N X D G hX) γ tags ∗ members γ js ∗ X ⊢
      ▷ |={E}=>m X ∗ Th.nodes tc φ ∗ [∗map] k ↦ _t ∈ tags, Obl.discharged k := by
  have hE : ↑(factSpec N X D G hX).oblN ⊆ E := nclose_subseteq' _ hN
  have hG : ∀ t, ⊢ X ⊨ₜ (factSpec N X D G hX).goal t := fun _ => hX
  iintro ⟨Ho, Hm, HX⟩
  icases crash_acc $$ Ho Hm with ⟨%R, %C, %l, %⟨hwf, rfl⟩, Hth, HA, HB⟩
  inext
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hth with ⟨Ha, Hk⟩
  imod crash hwf hE hG $$ Hk HA HB HX with ⟨HX, Hk, HD⟩
  imodintro
  iframe HX
  isplitl [Ha Hk]
  · iapply crash_nodes hwf hφ
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe Ha Hk
  · iapply (bigSepM_tagsOf (fun k => Obl.discharged (GF := GF) k)).1 $$ HD

/-! ## The response property of a group -/

/-- A group whose link says that, where the state satisfies `p`, a promise tagged `true` is
registered, and whose goals say that the state satisfies `q`; the dead state is `False`. -/
noncomputable def stateSpec (N : Namespace) (p q : State → Prop) :
    Spec Expr State Event (GF := GF) Bool where
  N := N
  left _ := TrSpec.true
  goal _ := TrSpec.state fun σ _ => q σ
  layer _ := 0
  link tags := iprop(⌜∀ σ, p σ → ∃ k, get? tags k = some true⌝)
  linkSpec tags := TrSpec.state fun σ _ => p σ → ∃ k, get? tags k = some true
  guar_link tags := guar_state _ _ fun σ _ _ => by
    iintro ⟨-, %h⟩
    ipureintro
    exact h σ
  dead := iprop(False)
  deadSpec := TrSpec.pure False
  guar_dead := guar_false

/-- Across the groups of a run, one at a time: where the state satisfies `p`, it satisfies `q`
then or later, or the escape `D` holds. -/
example (N : Namespace) (p q : State → Prop) (C : Nat → TrProp (EventCfg Expr State Event))
    (D : TrProp (EventCfg Expr State Event)) :
    (□ₜ (D ∨ₜ ∃ₜ g, C g ∧ₜ (spec (stateSpec (GF := GF) (N.@g) p q)).external)) ⊆
      ((TrProp.state fun σ _ => p σ) ⇝ₜ
        ((TrProp.state (Expr := Expr) (Event := Event) fun σ _ => q σ) ∨ₜ D)) :=
  leadsTo_of_groups (fun g => (stateSpec (N.@g) p q).toReadings) C
    (fun τ h => TrProp.eventually_intro τ (Or.inr h.1))
    fun _ τ ⟨hs, _, hT⟩ => eventually_of_spec (fun t => t = true)
      (fun _ _ ⟨hl, hT⟩ => let ⟨k, hk⟩ := hl hT; ⟨k, true, hk, rfl⟩)
      (fun _ _ _ h => Or.inl h) (fun _ ⟨hd, _⟩ => hd.elim) τ ⟨hs, hT⟩

end Crash

/-! ## The crash on a step -/

section Step

variable {Expr State Event Val Ectx : Type} {GF : BundledGFunctors}
variable [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
  [Fairness.Assumptions Idx Expr State] [CrashRegistryG GF Bool]

/-- A crashing step: before it, the registry is opened and the mask comes down to empty, the dead
case refuted by the killer's state `K`; the step gives the killer its fact `X` and the dead
state; after the step's later, the tail of `lwp_lift_step_gen_si_late_owned`, where `P` stands
for the state interpretation, is the crash, the hand-in of the nodes and the continuation. -/
example (S : Spec Expr State Event (GF := GF) Bool) (γ : Names) (js : List ThreadId)
    (K X P : IProp GF) (E : CoPset) (hN : ↑S.N ⊆ E) (hK : K ∗ S.dead ⊢ False)
    (hX : ∀ t, ⊢ X ⊨ₜ S.goal t) (tc : Nat) (φ φ' : ThreadId → Prop)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) (s : Stuckness) (i : ThreadId) (e : Expr)
    (Φ : Val → IProp GF) :
    registry S γ ∗ members γ js ∗ K ∗ P ∗
      (X -∗ Th.nodes tc φ' -∗ |={E}=>m lWP e @ s; i; E {{ Φ }}) ⊢
      |={E, ∅}=> (X ∗ S.dead -∗ alc iprop(|={∅}=> P ∗
        |={∅}=>m (Th.nodes tc φ ∗ (Th.nodes tc φ' -∗ |={∅, E}=>m lWP e @ s; i; E {{ Φ }})))) := by
  iintro ⟨#Hr, Hm, HK, HP, Hk⟩
  imod crash_open hN $$ Hr Hm with (⟨#HD, -⟩ | ⟨%tags, -, Hc⟩)
  · iexfalso
    iapply hK
    iframe HK HD
  imodintro
  iintro ⟨HX, #HD⟩
  iapply alc_later.2
  iapply alc_intro
  inext
  imodintro
  iframe HP
  iapply crash_close hN hX hφ $$ Hc HX HD
  iintro HX - Hn
  iapply Hk $$ HX Hn

/-- A crashing step whose machine has a closing of its own: before the step, the machine's
update takes the mask from `E₁` to `E` and keeps its closing, then the registry is opened and the
mask comes down to empty, the dead case refuted by the killer's state `K`; after the step's
later, the whole tail of `lwp_lift_step_gen_si_late_owned`, where the state interpretation `P` is
what the machine's closing returns. -/
example (S : Spec Expr State Event (GF := GF) Bool) (γ : Names) (js : List ThreadId)
    (K X P : IProp GF) (E E₁ : CoPset) (hN : ↑S.N ⊆ E) (hE₁ : ↑S.oblN ⊆ E₁)
    (hK : K ∗ S.dead ⊢ False) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t) (tc : Nat) (φ φ' : ThreadId → Prop)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) (s : Stuckness) (i : ThreadId) (e : Expr)
    (Φ : Val → IProp GF) :
    registry S γ ∗ members γ js ∗ K ∗
      (|={E₁, E}=> |={E, E₁}=> P ∗
        (X -∗ Th.nodes tc φ' -∗ |={E₁}=>m lWP e @ s; i; E₁ {{ Φ }})) ⊢
      |={E₁, ∅}=> (X ∗ S.dead -∗ alc iprop(|={∅}=> P ∗
        |={∅}=>m (Th.nodes tc φ ∗
          (Th.nodes tc φ' -∗ |={∅, E₁}=>m lWP e @ s; i; E₁ {{ Φ }})))) := by
  iintro ⟨#Hr, Hm, HK, Hpre⟩
  imod Hpre with Hcl
  imod crash_open hN $$ Hr Hm with (⟨#HD, -⟩ | ⟨%tags, -, Hc⟩)
  · iexfalso
    iapply hK
    iframe HK HD
  imodintro
  iintro ⟨HX, #HD⟩
  iapply alc_later.2
  iapply alc_intro
  inext
  iapply crash_close_si hE₁ hX hφ $$ Hc HX HD
  imod Hcl with ⟨HP, Hk⟩
  imodintro
  iframe HP
  iintro HX - Hn
  iapply Hk $$ HX Hn

end Step

/-! ## Axioms -/

/-- info: 'Lantana.CrashRegistry.crash_acc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.crash_acc

/-- info: 'Lantana.CrashRegistry.crash' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.crash

/-- info: 'Lantana.CrashRegistry.crash_nodes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.crash_nodes

/-- info: 'Lantana.CrashRegistry.crash_open' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.crash_open

/-- info: 'Lantana.CrashRegistry.crash_close' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.crash_close

/-- info: 'Lantana.CrashRegistry.crash_close_si' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.crash_close_si

/-- info: 'Lantana.CrashRegistry.eventually_of_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.eventually_of_spec

/-- info: 'Lantana.CrashRegistry.leadsTo_of_groups' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.leadsTo_of_groups

end LantanaTest.CrashRegistry
