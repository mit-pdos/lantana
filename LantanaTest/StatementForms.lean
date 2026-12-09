/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.FlagFork

/-! Tests for two statement forms: an implication whose antecedent is a state atom
(`guar_imp_state`, `guar_imp_stateEvents`), with "if the flag is not set, a thread still owes
it" and "always, if triggered then eventually the flag is set"; and the temporal property with
safety from one premise (`lwp_adequacy_temporal_safety` on the program of `FlagFork`). -/

@[expose] public noncomputable section

namespace LantanaTest.StatementForms

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

section Rules
variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [InvDomain GF]
  [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [StateInterpRank Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-! ## An implication whose antecedent is a state atom -/

section Imp
/- A flag of the state and a ghost fact tied to it; a trigger of the state and a ghost fact tied
to it. -/
variable (flag trig : State → Bool) (flagged triggered : Bool → IProp GF) {r : GF.I}
  [∀ b, HasRank (flagged b) r] [∀ b, HasRank (triggered b) r]
  [∀ b, StateFact (flagged b) fun σ (_ : ThreadPool Expr) => flag σ = b]
  [∀ b, StateFact (triggered b) fun σ (_ : ThreadPool Expr) => trig σ = b]
  (N N' : Namespace) (k : OblId) (q : Qp)

omit [InvGS GF] [InvDomain GF] [TemporalGS Expr State Event GF]
  [StateInterpRank Expr State Event GF] in
/-- A state fact gives its predicate beside the state interpretation and the resource. -/
theorem stateFact_keep (P : IProp GF) (φ : State → ThreadPool Expr → Prop) [StateFact P φ]
    (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ P ⊢ (stateInterp σ es tp ∗ P) ∗ ⌜φ σ tp⌝ :=
  persistent_entails_left (StateFact.state_fact σ es tp)

variable [FullDomain GF]

/-- If the flag is not set, a thread still owes it: the `finallyI` is owned where the ghost
fact, tied to the flag, says that it is not set. -/
theorem guar_owes_flag :
    ⊢@{IProp GF} iprop(∃ b, flagged b ∗ (⌜b = false⌝ → finallyI N k q (flagged true))) ⊨ₜ
      (TrProp.state (fun σ _ => flag σ = false) →ₜ
        ◇ₜ TrProp.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true) := by
  refine (IntoGuar.into_guar :
    ⊢@{IProp GF} finallyI N k q (flagged true) ⊨ₜ
      ◇ₜ TrProp.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true).trans
    (guar_imp_state _ _ _ Rank.le_rfl fun σ es tp hσ => ?_)
  iintro ⟨Hs, %b, Hf, HF⟩
  icases stateFact_keep (flagged b) _ σ es tp $$ [Hs Hf] with ⟨⟨Hs, -⟩, %hb⟩
  · iframe
  iframe Hs
  iapply HF
  ipureintro
  rw [← hb, hσ]

/-- The content of the always: the `finallyI` of the flag is owned only where the ghost fact
says triggered. -/
abbrev triggerContent : IProp GF :=
  iprop(∃ b, triggered b ∗ (⌜b = true⌝ → finallyI N k q (flagged true)))

theorem guar_triggerContent :
    ⊢@{IProp GF} triggerContent flagged triggered N k q ⊨ₜ
      (TrProp.state (fun σ _ => trig σ = true) →ₜ
        ◇ₜ TrProp.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true) := by
  refine (IntoGuar.into_guar :
    ⊢@{IProp GF} finallyI N k q (flagged true) ⊨ₜ
      ◇ₜ TrProp.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true).trans
    (guar_imp_state _ _ _ Rank.le_rfl fun σ es tp hσ => ?_)
  iintro ⟨Hs, %b, Ht, HF⟩
  icases stateFact_keep (triggered b) _ σ es tp $$ [Hs Ht] with ⟨⟨Hs, -⟩, %hb⟩
  · iframe
  iframe Hs
  iapply HF
  ipureintro
  rw [← hb, hσ]

/-- Always, if triggered then eventually the flag is set: an `alwaysI` of the content. -/
theorem guar_always_trigger :
    ⊢@{IProp GF} alwaysI N' (triggerContent flagged triggered N k q) ⊨ₜ
      □ₜ (TrProp.state (fun σ _ => trig σ = true) →ₜ
        ◇ₜ TrProp.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true) :=
  guar_alwaysI_valid (Rank.lt_succ _) (guar_triggerContent flag trig flagged triggered N k q)

/-- The same as a leads-to: the trigger leads to the flag. -/
theorem guar_always_leadsTo :
    ⊢@{IProp GF} alwaysI N' (triggerContent flagged triggered N k q) ⊨ₜ
      (TrProp.state (fun σ _ => trig σ = true) ⇝ₜ
        TrProp.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true) :=
  guar_always_trigger flag trig flagged triggered N N' k q

/-- An antecedent that reads the events so far. -/
example (φ : State → List Event → ThreadPool Expr → Prop) (P Q : IProp GF) {r s : GF.I}
    [HasRank P s] [HasRank Q r] (hrs : r ≤ s) (G : TrProp (EventCfg Expr State Event))
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q)
    (hQ : ⊢ Q ⊨ₜ G) :
    ⊢ P ⊨ₜ (TrProp.stateEvents φ →ₜ G) :=
  hQ.trans (guar_imp_stateEvents φ P Q hrs hφ)

end Imp

end Rules

/-! ## The temporal property and safety from one premise -/

section FlagFork
open Lantana.HeapLang Lantana.HeapLang.Examples Lantana.HeapLang.Examples.FlagFork

/-- The program of `FlagFork`: liveness and safety on the same fair behaviors, from one proof of
the premise. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ safetyIris 0 (fun _ v => v = v42) τ := by
  refine lwp_adequacy_temporal_safety (GF := ExGF) σ0 tp0 (gMain 0) (rMain 0)
    (gMain_external_subset 0) 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HG HB with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes 0 μ, HasRank.fits⟩
  isplitr
  · iapply guar_mainRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

end FlagFork

/-! ## Axioms -/

/-- info: 'Lantana.histLb_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms histLb_record

/--
info: 'Lantana.guar_imp_stateEvents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms guar_imp_stateEvents

/-- info: 'Lantana.guar_imp_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guar_imp_state

/--
info: 'Lantana.lwp_adequacy_temporal_safety' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_adequacy_temporal_safety

/--
info: 'Lantana.lwp_adequacy_temporal_notStuck' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_adequacy_temporal_notStuck

end LantanaTest.StatementForms

end
