/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Events
public import Lantana.HeapLang.Examples.FlagFork

/-! Tests for three statement forms: an implication whose antecedent is a state atom
(`guar_imp_state`, `guar_imp_stateEvents`), with "if the flag is not set, a thread still owes
it" and "always, if triggered then eventually the flag is set"; state facts under `◇`
(`guar_state_except0`, `guar_stateEvents_except0`, `StateFactExcept0`,
`StateEventsFactExcept0`), with an invariant whose timeless content is registered as an always;
and the temporal property with safety from one premise (`lwp_adequacy_temporal_safety` on the
program of `FlagFork`, `lwp_adequacy_temporal_notStuck` on the counter of `LantanaTest.Events`,
a language without values). -/

@[expose] public noncomputable section

namespace LantanaTest.StatementForms

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp Lantana.TrSpec

section Rules
variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-! ## An implication whose antecedent is a state atom -/

section Imp
/- A flag of the state and a ghost fact tied to it; a trigger of the state and a ghost fact tied
to it. -/
variable (flag trig : State → Bool) (flagged triggered : Bool → IProp GF)
  [∀ b, StateFact (flagged b) fun σ (_ : ThreadPool Expr) => flag σ = b]
  [∀ b, StateFact (triggered b) fun σ (_ : ThreadPool Expr) => trig σ = b]
  (N N' : Namespace) (k : OblId) (q : Qp)

omit [TemporalGS Expr State Event GF] in
/-- A state fact gives its predicate beside the state interpretation and the resource. -/
theorem stateFact_keep (P : IProp GF) (φ : State → ThreadPool Expr → Prop) [StateFact P φ]
    (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ P ⊢ (stateInterp σ es tp ∗ P) ∗ ⌜φ σ tp⌝ :=
  persistent_entails_left (StateFact.state_fact σ es tp)

/-- If the flag is not set, a thread still owes it: the `finallyI` is owned where the ghost
fact, tied to the flag, says that it is not set. -/
theorem guar_owes_flag :
    ⊢@{IProp GF} iprop(∃ b, flagged b ∗ (⌜b = false⌝ → finallyI N k q (flagged true))) ⊨ₜ
      (TrSpec.state (fun σ _ => flag σ = false) →ₛ
        ◇ₛ TrSpec.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true) := by
  refine (IntoGuar.into_guar :
    ⊢@{IProp GF} finallyI N k q (flagged true) ⊨ₜ
      ◇ₛ TrSpec.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true).trans
    (guar_imp_state _ _ _ fun σ es tp hσ => ?_)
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
      (TrSpec.state (fun σ _ => trig σ = true) →ₛ
        ◇ₛ TrSpec.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true) := by
  refine (IntoGuar.into_guar :
    ⊢@{IProp GF} finallyI N k q (flagged true) ⊨ₜ
      ◇ₛ TrSpec.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true).trans
    (guar_imp_state _ _ _ fun σ es tp hσ => ?_)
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
      □ₛ (TrSpec.state (fun σ _ => trig σ = true) →ₛ
        ◇ₛ TrSpec.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true) :=
  guar_alwaysI_valid (guar_triggerContent flag trig flagged triggered N k q)

/-- The same on traces: the trigger leads to the flag. -/
theorem guar_always_leadsTo :
    ⊢@{IProp GF} alwaysI N' (triggerContent flagged triggered N k q) ⊨ₜ
      (□ₛ (TrSpec.state (fun σ _ => trig σ = true) →ₛ
        ◇ₛ TrSpec.state (Expr := Expr) (Event := Event) fun σ _ => flag σ = true)).cast
        (TrProp.state (fun σ _ => trig σ = true) ⇝ₜ TrProp.state fun σ _ => flag σ = true)
        (TrProp.subset_refl _) :=
  (guar_always_trigger flag trig flagged triggered N N' k q).trans (guar_cast _ _)

/-- An antecedent that reads the events so far. -/
example (φ : State → List Event → ThreadPool Expr → Prop) (P Q : IProp GF)
    (G : TrSpec Expr State Event GF)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q)
    (hQ : ⊢ Q ⊨ₜ G) :
    ⊢ P ⊨ₜ (TrSpec.stateEvents φ →ₛ G) :=
  hQ.trans (guar_imp_stateEvents φ P Q hφ)

end Imp

/-! ## State facts under `◇` -/

section Except0
variable (I J : IProp GF) (φ ψ : State → ThreadPool Expr → Prop) [StateFact I φ]
  (N : Namespace) (E : CoPset)

/-- A fact entailed under `◇` only. -/
example (hJ : ∀ σ es tp, stateInterp σ es tp ∗ J ⊢ ◇ ⌜ψ σ tp⌝) :
    ⊢@{IProp GF} J ⊨ₜ TrSpec.state ψ :=
  guar_state_except0 ψ J hJ

/-- The same for a predicate of the events so far. -/
example (χ : State → List Event → ThreadPool Expr → Prop)
    (hJ : ∀ σ es tp, stateInterp σ es tp ∗ J ⊢ ◇ ⌜χ σ es tp⌝) :
    ⊢@{IProp GF} J ⊨ₜ TrSpec.stateEvents χ :=
  guar_stateEvents_except0 χ J hJ

/-- The timeless content of an invariant comes out under a later: its fact holds under `◇`. -/
example [Timeless I] : StateFactExcept0 iprop(▷ I) φ := inferInstance

theorem guar_later [Timeless I] : ⊢@{IProp GF} iprop(▷ I) ⊨ₜ TrSpec.state φ :=
  guar_stateFactExcept0 _ _

/-- The same guarantee, inferred. -/
example [Timeless I] : ⊢@{IProp GF} iprop(▷ I) ⊨ₜ TrSpec.state φ := IntoGuar.into_guar

/-- The invariant, registered as an always read as its content under a later. -/
theorem alwaysI_register_later (hN : ↑N ⊆ E) :
    inv N I ⊢ |={E}=>m alwaysIAs (Expr := Expr) (State := State) N I iprop(▷ I) := by
  iintro #Hinv
  iapply alwaysI_register hN $$ Hinv
  imodintro
  iintro HI
  inext
  iexact HI

/-- It guarantees that the state fact always holds. -/
theorem guar_alwaysIAs_later [Timeless I] :
    ⊢@{IProp GF} alwaysIAs (Expr := Expr) (State := State) N I iprop(▷ I) ⊨ₜ
      □ₛ TrSpec.state φ :=
  guar_alwaysIAs_valid (guar_later I φ)

/-- The same, inferred. -/
example [Timeless I] :
    ⊢@{IProp GF} alwaysIAs (Expr := Expr) (State := State) N I iprop(▷ I) ⊨ₜ
      □ₛ TrSpec.state φ :=
  IntoGuar.into_guar

/-- An invariant whose content has a fact under `◇` only, registered with its guarantee. -/
theorem alwaysIGuar_register_except0 (hJ : ∀ σ es tp, stateInterp σ es tp ∗ J ⊢ ◇ ⌜ψ σ tp⌝)
    (hN : ↑N ⊆ E) :
    inv N J ⊢ |={E}=>m alwaysIGuar (Expr := Expr) (State := State) N J (TrSpec.state ψ) := by
  iintro #Hinv
  iapply alwaysIGuar_register hN $$ Hinv
  inext
  iapply guar_state_except0 ψ J hJ

/-- A fact under `◇` through the class, for a predicate of the events so far. -/
example (χ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFactExcept0 J χ] : ⊢@{IProp GF} J ⊨ₜ TrSpec.stateEvents χ :=
  guar_stateEventsFactExcept0 J χ

/-- The atoms stay complete. -/
example : TrSpec.Complete (□ₛ TrSpec.state (Event := Event) (GF := GF) φ) := inferInstance

end Except0

end Rules

/-! ## The temporal property and safety from one premise -/

section FlagFork
open Lantana.HeapLang Lantana.HeapLang.Examples Lantana.HeapLang.Examples.FlagFork

/-- The program of `FlagFork`: liveness and safety on the same fair behaviors, from one proof of
the premise. -/
theorem main_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ safetyIris 0 (fun _ v => v = v42) τ := by
  refine lwp_adequacy_temporal_safety (GF := ExGF) σ0 tp0 (gMain 0) (rMain 0)
    (gMain_external_subset 0) 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro Hc HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HG HB with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists mainRes 0 μ
  isplitr
  · iapply guar_mainRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

end FlagFork

section Events
open LantanaTest.Events

/-- The counter, a language without values: the events so far are those the state determines,
and no thread is ever stuck, on the same fair behaviors. -/
theorem counter_notStuck (τ : Trace (EventCfg Exp St Nat)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([.count], 0)) :
    rEvents τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Exp St Nat => c.cfg.NotStuck) τ := by
  refine lwp_adequacy_temporal_notStuck (GF := EventsGF) (Idx := Empty) 0 [.count] gEvents
    rEvents gEvents_external_subset τ hbeh hfair (Fairness.Assumptions.hold_empty _) hpos hinit
    (List.cons_ne_nil _ _) ?_
  intro _ _
  refine ⟨0, ?_⟩
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  isplitr
  · rw [stateInterp_eq]
    ipureintro
    rfl
  rw [show List.range [Exp.count].length = [0] from rfl]
  iintro - HT -
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HB⟩
  imod alwaysI_alloc (N := eventsN) (P := iprop(True)) $$ [] with #HA
  · inext
    itrivial
  imodintro
  iexists alwaysI eventsN iprop(True)
  isplitr
  · iapply guar_alwaysI_events
  iframe HA
  iintro -
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply counter_spec $$ HB

end Events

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
info: 'Lantana.guar_stateEvents_except0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms guar_stateEvents_except0

/--
info: 'Lantana.guar_state_except0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms guar_state_except0

/--
info: 'Lantana.guar_stateFactExcept0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms guar_stateFactExcept0

/--
info: 'Lantana.guar_stateEventsFactExcept0' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_stateEventsFactExcept0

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

/--
info: 'LantanaTest.StatementForms.main_liveness_safety' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_liveness_safety

/--
info: 'LantanaTest.StatementForms.counter_notStuck' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms counter_notStuck

end LantanaTest.StatementForms

end
