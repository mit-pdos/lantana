/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry.Basic

/-! # The crash registry: response properties from its reading

The reading `spec S` of a registry gives a response property of its group, "whenever triggered,
eventually the goal", where the goal of every tag includes the crash case. At one position
(`eventually_of_spec`): where the trigger holds, the link registers a promise whose tag satisfies
a predicate `R`, and the goal of such a tag gives the target's goal; or the group is dead. Across
the groups of a run, one at a time (`leadsTo_of_groups`): from a formula that always gives either
an escape or the reading of the current group, with a condition `C i` that says which group is
current.
-/

@[expose] public section

namespace Lantana

open Iris Iris.Std
open Iris.ProgramLogic (Language)
open scoped Lantana.TrSpec Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {Tag : Type}

/-- Within a group, at one position: where the trigger holds, the goal holds then or later. -/
theorem eventually_of_spec {S : Spec Expr State Event (GF := GF) Tag}
    {T B : TrProp (EventCfg Expr State Event)} (R : Tag → Prop)
    (hlink : ∀ tags, ((S.linkSpec tags).external ∧ₜ T) ⊆ ⌜∃ k t, get? tags k = some t ∧ R t⌝ₜ)
    (hgoal : ∀ t, R t → (S.goal t).external ⊆ B)
    (hdead : (S.deadSpec.external ∧ₜ T) ⊆ ◇ₜ B) :
    ((spec S).external ∧ₜ T) ⊆ ◇ₜ B := by
  intro τ ⟨hs, hT⟩
  rcases hs with ⟨tags, hl, hall⟩ | hd
  · obtain ⟨k, t, hk, hR⟩ := hlink tags τ ⟨hl, hT⟩
    exact TrProp.eventually_mono (hgoal t hR) τ (TrProp.until_eventually τ (hall k t hk))
  · exact hdead τ ⟨hd, hT⟩

/-- Across groups: from a formula that always gives an escape or the current group's reading. -/
theorem leadsTo_of_groups {ι : Type} (S : ι → Spec Expr State Event (GF := GF) Tag)
    {T B D : TrProp (EventCfg Expr State Event)} (C : ι → TrProp (EventCfg Expr State Event))
    (hD : (D ∧ₜ T) ⊆ ◇ₜ B)
    (hC : ∀ i, ((spec (S i)).external ∧ₜ C i ∧ₜ T) ⊆ ◇ₜ B) :
    (□ₜ (D ∨ₜ ∃ₜ i, C i ∧ₜ (spec (S i)).external)) ⊆ (T ⇝ₜ B) :=
  TrProp.leadsTo_of_always fun τ ⟨h, hT⟩ =>
    h.elim (fun hd => hD τ ⟨hd, hT⟩) fun ⟨i, hc, hs⟩ => hC i τ ⟨hs, hc, hT⟩

end CrashRegistry

end Lantana
