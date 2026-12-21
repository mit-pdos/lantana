/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.CrashRegistry.Readings

/-! # The crash registry: response properties from its reading

The reading of a group's readings gives a response property of the group, "whenever triggered,
eventually the goal", where the goal of every tag includes the crash case: at one position, and
across the groups of a run, one at a time. See `docs/crash-registry.md`, §8.

## Main statements
`eventually_of_spec`, `leadsTo_of_groups` -/

@[expose] public section

namespace Lantana

open Iris Iris.Std
open scoped Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event : Type} {Tag : Type}

/-- Within a group, at one position: where the trigger `T` holds, the goal `Q` holds then or
later. -/
theorem eventually_of_spec {G : Readings Expr State Event Tag}
    {T Q : TrProp (EventCfg Expr State Event)} (R : Tag → Prop)
    (hlink : ∀ tags, (G.linkSpec tags ∧ₜ T) ⊆ ⌜∃ k t, get? tags k = some t ∧ R t⌝ₜ)
    (hgoal : ∀ t, R t → G.goal t ⊆ Q)
    (hdead : (G.deadSpec ∧ₜ T) ⊆ ◇ₜ Q) :
    (G.spec ∧ₜ T) ⊆ ◇ₜ Q := by
  intro τ ⟨hs, hT⟩
  rcases hs with ⟨tags, hl, hall⟩ | hd
  · obtain ⟨k, t, hk, hR⟩ := hlink tags τ ⟨hl, hT⟩
    exact TrProp.eventually_mono (hgoal t hR) τ (TrProp.until_eventually τ (hall k t hk))
  · exact hdead τ ⟨hd, hT⟩

/-- Across groups: from a property that always gives an escape `D` or the current group's
reading with its condition. -/
theorem leadsTo_of_groups {ι : Type} (G : ι → Readings Expr State Event Tag)
    {T Q D : TrProp (EventCfg Expr State Event)} (C : ι → TrProp (EventCfg Expr State Event))
    (hD : (D ∧ₜ T) ⊆ ◇ₜ Q)
    (hC : ∀ i, ((G i).spec ∧ₜ C i ∧ₜ T) ⊆ ◇ₜ Q) :
    (□ₜ (D ∨ₜ ∃ₜ i, C i ∧ₜ (G i).spec)) ⊆ (T ⇝ₜ Q) :=
  TrProp.leadsTo_of_always fun τ ⟨h, hT⟩ =>
    h.elim (fun hd => hD τ ⟨hd, hT⟩) fun ⟨i, hc, hs⟩ => hC i τ ⟨hs, hc, hT⟩

end CrashRegistry

end Lantana
