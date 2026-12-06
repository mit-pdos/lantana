/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the language-independent trace layer (`Lantana.Temporal`): the connectives and
their notations at any configuration type, the thread systems and their behaviors, and Lantana's
language as an instance. -/

namespace LantanaTest.Temporal

open Lantana
open Iris.ProgramLogic (Language toVal)
open scoped Lantana.TrProp

section Generic

variable {C : Type}

/-- The notations parse at any configuration type, with negation and the two-position atom. -/
example (R : C → C → Prop) (φ : AProp C) :
    (□ₜ ◇ₜ TrProp.step R ∧ₜ ¬ₜ TrProp.atomic φ) ⊆ (□ₜ ◇ₜ TrProp.step R) :=
  TrProp.and_elim_left

/-- Infinitely often is the same at every position of a run. -/
example (P : TrProp C) (τ : Trace C) (m : Nat) :
    (□ₜ ◇ₜ P) τ ↔ (□ₜ ◇ₜ P) { τ with pos := m } :=
  TrProp.absolute_always_eventually τ m

/-- Weak fairness is weaker than strong fairness, for any enabling condition and grant. -/
example (A G : TrProp C) : (□ₜ ◇ₜ A →ₜ □ₜ ◇ₜ G) ⊆ (◇ₜ □ₜ A →ₜ □ₜ ◇ₜ G) :=
  TrProp.imp_mono TrProp.eventually_always_subset (TrProp.subset_refl _)

end Generic

section ThreadSystem

variable {C : Type} [ThreadSystem C]

/-- A behavior is a run of the thread system from the current position on. -/
example (τ : Trace C) :
    isBehavior τ ↔
      ∀ m, τ.pos ≤ m → ∃ i, ThreadSystem.step i (τ.seq m) (τ.seq (m + 1)) :=
  isBehavior_iff

example (τ : Trace C) (h : isBehavior τ) : isBehavior τ.next.next := h.next.next

end ThreadSystem

section Lantana

variable {Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val]

example : ThreadSystem (EventCfg Expr State Event) := inferInstance

example : ThreadSystem (Cfg Expr State) := inferInstance

/-- At Lantana's instance, a behavior is a sequence of trace steps from the current position,
each emitting the events of the next position. -/
example (τ : Trace (EventCfg Expr State Event)) :
    isBehavior τ ↔ ∀ m, τ.pos ≤ m →
      ∃ i, TraceStep i (τ.seq m).cfg (τ.seq (m + 1)).events (τ.seq (m + 1)).cfg :=
  Iff.rfl

/-- At Lantana's instance, a thread is inactive exactly when it is not active. -/
example (i : ThreadId) (τ : Trace (EventCfg Expr State Event)) :
    inactive i τ ↔ τ.now.cfg.Inactive i :=
  inactive_iff.trans Cfg.inactive_iff_not_active.symm

/-- At Lantana's instance, a crashed thread is inactive. -/
example (i : ThreadId) (τ : Trace (EventCfg Expr State Event)) (h : τ.now.cfg.Crashed i) :
    inactive i τ :=
  inactive_iff.mpr (Cfg.inactive_iff_not_active.mp (.inr (.inr h)))

/-- At Lantana's instance, a thread of the pool that is neither a value nor crashed is active. -/
example (i : ThreadId) (τ : Trace (EventCfg Expr State Event)) (e : Expr)
    (he : τ.now.cfg.1[i]? = some e) (hv : toVal e = none) (hc : ¬ τ.now.cfg.Crashed i) :
    active i τ :=
  active_iff.mpr ⟨e, he, hv, fun h => hc ⟨e, he, h⟩⟩

end Lantana

/-- info: 'Lantana.TrProp.absolute_always_eventually' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TrProp.absolute_always_eventually

/--
info: 'Lantana.TrProp.not_always_eventually_subset' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TrProp.not_always_eventually_subset

end LantanaTest.Temporal
