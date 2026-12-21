/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Fairness

/-! # Actions owned by threads

`Fairness.OwnedActions Idx Expr State`: the actions that a language declares as data, each owned
by a thread, whose steps alone grant it. The declared assumptions are the owners' views of the
actions, and they hold where every action is strongly fair. A step of a thread grants only
assumptions that it owns (`grantsOnly_move`). See `docs/fairness.md`, §1 and §4. -/

@[expose] public section

namespace Lantana

open Iris
open Iris.ProgramLogic (Language)
open Iris.ProgramLogic.PrimStep (primStep)
open Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff)

/-- The actions that a language declares, each owned by a thread. -/
class Fairness.OwnedActions (Idx : Type) (Expr State : outParam Type) {Event Val : outParam Type}
    [Language Expr State Event Val] [Crash Expr State Event Val] where
  /-- The thread that owns the action of an index. -/
  owner : Idx → ThreadId
  /-- The action of an index. -/
  action : Idx → Fairness.Action (Cfg Expr State)
  /-- Every grant is a step of the owner. -/
  ownGrant : ∀ f, (action f).OwnGrant (owner f)
  /-- A grant from a configuration where the action is enabled changes the owner's entry. -/
  grant_changes : ∀ f (c c' : Cfg Expr State), (action f).enabled c → (action f).grant c c' →
    c.1[owner f]? ≠ c'.1[owner f]?

namespace Fairness.OwnedActions

variable {Idx Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] [OwnedActions Idx Expr State]

/-- The declared assumptions: the owners' views of the actions. -/
instance toAssumptions : Fairness.Assumptions Idx Expr State where
  get f := (action f).own (owner f)
  stutter_ungranted f c := fun ⟨⟨_, hen⟩, hg⟩ => grant_changes f c c hen hg rfl

variable {τ : Trace (Cfg Expr State)}

theorem hold_of_strongFair (h : ∀ f : Idx, (action f).strongFair τ) :
    Fairness.Assumptions.hold (Idx := Idx) τ :=
  fun f => Fairness.Action.own_holds_of_strongFair (ownGrant f) τ (h f)

theorem strongFair_of_hold (hsched : ∀ f : Idx, stepOfInfOften (owner f) τ)
    (hper : ∀ f : Idx, (action f).persists (owner f) τ)
    (h : Fairness.Assumptions.hold (Idx := Idx) τ) (f : Idx) : (action f).strongFair τ :=
  Fairness.Action.strongFair_of_own_holds τ ⟨hsched f, hper f, h f⟩

theorem hold_iff_strongFair (hsched : ∀ f : Idx, stepOfInfOften (owner f) τ)
    (hper : ∀ f : Idx, (action f).persists (owner f) τ) :
    Fairness.Assumptions.hold (Idx := Idx) τ ↔ ∀ f : Idx, (action f).strongFair τ :=
  ⟨strongFair_of_hold hsched hper, hold_of_strongFair⟩

theorem move_eq_stay_of_not_step {f : Idx} {c c' : Cfg Expr State}
    (hs : ¬ ThreadSystem.step (owner f) c c') : Fairness.Assumptions.move c c' f = .stay :=
  Fairness.Action.own_counterMove_stay_of_other hs

omit [Crash Expr State Event Val] [OwnedActions Idx Expr State] in
private theorem isSome_getElem?_of_traceStep {i : ThreadId} {ρ₁ ρ₂ : Cfg Expr State}
    {es : List Event} (hs : TraceStep i ρ₁ es ρ₂) : (ρ₁.1[i]?).isSome := by
  rcases hs with hs | ⟨-, ⟨e, he, -⟩ | ⟨e, he, -⟩⟩
  · cases hs with
    | step h _ => simp [h]
  · simp [he]
  · simp [he]

theorem grantsOnly_move (tp : ThreadPool Expr) (σ₁ σ₂ : State) (j : ThreadId) (e₂ : Expr)
    (efs : List Expr) :
    GrantsOnly (fun f : Idx => owner f = j ∧ (action f).enabled (tp, σ₁))
      (Fairness.Assumptions.move (tp, σ₁) (tp.set j e₂ ++ efs, σ₂)) := by
  intro f hf
  obtain ⟨⟨⟨_, hs⟩, hen⟩, hg⟩ := counterMove_eq_reset_iff.1 hf
  refine ⟨Decidable.byContradiction fun hj => grant_changes f _ _ hen hg ?_, hen⟩
  have hlt : owner f < tp.length := by simpa using isSome_getElem?_of_traceStep hs
  dsimp only
  rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_ne (Ne.symm hj)]

end Fairness.OwnedActions

end Lantana
