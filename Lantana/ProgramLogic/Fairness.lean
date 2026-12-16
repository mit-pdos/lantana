/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Configuration

/-! # Declared fairness assumptions

The fairness assumptions that a language instance declares (`Fairness.Assumptions`), under which
a stutter grants nothing, and what a step does to them: the counters it moves and whether it
grants nothing. Two conditions on the steps of a thread serve the lifting lemmas: none is a
granted attempt (`NeverGranted`), and each keeps the crashed threads (`KeepsCrashed`).
This module is `Lantana.ProgramLogic.Fairness`; the theory of fairness over traces whose notions
it instantiates is `Lantana.Temporal.Fairness`, and the two share the namespace
`Lantana.Fairness`. See `docs/fairness.md`.
-/

@[expose] public section

namespace Lantana

open Iris.ProgramLogic (Language EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (CounterMove)
open scoped TrProp

/-- The fairness assumptions that a language instance declares, indexed by `Idx`. -/
class Fairness.Assumptions (Idx : Type) (Expr State : Type) where
  /-- The assumption of an index. -/
  get : Idx → Fairness.FairnessAssumption (Cfg Expr State)
  /-- A stutter is not a granted attempt. -/
  stutter_ungranted : ∀ (f : Idx) (c : Cfg Expr State),
    ¬ ((get f).attempt c c ∧ (get f).grant c c)

namespace Fairness.Assumptions

variable {Idx Expr State : Type} [Fairness.Assumptions Idx Expr State]

/-- Every declared assumption holds. -/
def hold : TrProp (Cfg Expr State) := ∀ₜ f : Idx, (get f).holds

theorem hold_absolute : TrProp.Absolute (hold (Idx := Idx) (Expr := Expr) (State := State)) :=
  TrProp.absolute_forall fun _ => FairnessAssumption.holds_absolute

/-- `δ` are counters of the declared assumptions. -/
def counters (δ : Idx → Nat → Nat) : TrProp (Cfg Expr State) := ∀ₜ f, (get f).isCounter (δ f)

theorem exists_counters {τ : Trace (Cfg Expr State)} (h : hold (Idx := Idx) τ) :
    ∃ δ : Idx → Nat → Nat, ∀ f, (get f).isCounter (δ f) τ :=
  ⟨fun f => Classical.choose (FairnessAssumption.counter_of_holds (h f)),
    fun f => Classical.choose_spec (FairnessAssumption.counter_of_holds (h f))⟩

/-- The move of every declared assumption at the step from `c` to `c'`. -/
noncomputable def move (c c' : Cfg Expr State) : Idx → CounterMove :=
  fun f => (get f).counterMove c c'

/-- Along a run with counters, the moves of each step relate the counters before and after. -/
theorem move_rel {τ : Trace (Cfg Expr State)} {δ : Idx → Nat → Nat}
    (hδ : ∀ f, (get f).isCounter (δ f) τ) {m : Nat} (hm : τ.pos ≤ m) :
    ∀ f, (move (τ.seq m) (τ.seq (m + 1)) f).Rel (δ f m) (δ f (m + 1)) :=
  fun f => (hδ f).counterMove_rel hm

/-- The step from `c` to `c'` is a granted attempt of no declared assumption. -/
def Ungranted (c c' : Cfg Expr State) : Prop :=
  FairnessAssumption.GrantsOnly (fun (_ : Idx) => False) (move c c')

theorem ungranted_stutter (c : Cfg Expr State) : Ungranted (Idx := Idx) c c :=
  fun f h => stutter_ungranted f c (FairnessAssumption.counterMove_eq_reset_iff.1 h)

/-- Along a run with counters, a step that grants nothing does not raise the counters. -/
theorem counter_le_of_ungranted {τ : Trace (Cfg Expr State)} {δ : Idx → Nat → Nat}
    (hδ : ∀ f, (get f).isCounter (δ f) τ) {m : Nat} (hm : τ.pos ≤ m)
    (hu : Ungranted (Idx := Idx) (τ.seq m) (τ.seq (m + 1))) (f : Idx) :
    δ f (m + 1) ≤ δ f m := by
  have h := move_rel hδ hm f
  cases hmv : move (τ.seq m) (τ.seq (m + 1)) f with
  | reset => exact absurd hmv (hu f)
  | drop => rw [hmv] at h; exact Nat.le_of_lt h
  | stay => rw [hmv] at h; exact h

theorem hold_empty [Fairness.Assumptions Empty Expr State] (τ : Trace (Cfg Expr State)) :
    hold (Idx := Empty) τ := nofun

end Fairness.Assumptions

section NeverGranted

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
variable {Idx : Type} [Fairness.Assumptions Idx Expr State]

/-- No step of thread `i` from `e₁`, in any evaluation context and any pool, is a granted
attempt of a declared assumption. -/
def NeverGranted (i : ThreadId) (e₁ : Expr) : Prop :=
  ∀ (K : Ectx) (tp : ThreadPool Expr) (σ₁ : State) (es : List Event) (e₂ : Expr) (σ₂ : State)
    (efs : List Expr), Language.Context (fill (Expr := Expr) K) → tp[i]? = some (fill K e₁) →
    primStep (e₁, σ₁) es (e₂, σ₂, efs) →
    Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)

/-- With no declared assumption, no step is a granted attempt. -/
theorem NeverGranted.of_empty [Fairness.Assumptions Empty Expr State] (i : ThreadId) (e₁ : Expr) :
    NeverGranted (Ectx := Ectx) (Idx := Empty) i e₁ :=
  fun _ _ _ _ _ _ _ _ _ _ f => f.elim

variable [Crash Expr State Event Val]

/-- Every step of thread `i` from `e₁`, in any evaluation context and any pool, keeps the
statuses: the same threads are crashed before and after. -/
def KeepsCrashed (i : ThreadId) (e₁ : Expr) : Prop :=
  ∀ (K : Ectx) (tp : ThreadPool Expr) (σ₁ : State) (es : List Event) (e₂ : Expr) (σ₂ : State)
    (efs : List Expr), Language.Context (fill (Expr := Expr) K) → tp[i]? = some (fill K e₁) →
    primStep (e₁, σ₁) es (e₂, σ₂, efs) →
    Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) = Cfg.Crashed (tp, σ₁)

/-- In a language that never crashes, every step keeps the statuses. -/
theorem KeepsCrashed.of_never (hnc : ∀ (e : Expr) (σ : State), ¬ Crash.crashed e σ)
    (i : ThreadId) (e₁ : Expr) : KeepsCrashed (Ectx := Ectx) i e₁ :=
  fun _ _ _ _ _ _ _ _ _ _ => Cfg.crashed_eq_of_never hnc _ _

end NeverGranted

end Lantana
