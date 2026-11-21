/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Configuration

/-! # Declared fairness assumptions

`Fairness.Assumptions Idx Expr State`, the fairness assumptions that a language instance
declares; their conjunction `hold`, their counters (`exists_counters`), the move of a step
(`move`, `move_rel`), and the declaration with no assumption.  `NeverGranted i e₁`: no step of
thread `i` from `e₁` is a granted attempt.  See `docs/fairness.md`.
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

namespace Fairness.Assumptions

variable {Idx Expr State : Type} [Fairness.Assumptions Idx Expr State]

/-- Every declared assumption holds. -/
def hold : TrProp (Cfg Expr State) := ∀ₜ f : Idx, (get f).holds

theorem hold_absolute : TrProp.Absolute (hold (Idx := Idx) (Expr := Expr) (State := State)) :=
  TrProp.absolute_forall fun _ => FairnessAssumption.holds_absolute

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

/-- The declaration with no assumption. -/
instance : Fairness.Assumptions Empty Expr State := ⟨nofun⟩

theorem hold_empty (τ : Trace (Cfg Expr State)) : hold (Idx := Empty) τ := nofun

end Fairness.Assumptions

section NeverGranted

variable {Expr State Obs Val Ectx : Type} [Language Expr State Obs Val] [EvContext Expr Ectx]
variable {Idx : Type} [Fairness.Assumptions Idx Expr State]

/-- No step of thread `i` from `e₁`, in any evaluation context and any pool, is a granted
attempt of a declared assumption. -/
def NeverGranted (i : ThreadId) (e₁ : Expr) : Prop :=
  ∀ (K : Ectx) (tp : ThreadPool Expr) (σ₁ : State) (obs : List Obs) (e₂ : Expr) (σ₂ : State)
    (efs : List Expr), Language.Context (fill (Expr := Expr) K) → tp[i]? = some (fill K e₁) →
    primStep (e₁, σ₁) obs (e₂, σ₂, efs) →
    ∀ f : Idx, Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f ≠ .reset

/-- With no declared assumption, no step is a granted attempt. -/
theorem NeverGranted.of_empty (i : ThreadId) (e₁ : Expr) :
    NeverGranted (Ectx := Ectx) (Idx := Empty) i e₁ :=
  fun _ _ _ _ _ _ _ _ _ _ f => f.elim

end NeverGranted

end Lantana
