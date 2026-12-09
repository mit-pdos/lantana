/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for guarantee inference: ghost and trace-visible existentials (over `Nat`, over
`Fuel : Type 2`, over the propositions of a rank, over a `Prop`), checking mode and the inferred
trace property; and the rank side conditions at the closed world of `LantanaTest.Cameras`,
decided by evaluation, on the shapes of `LantanaTest.TraceCore` (E1) and of a flag with ranks
`0`–`3`. -/

namespace LantanaTest.GuaranteeInfer

open Iris Iris.BI Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

section Open

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [InvDomain GF]
  [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [StateInterpRank Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-- An existential over `Fuel : Type 2` whose body depends on the witness is trace-visible. -/
example (N : Namespace) (f : Fuel → Prop) :
    TrProp.inferred (Expr := Expr) (State := State)
      iprop(∃ a : Fuel, alwaysI (Expr := Expr) (State := State) N (iprop(⌜f a⌝) : IProp GF)) =
      TrProp.exists fun a : Fuel => □ₜ ⌜f a⌝ₜ :=
  rfl

/-- An existential over the propositions of a rank is ghost when the guarantee of its body does
not depend on the witness. -/
example (N : Namespace) (s : GF.I) :
    TrProp.inferred (Expr := Expr) (State := State)
      iprop(∃ P : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N P.1) = □ₜ ⌜True⌝ₜ :=
  rfl

/-- An existential over a proposition is ghost. -/
example (φ ψ : Prop) :
    TrProp.inferred (Expr := Expr) (State := State) (GF := GF) iprop(∃ _ : φ, ⌜ψ⌝) = ⌜ψ⌝ₜ :=
  rfl

/-- Checking mode: an existential is trace-visible against an existential target over the
same type, ghost otherwise. -/
example (N : Namespace) (f : Nat → Prop) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜f n⌝)) ⊨ₜ
      TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ :=
  IntoGuar.into_guar

example (N : Namespace) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜n = n⌝)) ⊨ₜ
      (□ₜ ⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  IntoGuar.into_guar

/-- A big separating conjunction over a list: the guarded family of the elements'
guarantees. -/
example (l : List Nat) (f : Nat → Prop) :
    TrProp.inferred (Expr := Expr) (State := State) (GF := GF) iprop([∗list] x ∈ l, ⌜f x⌝) =
      ∀ₜ (k : Nat), ∀ₜ (x : Nat), (⌜l[k]? = some x⌝ₜ →ₜ ⌜f x⌝ₜ) :=
  rfl

/-- The trace property of a guarded state fact. -/
example (φ : Prop) (Q : IProp GF) {r : GF.I} [HasRank Q r] (ψ : State → ThreadPool Expr → Prop)
    [StateFact Q ψ] :
    TrProp.inferred (Expr := Expr) (State := State) iprop(⌜φ⌝ → Q) = (⌜φ⌝ₜ →ₜ TrProp.state ψ) :=
  rfl

end Open

/-! ## Rank side conditions at a closed world -/

section Closed
open Cameras

variable {Idx Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] [ModelGS Idx (modelSig Idx Expr State Event)]
  [TemporalGS Expr State Event (modelSig Idx Expr State Event)]
  [StateInterp Expr State Event (modelSig Idx Expr State Event)]
  [StateInterpRank Expr State Event (modelSig Idx Expr State Event)]
  [Fairness.Assumptions Idx Expr State] [InvDomain (modelSig Idx Expr State Event)]
  [FullDomain (modelSig Idx Expr State Event)]

local notation "W" => modelSig Idx Expr State Event

variable {N N' : Namespace} {k : OblId} {q : Qp} {A A' B R : IProp (modelSig Idx Expr State Event)}
  {φ φ' ψ : State → ThreadPool Expr → Prop} {G G₁ G₂ : TrProp (EventCfg Expr State Event)}

/-- Comparisons of closed ranks, by evaluation. -/
example : RankLe (Rank.succ (Rank.max (2 : (W).I) 1)) (max 3 (Rank.succ 0)) := inferInstance

example : RankLe (Rank.zero : (W).I) (Rank.max 0 0) ∧ RankLe (1 + 1 : (W).I) 2 :=
  ⟨inferInstance, inferInstance⟩

example : True := by
  fail_if_success have : RankLe (3 : (W).I) (Rank.succ 1) := inferInstance
  trivial

/-- Ranks `0` and `1`: the conjunction is at `max 0 1`. -/
example [HasRank A 0] [StateFact A φ] [HasRank B 1] [IntoGuar B G] :
    ⊢@{IProp W} iprop(A ∗ B) ⊨ₜ (TrProp.state φ ∧ₜ G) :=
  IntoGuar.into_guar

/-- A disjunction. -/
example [HasRank A 0] [StateFact A φ] [HasRank B 1] [IntoGuar B G] :
    ⊢@{IProp W} iprop(A ∨ B) ⊨ₜ (TrProp.state φ ∨ₜ G) :=
  IntoGuar.into_guar

/-- Under an existential, a conjunction of a family. -/
example {X : Type} {C : X → IProp W} [∀ x, HasRank (C x) 2]
    {H : X → TrProp (EventCfg Expr State Event)} [∀ x, IntoGuar (C x) (H x)]
    [HasRank A 0] [StateFact A φ] :
    ⊢@{IProp W} iprop(∃ x, A ∗ C x) ⊨ₜ (TrProp.exists fun x => TrProp.state φ ∧ₜ H x) :=
  IntoGuar.into_guar

/-- Nested, at the ranks `0`, `1` and `3`. -/
example [HasRank R 3] [IntoGuar R G₁] [HasRank A 0] [StateFact A φ] [HasRank A' 1]
    [StateFact A' φ'] :
    ⊢@{IProp W} iprop((A ∨ A') ∗ R) ⊨ₜ ((TrProp.state φ ∨ₜ TrProp.state φ') ∧ₜ G₁) :=
  IntoGuar.into_guar

/-- A goal rank given by hand, above the rank found. -/
example [HasRank A 0] [StateFact A φ] [HasRank A' 1] [StateFact A' φ'] :
    ⊢ @guar Expr State Event Val W Idx _ _ _ _ _ _ _ _ iprop(A ∗ A') 3
      (HasRank.mono (P := iprop(A ∗ A')) RankLe.le) (TrProp.state φ ∧ₜ TrProp.state φ') :=
  IntoGuar.into_guar

/-- The shape of a flag, by inference: the until at `Rank.succ 0`, the always above it. -/
example [HasRank A 0] [StateFact A φ] [HasRank B 0] [StateFact B ψ] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∨ (Obl.discharged k ∗ B)) ⊨ₜ
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ)) :=
  GuarOf.guar_of

/-- An until of contents at the ranks `1` and `2` beside a state fact of rank `3`, under an
always. -/
example [HasRank A 1] [StateFact A φ] [HasRank B 2] [StateFact B ψ] [HasRank A' 3]
    [StateFact A' φ'] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∗ A') ⊨ₜ
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∧ₜ TrProp.state φ') :=
  GuarOf.guar_of

/-- A finally of a content at rank `2`, checked as an until of any left formula of `True`. -/
example [HasRank B 2] [StateFact B ψ] :
    ⊢@{IProp W} finallyI (Expr := Expr) (State := State) N k q B ⊨ₜ
      (⌜True⌝ₜ Uₜ TrProp.state ψ) :=
  IntoGuar.into_guar

end Closed

end LantanaTest.GuaranteeInfer
