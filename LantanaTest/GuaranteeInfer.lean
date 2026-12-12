/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for guarantee inference at an explicit rank (`GuarOfAt`, `IntoGuarAt`), where no rank
of a connective or of a temporal formula is computed: ghost and trace-visible existentials (over
`Nat`, over `Fuel : Type 2`, over the propositions of a rank, over a `Prop`), checking mode and the
inferred trace property; the until family; the guarantee at the rank found; at the closed world of
`LantanaTest.Cameras`, the rank side conditions decided by evaluation and a long separating
conjunction under two ghost existentials, as in the commitments of a main thread, checked at the
default bound of instance search; and raising the rank of an instance. -/

namespace LantanaTest.GuaranteeInfer

open Iris Iris.BI Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

section Open

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF.G]
  [TemporalGS Expr State Event GF.I GF.G]
  [StateInterp Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-- An existential over `Fuel : Type 2` whose body depends on the witness is trace-visible. -/
example (N : Namespace) (f : Fuel → Prop) :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ Rank.zero)
      iprop(∃ a : Fuel, alwaysI (Expr := Expr) (State := State) N (iprop(⌜f a⌝) : IProp GF)) =
      TrProp.exists fun a : Fuel => □ₜ ⌜f a⌝ₜ :=
  rfl

/-- An existential over the propositions of a rank is ghost when the guarantee of its body does
not depend on the witness. -/
example (N : Namespace) (s : GF.I) :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ s)
      iprop(∃ P : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N P.1) = □ₜ ⌜True⌝ₜ :=
  rfl

/-- An existential over a proposition is ghost. -/
example (s : GF.I) (φ ψ : Prop) :
    TrProp.inferredAt (Expr := Expr) (State := State)
      (PROP := IProp GF) s iprop(∃ _ : φ, ⌜ψ⌝) = ⌜ψ⌝ₜ :=
  rfl

/-- Checking mode: an existential is trace-visible against an existential target over the
same type, ghost otherwise. -/
example (N : Namespace) (f : Nat → Prop) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜f n⌝))
      ⊨ₜ[Rank.succ Rank.zero] TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ :=
  IntoGuarAt.into_guar

example (N : Namespace) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜n = n⌝))
      ⊨ₜ[Rank.succ Rank.zero] (□ₜ ⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  IntoGuarAt.into_guar

/-- A big separating conjunction over a list: the guarded family of the elements'
guarantees. -/
example (s : GF.I) (l : List Nat) (f : Nat → Prop) :
    TrProp.inferredAt (Expr := Expr) (State := State)
      (PROP := IProp GF) s iprop([∗list] x ∈ l, ⌜f x⌝) =
      ∀ₜ (k : Nat), ∀ₜ (x : Nat), (⌜l[k]? = some x⌝ₜ →ₜ ⌜f x⌝ₜ) :=
  rfl

/-- The trace property of a guarded state fact: the rank of `Q` plays no part. -/
example (s : GF.I) (φ : Prop) (Q : IProp GF) (ψ : State → ThreadPool Expr → Prop)
    [StateFact Q ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) s iprop(⌜φ⌝ → Q) =
      (⌜φ⌝ₜ →ₜ TrProp.state ψ) :=
  rfl

/-- A content of any rank packed with its guarantee at a lower rank, under a ghost existential. -/
example (r s : GF.I) [RankLe r s]
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : IProp GF, (P ⊨ₜ[r] G) ∗ P) ⊨ₜ[s] G :=
  IntoGuarAt.into_guar

/-- The until family: an until of state facts, a finally, a done until. -/
example (N : Namespace) (k : OblId) (q : Qp) (A B : IProp GF) {r r' s : GF.I} [HasRank A r]
    [HasRank B r'] [RankLe (Rank.succ (Rank.max r r')) s] (φ ψ : State → ThreadPool Expr → Prop)
    [StateFact A φ] [StateFact B ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) s
      (untilI (Expr := Expr) (State := State) N k q A B) = (TrProp.state φ Uₜ TrProp.state ψ) :=
  rfl

example (N : Namespace) (k : OblId) (q : Qp) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (ψ : State → ThreadPool Expr → Prop) [StateFact B ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ r')
      (finallyI (Expr := Expr) (State := State) N k q B) = ◇ₜ TrProp.state ψ :=
  rfl

example (k : OblId) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (G₁ : TrProp (EventCfg Expr State Event)) (ψ : State → ThreadPool Expr → Prop)
    [StateFact B ψ] :
    ⊢@{IProp GF} untilIDone (Expr := Expr) (State := State) k B ⊨ₜ[r'] (G₁ Uₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

/-- A finally checked as an until whose left formula is guaranteed by `True` at `Rank.zero`. -/
example (N : Namespace) (k : OblId) (q : Qp) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (ψ : State → ThreadPool Expr → Prop) [StateFact B ψ] :
    ⊢@{IProp GF} finallyI (Expr := Expr) (State := State) N k q B ⊨ₜ[Rank.succ r']
      (⌜True⌝ₜ Uₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

/-- An always read as the canonical property of another proposition. -/
example (N : Namespace) (P V : IProp GF) {s r : GF.I} [HasRank P s] [HasRank V r]
    (ψ : State → ThreadPool Expr → Prop) [StateFact V ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ s)
      (alwaysIAs (Expr := Expr) (State := State) N P V) = □ₜ TrProp.state ψ :=
  rfl

/-- A done until with its guarantee, inferred as a finally. -/
example (k : OblId) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (G₂ : TrProp (EventCfg Expr State Event)) :
    TrProp.inferredAt (Expr := Expr) (State := State) r'
      (untilIDoneGuar (Expr := Expr) (State := State) r' k B G₂) = ◇ₜ G₂ :=
  rfl

/-! ### The guarantee at the rank found -/

/-- `P ⊨ₜ G` is inferred at the rank found for `P`, here with an instance of a part given at that
rank. -/
example (A B : IProp GF) [HasRank A Rank.zero] [HasRank B Rank.zero]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt Rank.zero A G]
    (ψ : State → ThreadPool Expr → Prop) [StateFact B ψ] :
    ⊢ iprop(A ∗ B) ⊨ₜ (G ∧ₜ TrProp.state ψ) :=
  GuarOfAt.guar_of

end Open

/-! ## At a closed world -/

section Closed
open Cameras

variable {Idx Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] [ModelGS Idx (modelSig Idx Expr State Event).G]
  [TemporalGS Expr State Event (modelSig Idx Expr State Event).I (modelSig Idx Expr State Event).G]
  [StateInterp Expr State Event (IProp (modelSig Idx Expr State Event))]
  [Fairness.Assumptions Idx Expr State]

local notation "W" => modelSig Idx Expr State Event

variable {N N' : Namespace} {k : OblId} {q : Qp} {A A' B R : IProp (modelSig Idx Expr State Event)}
  {φ φ' ψ : State → ThreadPool Expr → Prop} {G G₁ G₂ : TrProp (EventCfg Expr State Event)}

/-- Comparisons of closed ranks, by evaluation (`RankLe.closed`). -/
example : RankLe (Rank.succ (Rank.max (2 : (W).I) 1)) (max 3 (Rank.succ 0)) := inferInstance

example : RankLe (Rank.zero : (W).I) (Rank.max 0 0) ∧ RankLe (1 + 1 : (W).I) 2 :=
  ⟨inferInstance, inferInstance⟩

example : True := by
  fail_if_success have : RankLe (3 : (W).I) (Rank.succ 1) := inferInstance
  trivial

/-- The parts are checked at the rank of the whole, with no rank of their own. -/
example [StateFact A φ] [IntoGuarAt 1 B G] :
    ⊢@{IProp W} iprop(A ∗ B) ⊨ₜ[1] (TrProp.state φ ∧ₜ G) :=
  IntoGuarAt.into_guar

/-- A disjunction. -/
example [StateFact A φ] [IntoGuarAt 1 B G] :
    ⊢@{IProp W} iprop(A ∨ B) ⊨ₜ[1] (TrProp.state φ ∨ₜ G) :=
  IntoGuarAt.into_guar

/-- Under an existential, a conjunction of a family. -/
example {X : Type} {C : X → IProp W} {H : X → TrProp (EventCfg Expr State Event)}
    [∀ x, IntoGuarAt 2 (C x) (H x)] [StateFact A φ] :
    ⊢@{IProp W} iprop(∃ x, A ∗ C x) ⊨ₜ[2] (TrProp.exists fun x => TrProp.state φ ∧ₜ H x) :=
  IntoGuarAt.into_guar

/-- Nested. -/
example [IntoGuarAt 3 R G₁] [StateFact A φ] [StateFact A' φ'] :
    ⊢@{IProp W} iprop((A ∨ A') ∗ R) ⊨ₜ[3] ((TrProp.state φ ∨ₜ TrProp.state φ') ∧ₜ G₁) :=
  IntoGuarAt.into_guar

/-- The shape of a flag, by inference: the until at `Rank.succ 0`, the always above it. -/
example [HasRank A 0] [StateFact A φ] [HasRank B 0] [StateFact B ψ] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∨ (Obl.discharged k ∗ B)) ⊨ₜ[2]
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ)) :=
  GuarOfAt.guar_of

/-- An until of contents at the ranks `1` and `2` beside a state fact of rank `3`, under an
always. -/
example [HasRank A 1] [StateFact A φ] [HasRank B 2] [StateFact B ψ] [HasRank A' 3]
    [StateFact A' φ'] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∗ A') ⊨ₜ[4]
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∧ₜ TrProp.state φ') :=
  GuarOfAt.guar_of

/-- A goal rank given by hand, above the rank found. -/
example [HasRank A 0] [StateFact A φ] [HasRank A' 1] [StateFact A' φ'] :
    ⊢ @guar Expr State Event Val W Idx _ _ _ _ _ _ _ iprop(A ∗ A') 3
      (HasRank.mono (P := iprop(A ∗ A')) RankLe.le) (TrProp.state φ ∧ₜ TrProp.state φ') :=
  IntoGuarAt.into_guar

/-- A finally of a content at rank `2`, checked as an until of any left formula of `True`. -/
example [HasRank B 2] [StateFact B ψ] :
    ⊢@{IProp W} finallyI (Expr := Expr) (State := State) N k q B ⊨ₜ[3]
      (⌜True⌝ₜ Uₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

/-- The commitments of a main thread: two finallies and six opaque resources under two ghost
existentials, checked against two finallies and `True`. -/
example (C : OblId → OblId → IProp W) (fin : IProp W) [HasRank fin 1]
    (ρ : TrProp (EventCfg Expr State Event)) [IntoGuarAt 1 fin ρ] [HasRank A 0] [StateFact A φ] :
    ⊢@{IProp W} iprop(∃ kr kc : OblId, finallyI (Expr := Expr) (State := State) N kr 1 A ∗
        finallyI (Expr := Expr) (State := State) N' kc 1 fin ∗
        (C kr kc ∗ C kc kr ∗ C kr kr ∗ C kc kc ∗ ⌜kr ≠ kc⌝ ∗ C kr kc))
      ⊨ₜ[3] (◇ₜ TrProp.state φ ∧ₜ ◇ₜ ρ ∧ₜ ⌜True⌝ₜ) :=
  IntoGuarAt.into_guar

end Closed

end LantanaTest.GuaranteeInfer

/-! ## Raising the rank of an instance (`GuarOfAt.mono_rank`, `IntoGuarAt.mono_rank`) -/

namespace LantanaTest.GuaranteeInfer

open Iris Iris.BI Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

section MonoRank
open Cameras

variable {Idx Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] [ModelGS Idx (modelSig Idx Expr State Event).G]
  [TemporalGS Expr State Event (modelSig Idx Expr State Event).I (modelSig Idx Expr State Event).G]
  [StateInterp Expr State Event (IProp (modelSig Idx Expr State Event))]
  [Fairness.Assumptions Idx Expr State]

local notation "W" => modelSig Idx Expr State Event

variable {N : Namespace} {A B : IProp (modelSig Idx Expr State Event)}
  {φ : State → ThreadPool Expr → Prop} {G : TrProp (EventCfg Expr State Event)}

/-- The instance of a definition at its own rank, found by inference, holds at a rank above. -/
example [HasRank A 0] [StateFact A φ] :
    GuarOfAt (Expr := Expr) (State := State) 3 (alwaysI (Expr := Expr) (State := State) N A)
      (□ₜ TrProp.state φ) :=
  GuarOfAt.mono_rank (r := 1) inferInstance

/-- A guarantee given at the rank `1`, raised to the rank `3` of the whole. -/
example [StateFact A φ] (h : IntoGuarAt 1 B G) :
    ⊢@{IProp W} iprop(A ∗ B) ⊨ₜ[3] (TrProp.state φ ∧ₜ G) :=
  have := h.mono_rank (s := 3)
  IntoGuarAt.into_guar

end MonoRank

end LantanaTest.GuaranteeInfer
