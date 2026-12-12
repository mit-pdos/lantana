/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRules
public import Lantana.Trace.TemporalFormulaRun

/-! # Inferring guarantees

`GuarOfAt s P G` (inference, `G` an output) and `IntoGuarAt s P G` (checking against a target)
prove `P ⊨ₜ[s] G` from the shape of `P`. The instances for the connectives pass the level `s` to
the parts unchanged and have no level argument. Existentials are ghost or trace-visible
(`SimplExistsAt`); `TrProp.inferredAt s P` is the property inferred for `P` at `s`. The instances
for the temporal formulas, which compare the rank of their content with `s`, and the examples are
in `Lantana.Trace.Ranks.GuaranteeInfer`. -/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

universe u

variable {Expr State Event Val : Type} {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [DecGS PROP K] [ModelGS Idx GS]
  [TemporalGS Expr State Event Lv GS] [StateInterp Expr State Event PROP]
  [Fairness.Assumptions Idx Expr State]

/-! ## The classes -/

/-- The trace property inferred from the shape of `P`, at the level `s`. -/
class GuarOfAt (s : Lv) (P : PROP) (G : outParam (TrProp (EventCfg Expr State Event))) :
    Prop where
  guar_of : ⊢ P ⊨ₜ[s] G

/-- `P` guarantees the given `G` at the level `s`. -/
class IntoGuarAt (s : Lv) (P : PROP) (G : TrProp (EventCfg Expr State Event)) : Prop where
  into_guar : ⊢ P ⊨ₜ[s] G

instance (priority := low) intoGuarAt_of_guarOfAt (s : Lv) (P : PROP)
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G] : IntoGuarAt s P G :=
  ⟨GuarOfAt.guar_of⟩

instance (priority := low) guarOfAt_default (s : Lv) (P : PROP) :
    GuarOfAt s P (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guarAt_true⟩

/-! ## Existentials -/

section Exist

/-- How an existential over a family of guarantees is guaranteed, when inferring. -/
class SimplExistsAt {X : Sort u} (G : X → TrProp (EventCfg Expr State Event))
    (G' : outParam (TrProp (EventCfg Expr State Event))) : Prop where
  simpl_exists {s : Lv} (P : X → PROP) : (∀ x, P x ⊨ₜ[s] G x) ⊢ iprop(∃ x, P x) ⊨ₜ[s] G'

/-- The guarantee of the body does not depend on the witness: a ghost existential. -/
instance (priority := high) simplExistsAt_ghost [BIPersistentlyForall PROP] {X : Sort u}
    (G : TrProp (EventCfg Expr State Event)) :
    SimplExistsAt (Lv := Lv) (PROP := PROP) (Idx := Idx) (fun _ : X => G) G :=
  ⟨fun P => guarAt_exists_ghost P⟩

/-- It does, over a type: a trace-visible existential. -/
instance simplExistsAt_visible [BIPersistentlyForall PROP] {X : Type u}
    (G : X → TrProp (EventCfg Expr State Event)) :
    SimplExistsAt (Lv := Lv) (PROP := PROP) (Idx := Idx) G (TrProp.exists G) :=
  ⟨fun P => guarAt_exists P G⟩

/-- Total, so that inference never backtracks into the body. -/
instance (priority := low) simplExistsAt_true {X : Sort u}
    (G : X → TrProp (EventCfg Expr State Event)) :
    SimplExistsAt (Lv := Lv) (PROP := PROP) (Idx := Idx) G ⌜True⌝ₜ :=
  ⟨fun _ => affine.trans guarAt_true⟩

variable {s : Lv}

/-- Inference: the body's guarantee for a generic witness, collapsed by `SimplExistsAt`. -/
instance guarOfAt_exists {X : Sort u} (P : X → PROP)
    (Gx : X → TrProp (EventCfg Expr State Event)) (G : TrProp (EventCfg Expr State Event))
    [h : ∀ x, GuarOfAt s (P x) (Gx x)] [SimplExistsAt (Lv := Lv) (PROP := PROP) (Idx := Idx) Gx G] :
    GuarOfAt s iprop(∃ x, P x) G :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (SimplExistsAt.simpl_exists P)⟩

/-- Checking against an existential over the same type: trace-visible. -/
instance intoGuarAt_exists_visible [BIPersistentlyForall PROP] {X : Type u} (P : X → PROP)
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt s (P x) (G x)] :
    IntoGuarAt s iprop(∃ x, P x) (TrProp.exists G) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_exists P G)⟩

/-- Checking against any other target: ghost. -/
instance (priority := mid) intoGuarAt_exists_ghost [BIPersistentlyForall PROP] {X : Sort u}
    (P : X → PROP)
    (G : TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt s (P x) G] :
    IntoGuarAt s iprop(∃ x, P x) G :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_exists_ghost P)⟩

end Exist

/-! ## Inference: the connectives and the temporal formulas -/

section Infer
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : PROP} {r r' s : Lv}

instance guarOfAt_pure (φ : Prop) :
    GuarOfAt s (iprop(⌜φ⌝) : PROP) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guarAt_pure φ⟩

instance guarOfAt_stateFact (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    GuarOfAt s P (TrProp.state φ) :=
  ⟨guarAt_stateFact P φ⟩

instance guarOfAt_stateEventsFact (φ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFact P φ] : GuarOfAt s P (TrProp.stateEvents φ) :=
  ⟨guarAt_stateEventsFact P φ⟩

instance guarOfAt_sep (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G₁]
    [GuarOfAt s Q G₂] : GuarOfAt s iprop(P ∗ Q) (G₁ ∧ₜ G₂) :=
  ⟨(GuarOfAt.guar_of (P := Q)).trans
    (wand_entails ((GuarOfAt.guar_of (P := P)).trans guarAt_sep))⟩

instance guarOfAt_and (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G₁]
    [GuarOfAt s Q G₂] : GuarOfAt s iprop(P ∧ Q) (G₁ ∧ₜ G₂) :=
  ⟨(GuarOfAt.guar_of (P := Q)).trans
    (wand_entails ((GuarOfAt.guar_of (P := P)).trans guarAt_and))⟩

instance guarOfAt_or (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G₁]
    [GuarOfAt s Q G₂] : GuarOfAt s iprop(P ∨ Q) (G₁ ∨ₜ G₂) :=
  ⟨(GuarOfAt.guar_of (P := Q)).trans
    (wand_entails ((GuarOfAt.guar_of (P := P)).trans guarAt_or))⟩

instance guarOfAt_imp (φ : Prop) (G : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G] :
    GuarOfAt s iprop(⌜φ⌝ → P) (⌜φ⌝ₜ →ₜ G) :=
  ⟨GuarOfAt.guar_of.trans (guarAt_imp φ)⟩

instance guarOfAt_forall [BIPersistentlyForall PROP] {X : Type u} (P : X → PROP)
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOfAt s (P x) (G x)] :
    GuarOfAt s iprop(∀ x, P x) (TrProp.forall G) :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (guarAt_forall P G)⟩

instance guarOfAt_persistently (G : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G] :
    GuarOfAt s iprop(□ P) G :=
  ⟨GuarOfAt.guar_of.trans guarAt_persistently⟩

instance guarOfAt_bigSepL [BIPersistentlyForall PROP] {A : Type _} (l : List A) (Φ : Nat → A → PROP)
    (G : Nat → A → TrProp (EventCfg Expr State Event)) [h : ∀ k x, GuarOfAt s (Φ k x) (G k x)] :
    GuarOfAt s iprop([∗list] k ↦ x ∈ l, Φ k x) (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans (guarAt_bigSepL l Φ G)⟩

instance guarOfAt_bigSepM [BIPersistentlyForall PROP] {K V : Type _} {M : Type _ → Type _}
    [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → PROP) (G : K → V → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, GuarOfAt s (Φ k x) (G k x)] :
    GuarOfAt s iprop([∗map] k ↦ x ∈ m, Φ k x) (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans (guarAt_bigSepM m Φ G)⟩

instance guarOfAt_bigSepS [BIPersistentlyForall PROP] {S A : Type _} [LawfulFiniteSet S A] (X : S)
    (Φ : A → PROP)
    (G : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOfAt s (Φ x) (G x)] :
    GuarOfAt s iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x)) :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (guarAt_bigSepS X Φ G)⟩

end Infer

/-! ## Checking against a target

The instances follow the shape of the target; the fallback is inference
(`intoGuarAt_of_guarOfAt`). -/

section Check
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : PROP} {r r' s : Lv}

/-- The canonical trace property at the same rank is always guaranteed. -/
instance intoGuarAt_canonAt [BIPersistentlyForall PROP] :
    IntoGuarAt s P (TrProp.canonAt (Expr := Expr) (State := State) s P) :=
  ⟨guarAt_canon s P⟩

instance intoGuarAt_pure (φ : Prop) :
    IntoGuarAt s (iprop(⌜φ⌝) : PROP) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guarAt_pure φ⟩

instance intoGuarAt_sep (G₁ G₂ : TrProp (EventCfg Expr State Event)) [IntoGuarAt s P G₁]
    [IntoGuarAt s Q G₂] : IntoGuarAt s iprop(P ∗ Q) (G₁ ∧ₜ G₂) :=
  ⟨(IntoGuarAt.into_guar (P := Q)).trans
    (wand_entails ((IntoGuarAt.into_guar (P := P)).trans guarAt_sep))⟩

instance intoGuarAt_and (G₁ G₂ : TrProp (EventCfg Expr State Event)) [IntoGuarAt s P G₁]
    [IntoGuarAt s Q G₂] : IntoGuarAt s iprop(P ∧ Q) (G₁ ∧ₜ G₂) :=
  ⟨(IntoGuarAt.into_guar (P := Q)).trans
    (wand_entails ((IntoGuarAt.into_guar (P := P)).trans guarAt_and))⟩

instance intoGuarAt_or (G₁ G₂ : TrProp (EventCfg Expr State Event)) [IntoGuarAt s P G₁]
    [IntoGuarAt s Q G₂] : IntoGuarAt s iprop(P ∨ Q) (G₁ ∨ₜ G₂) :=
  ⟨(IntoGuarAt.into_guar (P := Q)).trans
    (wand_entails ((IntoGuarAt.into_guar (P := P)).trans guarAt_or))⟩

instance intoGuarAt_imp (φ : Prop) (G : TrProp (EventCfg Expr State Event)) [IntoGuarAt s P G] :
    IntoGuarAt s iprop(⌜φ⌝ → P) (⌜φ⌝ₜ →ₜ G) :=
  ⟨IntoGuarAt.into_guar.trans (guarAt_imp φ)⟩

instance intoGuarAt_forall [BIPersistentlyForall PROP] {X : Type u} (P : X → PROP)
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt s (P x) (G x)] :
    IntoGuarAt s iprop(∀ x, P x) (TrProp.forall G) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_forall P G)⟩

instance intoGuarAt_persistently (G : TrProp (EventCfg Expr State Event)) [IntoGuarAt s P G] :
    IntoGuarAt s iprop(□ P) G :=
  ⟨IntoGuarAt.into_guar.trans guarAt_persistently⟩

/-- A finally target, as the until of `⌜True⌝ₜ` (`◇ₜ` is not unfolded by instance search). -/
instance intoGuarAt_eventually (G : TrProp (EventCfg Expr State Event))
    [IntoGuarAt s P (⌜True⌝ₜ Uₜ G)] : IntoGuarAt s P (◇ₜ G) :=
  ⟨IntoGuarAt.into_guar (G := ⌜True⌝ₜ Uₜ G)⟩

/-- A state fact guarantees its state atom. -/
instance intoGuarAt_stateFact (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    IntoGuarAt s P (TrProp.state φ) :=
  ⟨guarAt_stateFact P φ⟩

/-- A fact about the state and the events so far guarantees its atom. -/
instance intoGuarAt_stateEventsFact (φ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFact P φ] : IntoGuarAt s P (TrProp.stateEvents φ) :=
  ⟨guarAt_stateEventsFact P φ⟩

instance intoGuarAt_bigSepL [BIPersistentlyForall PROP] {A : Type _} (l : List A)
    (Φ : Nat → A → PROP)
    (G : Nat → A → TrProp (EventCfg Expr State Event)) [h : ∀ k x, IntoGuarAt s (Φ k x) (G k x)] :
    IntoGuarAt s iprop([∗list] k ↦ x ∈ l, Φ k x) (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guarAt_bigSepL l Φ G)⟩

instance intoGuarAt_bigSepM [BIPersistentlyForall PROP] {K V : Type _} {M : Type _ → Type _}
    [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → PROP) (G : K → V → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, IntoGuarAt s (Φ k x) (G k x)] :
    IntoGuarAt s iprop([∗map] k ↦ x ∈ m, Φ k x) (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guarAt_bigSepM m Φ G)⟩

instance intoGuarAt_bigSepS [BIPersistentlyForall PROP] {S A : Type _} [LawfulFiniteSet S A]
    (X : S) (Φ : A → PROP)
    (G : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt s (Φ x) (G x)] :
    IntoGuarAt s iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x)) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_bigSepS X Φ G)⟩

end Check

/-! ## Reading the inferred property -/

section Read

/-- The trace property inferred for `P` at `s`: it reduces to a closed term, which no longer
mentions the instance of `GuarOfAt`. -/
abbrev TrProp.inferredAt (s : Lv) (P : PROP) {G : TrProp (EventCfg Expr State Event)}
    [GuarOfAt s P G] : TrProp (EventCfg Expr State Event) :=
  G

theorem guarAt_inferred (s : Lv) (P : PROP) {G : TrProp (EventCfg Expr State Event)}
    [GuarOfAt s P G] : ⊢ P ⊨ₜ[s] TrProp.inferredAt s P (G := G) :=
  GuarOfAt.guar_of

end Read

end Lantana
