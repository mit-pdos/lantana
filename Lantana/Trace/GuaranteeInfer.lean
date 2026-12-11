/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRules
public import Lantana.Trace.TemporalFormulaRun
public import Lantana.BaseLogic.ClosedWorld

/-! # Inferring guarantees

`GuarOfAt s P G` (inference, `G` an output) and `IntoGuarAt s P G` (checking against a target)
prove `P ⊨ₜ[s] G` from the shape of `P`. The instances for the connectives pass the rank `s` to
the parts unchanged and have no rank argument; only the temporal formulas compare a rank, that of
their content with `s` (`RankLe`), which closed worlds decide by evaluation (`RankLe.closed`).
Existentials are ghost or trace-visible (`SimplExistsAt`); `TrProp.inferredAt s P` is the property
inferred for `P` at `s`. Examples close the file. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

universe u

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-! ## The classes -/

/-- The trace property inferred from the shape of `P`, at the rank `s`. -/
class GuarOfAt (s : GF.I) (P : IProp GF) (G : outParam (TrProp (EventCfg Expr State Event))) :
    Prop where
  guar_of : ⊢ P ⊨ₜ[s] G

/-- `P` guarantees the given `G` at the rank `s`. -/
class IntoGuarAt (s : GF.I) (P : IProp GF) (G : TrProp (EventCfg Expr State Event)) : Prop where
  into_guar : ⊢ P ⊨ₜ[s] G

instance (priority := low) intoGuarAt_of_guarOfAt (s : GF.I) (P : IProp GF)
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G] : IntoGuarAt s P G :=
  ⟨GuarOfAt.guar_of⟩

instance (priority := low) guarOfAt_default (s : GF.I) (P : IProp GF) :
    GuarOfAt s P (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guarAt_true⟩

/-- An instance at the rank `r` holds at every rank above `r`: the instance of a definition at the
ranks above its own, from the instance at its own rank found by unfolding it. -/
theorem GuarOfAt.mono_rank {r s : GF.I} {P : IProp GF} {G : TrProp (EventCfg Expr State Event)}
    [hr : RankLe r s] (h : GuarOfAt r P G) : GuarOfAt s P G :=
  ⟨h.guar_of.trans (guarAt_mono_rank hr.le)⟩

theorem IntoGuarAt.mono_rank {r s : GF.I} {P : IProp GF} {G : TrProp (EventCfg Expr State Event)}
    [hr : RankLe r s] (h : IntoGuarAt r P G) : IntoGuarAt s P G :=
  ⟨h.into_guar.trans (guarAt_mono_rank hr.le)⟩

/-! ## Existentials -/

section Exist

/-- How an existential over a family of guarantees is guaranteed, when inferring. -/
class SimplExistsAt {X : Sort u} (G : X → TrProp (EventCfg Expr State Event))
    (G' : outParam (TrProp (EventCfg Expr State Event))) : Prop where
  simpl_exists {s : GF.I} (P : X → IProp GF) : (∀ x, P x ⊨ₜ[s] G x) ⊢ iprop(∃ x, P x) ⊨ₜ[s] G'

/-- The guarantee of the body does not depend on the witness: a ghost existential. -/
instance (priority := high) simplExistsAt_ghost {X : Sort u}
    (G : TrProp (EventCfg Expr State Event)) :
    SimplExistsAt (GF := GF) (Idx := Idx) (fun _ : X => G) G :=
  ⟨fun P => guarAt_exists_ghost P⟩

/-- It does, over a type: a trace-visible existential. -/
instance simplExistsAt_visible {X : Type u} (G : X → TrProp (EventCfg Expr State Event)) :
    SimplExistsAt (GF := GF) (Idx := Idx) G (TrProp.exists G) :=
  ⟨fun P => guarAt_exists P G⟩

/-- Total, so that inference never backtracks into the body. -/
instance (priority := low) simplExistsAt_true {X : Sort u}
    (G : X → TrProp (EventCfg Expr State Event)) :
    SimplExistsAt (GF := GF) (Idx := Idx) G ⌜True⌝ₜ :=
  ⟨fun _ => affine.trans guarAt_true⟩

variable {s : GF.I}

/-- Inference: the body's guarantee for a generic witness, collapsed by `SimplExistsAt`. -/
instance guarOfAt_exists {X : Sort u} (P : X → IProp GF)
    (Gx : X → TrProp (EventCfg Expr State Event)) (G : TrProp (EventCfg Expr State Event))
    [h : ∀ x, GuarOfAt s (P x) (Gx x)] [SimplExistsAt (GF := GF) (Idx := Idx) Gx G] :
    GuarOfAt s iprop(∃ x, P x) G :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (SimplExistsAt.simpl_exists P)⟩

/-- Checking against an existential over the same type: trace-visible. -/
instance intoGuarAt_exists_visible {X : Type u} (P : X → IProp GF)
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt s (P x) (G x)] :
    IntoGuarAt s iprop(∃ x, P x) (TrProp.exists G) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_exists P G)⟩

/-- Checking against any other target: ghost. -/
instance (priority := mid) intoGuarAt_exists_ghost {X : Sort u} (P : X → IProp GF)
    (G : TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt s (P x) G] :
    IntoGuarAt s iprop(∃ x, P x) G :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_exists_ghost P)⟩

end Exist

/-! ## Inference: the connectives and the temporal formulas -/

section Infer
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s : GF.I}

instance guarOfAt_pure (φ : Prop) :
    GuarOfAt s (iprop(⌜φ⌝) : IProp GF) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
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

instance guarOfAt_forall {X : Type u} (P : X → IProp GF)
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOfAt s (P x) (G x)] :
    GuarOfAt s iprop(∀ x, P x) (TrProp.forall G) :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (guarAt_forall P G)⟩

instance guarOfAt_persistently (G : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G] :
    GuarOfAt s iprop(□ P) G :=
  ⟨GuarOfAt.guar_of.trans guarAt_persistently⟩

/-- A leaf that reads a registered entry: the rank `r` of its content is below `s`. -/
instance guarOfAt_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] :
    GuarOfAt s (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guarAt_alwaysIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance guarOfAt_alwaysIAs (V : IProp GF) [HasRank P r] [HasRank V r']
    [hr : RankLe (Rank.succ r) s] (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r' V G] :
    GuarOfAt s (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guarAt_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of⟩

instance guarOfAt_alwaysI [HasRank P r] [hr : RankLe (Rank.succ r) s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r P G] :
    GuarOfAt s (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guarAt_alwaysI_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of⟩

instance guarOfAt_untilIGuar (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] [hr : RankLe (Rank.succ (Rank.max r r')) s] :
    GuarOfAt s (untilIGuar (Expr := Expr) (State := State) N k q P Q G₁ G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance guarOfAt_untilI [HasRank P r] [HasRank Q r'] [hr : RankLe (Rank.succ (Rank.max r r')) s]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt r P G₁] [GuarOfAt r' Q G₂] :
    GuarOfAt s (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilI_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of GuarOfAt.guar_of⟩

/-- A finally is inferred as such (`finallyI` is not unfolded by instance search). -/
instance guarOfAt_finallyI [HasRank Q r'] [hr : RankLe (Rank.succ r') s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r' Q G] :
    GuarOfAt s (finallyI (Expr := Expr) (State := State) N k q Q) (◇ₜ G) :=
  ⟨guarAt_finallyI_valid (Rank.succ_le_iff.mp hr.le) guarAt_true GuarOfAt.guar_of⟩

/-- A done until has no left formula: it is inferred as a finally. -/
instance guarOfAt_untilIDoneGuar (G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe r' s] :
    GuarOfAt s (untilIDoneGuar (Expr := Expr) (State := State) k Q G₂) (◇ₜ G₂) :=
  ⟨guarAt_untilIDoneGuar hr.le ⌜True⌝ₜ⟩

instance guarOfAt_untilIDone [HasRank Q r'] [hr : RankLe r' s]
    (G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt r' Q G₂] :
    GuarOfAt s (untilIDone (Expr := Expr) (State := State) k Q) (◇ₜ G₂) :=
  ⟨guarAt_untilIDone_valid hr.le ⌜True⌝ₜ GuarOfAt.guar_of⟩

instance guarOfAt_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → IProp GF)
    (G : Nat → A → TrProp (EventCfg Expr State Event)) [h : ∀ k x, GuarOfAt s (Φ k x) (G k x)] :
    GuarOfAt s iprop([∗list] k ↦ x ∈ l, Φ k x) (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans (guarAt_bigSepL l Φ G)⟩

instance guarOfAt_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → IProp GF) (G : K → V → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, GuarOfAt s (Φ k x) (G k x)] :
    GuarOfAt s iprop([∗map] k ↦ x ∈ m, Φ k x) (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans (guarAt_bigSepM m Φ G)⟩

instance guarOfAt_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → IProp GF)
    (G : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOfAt s (Φ x) (G x)] :
    GuarOfAt s iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x)) :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (guarAt_bigSepS X Φ G)⟩

end Infer

/-! ## Checking against a target

The instances follow the shape of the target; the fallback is inference
(`intoGuarAt_of_guarOfAt`). -/

section Check
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s : GF.I}

/-- The canonical trace property at the same rank is always guaranteed. -/
instance intoGuarAt_canonAt :
    IntoGuarAt s P (TrProp.canonAt (Expr := Expr) (State := State) s P) :=
  ⟨guarAt_canon s P⟩

/-- The canonical trace property at the rank `r` found for `P`, at every rank above it. -/
instance intoGuarAt_canon [HasRank P r] [hr : RankLe r s] :
    IntoGuarAt s P (TrProp.canon (Expr := Expr) (State := State) P) :=
  ⟨(guarAt_canon r P).trans (guarAt_mono_rank hr.le)⟩

instance intoGuarAt_pure (φ : Prop) :
    IntoGuarAt s (iprop(⌜φ⌝) : IProp GF) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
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

instance intoGuarAt_forall {X : Type u} (P : X → IProp GF)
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

instance intoGuarAt_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] :
    IntoGuarAt s (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guarAt_alwaysIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuarAt_alwaysIAs (V : IProp GF) (G : TrProp (EventCfg Expr State Event))
    [HasRank P r] [HasRank V r'] [hr : RankLe (Rank.succ r) s] [IntoGuarAt r' V G] :
    IntoGuarAt s (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guarAt_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar⟩

instance intoGuarAt_alwaysI (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] [IntoGuarAt r P G] :
    IntoGuarAt s (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guarAt_alwaysI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar⟩

instance intoGuarAt_untilIGuar (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] [hr : RankLe (Rank.succ (Rank.max r r')) s] :
    IntoGuarAt s (untilIGuar (Expr := Expr) (State := State) N k q P Q G₁ G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuarAt_untilI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] [hr : RankLe (Rank.succ (Rank.max r r')) s] [IntoGuarAt r P G₁]
    [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar IntoGuarAt.into_guar⟩

instance intoGuarAt_finallyI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe (Rank.succ r') s] [IntoGuarAt Rank.zero (iprop(True) : IProp GF) G₁]
    [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (finallyI (Expr := Expr) (State := State) N k q Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_finallyI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar IntoGuarAt.into_guar⟩

/-- A done until, against an until with any left formula. -/
instance intoGuarAt_untilIDoneGuar (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe r' s] :
    IntoGuarAt s (untilIDoneGuar (Expr := Expr) (State := State) k Q G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIDoneGuar hr.le G₁⟩

instance intoGuarAt_untilIDone (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe r' s] [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (untilIDone (Expr := Expr) (State := State) k Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIDone_valid hr.le G₁ IntoGuarAt.into_guar⟩

/-- A state fact guarantees its state atom. -/
instance intoGuarAt_stateFact (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    IntoGuarAt s P (TrProp.state φ) :=
  ⟨guarAt_stateFact P φ⟩

/-- A fact about the state and the events so far guarantees its atom. -/
instance intoGuarAt_stateEventsFact (φ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFact P φ] : IntoGuarAt s P (TrProp.stateEvents φ) :=
  ⟨guarAt_stateEventsFact P φ⟩

instance intoGuarAt_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → IProp GF)
    (G : Nat → A → TrProp (EventCfg Expr State Event)) [h : ∀ k x, IntoGuarAt s (Φ k x) (G k x)] :
    IntoGuarAt s iprop([∗list] k ↦ x ∈ l, Φ k x) (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guarAt_bigSepL l Φ G)⟩

instance intoGuarAt_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → IProp GF) (G : K → V → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, IntoGuarAt s (Φ k x) (G k x)] :
    IntoGuarAt s iprop([∗map] k ↦ x ∈ m, Φ k x) (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guarAt_bigSepM m Φ G)⟩

instance intoGuarAt_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → IProp GF)
    (G : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt s (Φ x) (G x)] :
    IntoGuarAt s iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x)) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_bigSepS X Φ G)⟩

end Check

/-! ## Rank side conditions at closed worlds

At `WorldSig.closed G` the finite ranks are numbers, computed by `WorldSig.closed.RankValue`; a
side condition `RankLe a b` between finite closed ranks is decided on them, after the structural
instances of `RankLe` fail. -/

section Closed
open WorldSig.closed

/-- `a ≤ b` between finite closed ranks: `n - m` reduces to `0` for the numbers `n`, `m` of `a`,
`b`. -/
instance (priority := low) RankLe.closed {G : GSig.{u + 1}} {n m : Nat}
    (a b : (WorldSig.closed G).I) [RankValue a n] [RankValue b m] [h : RankEq (n - m) 0] :
    RankLe a b :=
  ⟨RankValue.le_iff.mpr (Nat.sub_eq_zero_iff_le.mp h.eq)⟩

end Closed

/-! ## Reading the inferred property -/

section Read

/-- The trace property inferred for `P` at `s`: it reduces to a closed term, which no longer
mentions the instance of `GuarOfAt`. -/
abbrev TrProp.inferredAt (s : GF.I) (P : IProp GF) {G : TrProp (EventCfg Expr State Event)}
    [GuarOfAt s P G] : TrProp (EventCfg Expr State Event) :=
  G

theorem guarAt_inferred (s : GF.I) (P : IProp GF) {G : TrProp (EventCfg Expr State Event)}
    [GuarOfAt s P G] : ⊢ P ⊨ₜ[s] TrProp.inferredAt s P (G := G) :=
  GuarOfAt.guar_of

end Read

/-! ## Examples -/

namespace GuaranteeInfer

section Examples
variable [StateInterpRank Expr State Event GF] {E : CoPset}
  {N N₁ N₂ : Namespace} {k : OblId} {s : GF.I}

/-- Ghost quantification over the propositions of a rank, scoping over two temporal operators. -/
theorem example_iprop :
    ⊢@{IProp GF} iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) ⊨ₜ (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) := by
  iapply guar_exists_ghost
  iintro %Ψ
  iapply guar_sep Rank.le_rfl Rank.le_rfl $$ [] []
  · iapply guar_alwaysI_valid (Rank.lt_succ s) guar_true
  · iapply (show ⊢ finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1 ⊨ₜ ◇ₜ ⌜True⌝ₜ from
      guar_finallyI_valid (Rank.lt_succ s) guar_true guar_true)

/-- An invariant whose content changes over time, each content carrying its own guarantee. -/
theorem example_dynamic_inv (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} alwaysI (Expr := Expr) (State := State) N
      iprop(∃ P : IPropAt GF s, P.1 ∗ (P.1 ⊨ₜ G)) ⊨ₜ □ₜ G :=
  guar_alwaysI_valid (Rank.lt_succ s) (guar_packed s G)

/-- The same guarantee as `example_iprop`, inferred. -/
theorem example_iprop_inferred :
    ⊢@{IProp GF} iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) ⊨ₜ (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  GuarOfAt.guar_of

/-- Trace-visible quantification is inferred when the guarantee of the body depends on the
witness. -/
theorem example_visible_inferred (f : Nat → Prop) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜f n⌝)) ⊨ₜ
      TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ :=
  GuarOfAt.guar_of

/-- The inferred trace property as a closed term. -/
def exampleInferred (N₁ N₂ : Namespace) (k : OblId) (s : GF.I) :
    TrProp (EventCfg Expr State Event) :=
  TrProp.inferredAt (Rank.succ s)
    iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1)

omit [StateInterpRank Expr State Event GF] in
theorem exampleInferred_eq :
    exampleInferred (Expr := Expr) (State := State) (Event := Event) (GF := GF) N₁ N₂ k s =
      (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  rfl

/-- A done until, allocated with its right formula at hand, exports the until of any left
formula in the form the adequacy takes: a formula of the rank of `Q`, its guarantee, and `Q`
back. The bill of `p` becomes its children. -/
theorem example_until_done_export (p : Parent) (K B : OblIds) (ℓ : Layer)
    (μ : Measure) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
    [StateFact Q φ] (G₁ : TrProp (EventCfg Expr State Event)) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗ Q -∗
      |={E}=>m Par.kids p K ∗ Par.bill p K ∗
        ∃ P : IPropAt GF r', (P.1 ⊨ₜ (G₁ Uₜ TrProp.state φ)) ∗ P.1 ∗ (P.1 -∗ Q) := by
  iintro Hl Kp HB HQ
  imod Obl.new E p K B ℓ μ $$ Hl Kp HB with ⟨%k, %hk, Kp, HB, Kk, Oa, -, -⟩
  have hmem : k ∈ K.insert k := Std.ExtTreeSet.mem_insert_self
  have heq : (K.insert k).erase k = K := Std.ExtTreeSet.ext_mem fun a => by
    simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert, ne_eq,
      Std.LawfulEqCmp.compare_eq_iff_eq]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact absurd h hne
      · exact h
    · intro h
      exact ⟨fun hka => by subst hka; exact hk h, .inr h⟩
  have hinit := untilIDone_init (E := E) (Expr := Expr) (State := State) (Q := Q) p
    (K.insert k) hmem
  rw [heq] at hinit
  imod hinit $$ Oa Kp Kk HQ with ⟨U, Kp⟩
  imod Par.bill_resync E p K (B.insert k) $$ Kp HB with ⟨Kp, HB⟩
  imodintro
  iframe Kp HB
  iexists ⟨untilIDone (Expr := Expr) (State := State) k Q, HasRank.fits⟩
  iframe U
  isplitl []
  · iapply (IntoGuarAt.into_guar :
      ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ TrProp.state φ))
  · iintro U
    icases untilIDone_elim $$ U with ⟨HQ, -⟩
    iexact HQ

/-- A strong until, once discharged, is a done until with the same guarantee. -/
theorem example_until_discharged (p : Parent) (K : OblIds)
    (Q : IProp GF) {r r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
    [StateFact Q φ] (P : IProp GF) [HasRank P r] (hN : ↑N ⊆ E) (hk : k ∈ K) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m P ∗ ∃ U : IPropAt GF r',
        (U.1 ⊨ₜ (TrProp.canon (Expr := Expr) (State := State) P Uₜ TrProp.state φ)) ∗ U.1 ∗
        Par.kids p (K.erase k) := by
  iintro HU Kp Kk HQ
  imod untilI_discharge_done hN $$ HU with HU
  icases HU with ⟨HP, HU⟩
  imod HU $$ %p %K %hk Kp Kk HQ %(E \ ↑N) with HU
  imod HU with ⟨U, Kp⟩
  imodintro
  iframe HP
  iexists ⟨untilIDone (Expr := Expr) (State := State) k Q, HasRank.fits⟩
  iframe U Kp
  iapply (IntoGuarAt.into_guar :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ
      (TrProp.canon (Expr := Expr) (State := State) P Uₜ TrProp.state φ))

/-- The inferred trace property of a done until is the finally of its right formula. -/
def exampleInferredDone (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] : TrProp (EventCfg Expr State Event) :=
  TrProp.inferredAt r' (untilIDone (Expr := Expr) (State := State) k Q)

omit [StateInterpRank Expr State Event GF] in
theorem exampleInferredDone_eq (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] :
    exampleInferredDone (Expr := Expr) (State := State) k Q φ = ◇ₜ TrProp.state φ :=
  rfl

theorem example_finally_done (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] :
    ⊢@{IProp GF} untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ ◇ₜ TrProp.state φ :=
  IntoGuarAt.into_guar

/-- A higher-order specification quantifies over the content of a rank together with its
guarantee (the guarantee of the content of an `alwaysI` must be valid, not a hypothesis). -/
theorem example_higher_order (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N
      iprop(P.1 ∗ (P.1 ⊨ₜ G))) ⊨ₜ □ₜ G := by
  have hP : ∀ P : IPropAt GF s, ⊢ iprop(P.1 ∗ (P.1 ⊨ₜ G)) ⊨ₜ G := fun P => by
    iapply guar_mono (P := iprop(∃ P' : IPropAt GF s, P'.1 ∗ (P'.1 ⊨ₜ G))) Rank.le_rfl $$ []
    · imodintro
      iintro ⟨HP, #HG⟩
      iexists P
      iframe HP HG
    · iapply guar_packed
  exact (forall_intro fun P => guar_alwaysI_valid (Rank.lt_succ s) (hP P)).trans
    (guar_exists_ghost _)

omit [StateInterpRank Expr State Event GF] in
/-- A temporal antecedent: the trace reading of "eventually `φ`" strengthens a guarantee, by
weakening. -/
theorem example_imp_guar (P : IProp GF) [HasRank P s] (φ : State → ThreadPool Expr → Prop)
    (G : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ P ⊨ₜ (◇ₜ TrProp.state φ →ₜ (◇ₜ TrProp.state φ ∧ₜ G)) :=
  guar_weaken fun _ hG hA => ⟨hA, hG⟩

omit [StateInterpRank Expr State Event GF] in
/-- An implication exported on traces: the canonical property of a case split implies it
(compare `guar_imp`). The guarantees of `P` and `Q` hold at every rank above their own. -/
theorem example_imp_cast (φ : Prop) (P Q : IProp GF) {r r' : GF.I} [HasRank P r] [HasRank Q r']
    (G H : TrProp (EventCfg Expr State Event)) [∀ s, [RankLe r s] → GuarOfAt s P G]
    [∀ s, [RankLe r' s] → GuarOfAt s Q H] :
    TrProp.canon (Expr := Expr) (State := State) iprop((⌜φ⌝ ∗ P) ∨ (⌜¬φ⌝ ∗ Q)) ⊆
      (⌜φ⌝ₜ →ₜ G) :=
  TrProp.subset_trans (TrProp.canon_le GuarOfAt.guar_of) fun _ h hφ => by
    rcases h with ⟨-, hG⟩ | ⟨hnφ, -⟩
    · exact hG
    · exact absurd hφ hnφ

end Examples

end GuaranteeInfer

end Lantana
