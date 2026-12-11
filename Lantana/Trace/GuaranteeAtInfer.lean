/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRun

/-! # Inferring guarantees at an explicit rank

`GuarOfAt s P G` (inference, `G` an output) and `IntoGuarAt s P G` (checking against a target)
prove `P ⊨ₜ[s] G` from the shape of `P`. The instances for the connectives pass the rank `s` to
the parts unchanged and have no rank argument; only the temporal formulas compare a rank, that of
their content with `s` (`RankLe`). The bridge `guarOf_of_guarOfAt`, `intoGuar_of_intoGuarAt`
gives the classes at the rank found, `GuarOf` and `IntoGuar` (`Lantana.Trace.GuaranteeRules`). -/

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

/-! ## The bridge to the classes at the rank found

An instance at the rank found for `P` is one of `GuarOf` and `IntoGuar`. The bridge is below
the instances of those classes, so that their own instances for the parts of `P` are tried
first, and above `guarOf_default`. Nothing leads back from `GuarOf` or `IntoGuar` to the classes
at a rank, so the bridge cannot loop. -/

section Bridge

instance (priority := low + 1) guarOf_of_guarOfAt (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt s P G] : GuarOf P G :=
  ⟨GuarOfAt.guar_of⟩

instance (priority := low + 1) intoGuar_of_intoGuarAt (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) [IntoGuarAt s P G] : IntoGuar P G :=
  ⟨IntoGuarAt.into_guar⟩

end Bridge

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

end Lantana
