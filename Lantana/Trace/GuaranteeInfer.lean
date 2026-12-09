/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRules
public import Lantana.Trace.TemporalFormulaRun
public import Lantana.BaseLogic.ClosedWorld

/-! # Inferring guarantees

The instances of `GuarOf` (inference) and `IntoGuar` (checking against a target) of
`Lantana.Trace.GuaranteeRules` for the connectives and the temporal formulas: each takes the rank
of its proposition from the goal and its rank side conditions as `RankLe`, which closed worlds
decide by evaluation (`RankLe.closed`). Existentials are ghost or trace-visible (`SimplExists`);
`TrProp.inferred P` is the property inferred for `P`. Examples close the file.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

universe u

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [M : ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-! ## Existentials -/

section Exist
variable {r t : GF.I}

/-- A ghost existential over any sort (`guar_exists_ghost` is over types). -/
theorem guar_exists_ghost_sort {X : Sort u} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    (G : TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ G) ⊢ iprop(∃ x, P x) ⊨ₜ G := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply guar_elim (P x) G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- How an existential over a family of guarantees is guaranteed, when inferring. -/
class SimplExists {X : Sort u} (G : X → TrProp (EventCfg Expr State Event))
    (G' : outParam (TrProp (EventCfg Expr State Event))) : Prop where
  simpl_exists {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r] :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∃ x, P x) ⊨ₜ G'

/-- The guarantee of the body does not depend on the witness: a ghost existential. -/
instance (priority := high) simplExists_ghost {X : Sort u}
    (G : TrProp (EventCfg Expr State Event)) :
    SimplExists (GF := GF) (Idx := Idx) (fun _ : X => G) G :=
  ⟨fun P => guar_exists_ghost_sort P G⟩

/-- It does, over a type: a trace-visible existential. -/
instance simplExists_visible {X : Type u} (G : X → TrProp (EventCfg Expr State Event)) :
    SimplExists (GF := GF) (Idx := Idx) G (TrProp.exists G) :=
  ⟨fun P => guar_exists P G⟩

/-- Total, so that inference never backtracks into the body. -/
instance (priority := low) simplExists_true {X : Sort u}
    (G : X → TrProp (EventCfg Expr State Event)) :
    SimplExists (GF := GF) (Idx := Idx) G ⌜True⌝ₜ :=
  ⟨fun _ => affine.trans guar_true⟩

/-- Inference: the body's guarantee for a generic witness, collapsed by `SimplExists`. -/
instance guarOf_exists {X : Sort u} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    [hP : HasRank iprop(∃ x, P x) t] [hr : RankLe r t]
    (Gx : X → TrProp (EventCfg Expr State Event)) (G : TrProp (EventCfg Expr State Event))
    [h : ∀ x, GuarOf (P x) (Gx x)] [SimplExists (GF := GF) (Idx := Idx) Gx G] :
    GuarOf iprop(∃ x, P x) G :=
  ⟨((forall_intro fun x => (h x).guar_of).trans (SimplExists.simpl_exists P)).trans
    (guar_mono_rank _ hP hr.le)⟩

/-- Checking against an existential over the same type: trace-visible. -/
instance intoGuar_exists_visible {X : Type u} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    [hP : HasRank iprop(∃ x, P x) t] [hr : RankLe r t]
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuar (P x) (G x)] :
    IntoGuar iprop(∃ x, P x) (TrProp.exists G) :=
  ⟨((forall_intro fun x => (h x).into_guar).trans (guar_exists P G)).trans
    (guar_mono_rank _ hP hr.le)⟩

/-- Checking against any other target: ghost. -/
instance (priority := mid) intoGuar_exists_ghost {X : Sort u} (P : X → IProp GF)
    [∀ x, HasRank (P x) r] [hP : HasRank iprop(∃ x, P x) t] [hr : RankLe r t]
    (G : TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuar (P x) G] :
    IntoGuar iprop(∃ x, P x) G :=
  ⟨((forall_intro fun x => (h x).into_guar).trans (guar_exists_ghost_sort P G)).trans
    (guar_mono_rank _ hP hr.le)⟩

end Exist

/-! ## Inference: the connectives and the temporal formulas -/

section Infer
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s t : GF.I}

instance guarOf_pure (φ : Prop) [hP : HasRank (iprop(⌜φ⌝) : IProp GF) t] :
    GuarOf (iprop(⌜φ⌝) : IProp GF) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨(guar_pure φ).trans (guar_mono_rank _ hP (Rank.zero_le t))⟩

instance guarOf_stateFact [HasRank P r] (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    GuarOf P (TrProp.state φ) :=
  ⟨guar_stateFact P φ⟩

instance guarOf_stateEventsFact [HasRank P r] (φ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFact P φ] : GuarOf P (TrProp.stateEvents φ) :=
  ⟨guar_stateEventsFact P φ⟩

instance guarOf_sep [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∗ Q) t] [hr : RankLe r t]
    [hr' : RankLe r' t] (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOf P G₁]
    [GuarOf Q G₂] : GuarOf iprop(P ∗ Q) (G₁ ∧ₜ G₂) :=
  ⟨(GuarOf.guar_of (P := Q)).trans (wand_entails ((GuarOf.guar_of (P := P)).trans
    (guar_sep hr.le hr'.le)))⟩

instance guarOf_and [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∧ Q) t] [hr : RankLe r t]
    [hr' : RankLe r' t] (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOf P G₁]
    [GuarOf Q G₂] : GuarOf iprop(P ∧ Q) (G₁ ∧ₜ G₂) :=
  ⟨(GuarOf.guar_of (P := Q)).trans (wand_entails ((GuarOf.guar_of (P := P)).trans
    (guar_and hr.le hr'.le)))⟩

instance guarOf_or [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∨ Q) t] [hr : RankLe r t]
    [hr' : RankLe r' t] (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOf P G₁]
    [GuarOf Q G₂] : GuarOf iprop(P ∨ Q) (G₁ ∨ₜ G₂) :=
  ⟨(GuarOf.guar_of (P := Q)).trans (wand_entails ((GuarOf.guar_of (P := P)).trans
    (guar_or hr.le hr'.le)))⟩

instance guarOf_imp (φ : Prop) [HasRank P r] [hP : HasRank iprop(⌜φ⌝ → P) t] [hr : RankLe r t]
    (G : TrProp (EventCfg Expr State Event)) [GuarOf P G] :
    GuarOf iprop(⌜φ⌝ → P) (⌜φ⌝ₜ →ₜ G) :=
  ⟨(GuarOf.guar_of.trans (guar_imp φ)).trans (guar_mono_rank _ hP hr.le)⟩

instance guarOf_forall {X : Type u} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    [hP : HasRank iprop(∀ x, P x) t] [hr : RankLe r t]
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOf (P x) (G x)] :
    GuarOf iprop(∀ x, P x) (TrProp.forall G) :=
  ⟨((forall_intro fun x => (h x).guar_of).trans (guar_forall P G)).trans
    (guar_mono_rank _ hP hr.le)⟩

instance guarOf_persistently [HasRank P r] [hP : HasRank iprop(□ P) t] [hr : RankLe r t]
    (G : TrProp (EventCfg Expr State Event)) [GuarOf P G] : GuarOf iprop(□ P) G :=
  ⟨(GuarOf.guar_of.trans guar_persistently).trans (guar_mono_rank _ hP hr.le)⟩

instance guarOf_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P s]
    [HasRank (alwaysIGuar (Expr := Expr) (State := State) N P G) t]
    [hr : RankLe (Rank.succ s) t] :
    GuarOf (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guar_alwaysIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance guarOf_alwaysIAs (V : IProp GF) [HasRank P s] [HasRank V r]
    [HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t] [hr : RankLe (Rank.succ s) t]
    (G : TrProp (EventCfg Expr State Event)) [GuarOf V G] :
    GuarOf (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guar_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) GuarOf.guar_of⟩

instance guarOf_alwaysI [HasRank P r] [HasRank (alwaysI (Expr := Expr) (State := State) N P) t]
    [hr : RankLe (Rank.succ r) t] (G : TrProp (EventCfg Expr State Event)) [GuarOf P G] :
    GuarOf (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guar_alwaysI_valid (Rank.succ_le_iff.mp hr.le) GuarOf.guar_of⟩

instance guarOf_untilIGuar (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] {m : GF.I} [e : RankEq (Rank.max r r') m]
    [HasRank (untilIGuar (Expr := Expr) (State := State) N k q P Q G₁ G₂) t]
    [hr : RankLe (Rank.succ m) t] [InDomain M.toInvGS m] :
    GuarOf (untilIGuar (Expr := Expr) (State := State) N k q P Q G₁ G₂) (G₁ Uₜ G₂) := by
  obtain ⟨rfl⟩ := e
  exact ⟨guar_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance guarOf_untilI [HasRank P r] [HasRank Q r'] {m : GF.I} [e : RankEq (Rank.max r r') m]
    [HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t]
    [hr : RankLe (Rank.succ m) t] [InDomain M.toInvGS m]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOf P G₁] [GuarOf Q G₂] :
    GuarOf (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) := by
  obtain ⟨rfl⟩ := e
  exact ⟨guar_untilI_valid (Rank.succ_le_iff.mp hr.le) GuarOf.guar_of GuarOf.guar_of⟩

/-- A finally is inferred as such (`finallyI` is not unfolded by instance search). -/
instance guarOf_finallyI [HasRank Q r']
    [HasRank (finallyI (Expr := Expr) (State := State) N k q Q) t] [hr : RankLe (Rank.succ r') t] [InDomain M.toInvGS r']
    (G : TrProp (EventCfg Expr State Event)) [GuarOf Q G] :
    GuarOf (finallyI (Expr := Expr) (State := State) N k q Q) (◇ₜ G) :=
  ⟨guar_finallyI_valid (Rank.succ_le_iff.mp hr.le) guar_true GuarOf.guar_of⟩

/-- A done until has no left formula: it is inferred as a finally. -/
instance guarOf_untilIDoneGuar (G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [HasRank (untilIDoneGuar (Expr := Expr) (State := State) k Q G₂) t] [hr : RankLe r' t] :
    GuarOf (untilIDoneGuar (Expr := Expr) (State := State) k Q G₂) (◇ₜ G₂) :=
  ⟨guar_untilIDoneGuar hr.le ⌜True⌝ₜ⟩

instance guarOf_untilIDone [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t] [hr : RankLe r' t]
    (G₂ : TrProp (EventCfg Expr State Event)) [GuarOf Q G₂] :
    GuarOf (untilIDone (Expr := Expr) (State := State) k Q) (◇ₜ G₂) :=
  ⟨guar_untilIDone_valid hr.le ⌜True⌝ₜ GuarOf.guar_of⟩

instance guarOf_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → IProp GF)
    [∀ k x, HasRank (Φ k x) r] [hP : HasRank iprop([∗list] k ↦ x ∈ l, Φ k x) t]
    [hr : RankLe r t] (G : Nat → A → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, GuarOf (Φ k x) (G k x)] :
    GuarOf iprop([∗list] k ↦ x ∈ l, Φ k x) (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x)) :=
  ⟨((forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans
    (guar_bigSepL l Φ G)).trans (guar_mono_rank _ hP hr.le)⟩

instance guarOf_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → IProp GF) [∀ k x, HasRank (Φ k x) r]
    [hP : HasRank iprop([∗map] k ↦ x ∈ m, Φ k x) t] [hr : RankLe r t]
    (G : K → V → TrProp (EventCfg Expr State Event)) [h : ∀ k x, GuarOf (Φ k x) (G k x)] :
    GuarOf iprop([∗map] k ↦ x ∈ m, Φ k x) (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x)) :=
  ⟨((forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans
    (guar_bigSepM m Φ G)).trans (guar_mono_rank _ hP hr.le)⟩

instance guarOf_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → IProp GF)
    [∀ x, HasRank (Φ x) r] [hP : HasRank iprop([∗set] x ∈ X, Φ x) t] [hr : RankLe r t]
    (G : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOf (Φ x) (G x)] :
    GuarOf iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x)) :=
  ⟨((forall_intro fun x => (h x).guar_of).trans (guar_bigSepS X Φ G)).trans
    (guar_mono_rank _ hP hr.le)⟩

end Infer

/-! ## Checking against a target

The instances follow the shape of the target; the fallback is inference
(`intoGuar_of_guarOf`). -/

section Check
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s t : GF.I}

/-- The canonical trace property is always guaranteed. -/
instance intoGuar_canon [HasRank P s] :
    IntoGuar P (TrProp.canon (Expr := Expr) (State := State) P) :=
  ⟨guar_canon P⟩

instance intoGuar_pure (φ : Prop) [hP : HasRank (iprop(⌜φ⌝) : IProp GF) t] :
    IntoGuar (iprop(⌜φ⌝) : IProp GF) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨(guar_pure φ).trans (guar_mono_rank _ hP (Rank.zero_le t))⟩

instance intoGuar_sep (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r] [HasRank Q r']
    [HasRank iprop(P ∗ Q) t] [hr : RankLe r t] [hr' : RankLe r' t] [IntoGuar P G₁]
    [IntoGuar Q G₂] : IntoGuar iprop(P ∗ Q) (G₁ ∧ₜ G₂) :=
  ⟨(IntoGuar.into_guar (P := Q)).trans
    (wand_entails ((IntoGuar.into_guar (P := P)).trans (guar_sep hr.le hr'.le)))⟩

instance intoGuar_and (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r] [HasRank Q r']
    [HasRank iprop(P ∧ Q) t] [hr : RankLe r t] [hr' : RankLe r' t] [IntoGuar P G₁]
    [IntoGuar Q G₂] : IntoGuar iprop(P ∧ Q) (G₁ ∧ₜ G₂) :=
  ⟨(IntoGuar.into_guar (P := Q)).trans
    (wand_entails ((IntoGuar.into_guar (P := P)).trans (guar_and hr.le hr'.le)))⟩

instance intoGuar_or (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r] [HasRank Q r']
    [HasRank iprop(P ∨ Q) t] [hr : RankLe r t] [hr' : RankLe r' t] [IntoGuar P G₁]
    [IntoGuar Q G₂] : IntoGuar iprop(P ∨ Q) (G₁ ∨ₜ G₂) :=
  ⟨(IntoGuar.into_guar (P := Q)).trans
    (wand_entails ((IntoGuar.into_guar (P := P)).trans (guar_or hr.le hr'.le)))⟩

instance intoGuar_imp (φ : Prop) (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hP : HasRank iprop(⌜φ⌝ → P) t] [hr : RankLe r t] [IntoGuar P G] :
    IntoGuar iprop(⌜φ⌝ → P) (⌜φ⌝ₜ →ₜ G) :=
  ⟨(IntoGuar.into_guar.trans (guar_imp φ)).trans (guar_mono_rank _ hP hr.le)⟩

instance intoGuar_forall {X : Type u} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    [hP : HasRank iprop(∀ x, P x) t] [hr : RankLe r t]
    (G : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuar (P x) (G x)] :
    IntoGuar iprop(∀ x, P x) (TrProp.forall G) :=
  ⟨((forall_intro fun x => (h x).into_guar).trans (guar_forall P G)).trans
    (guar_mono_rank _ hP hr.le)⟩

instance intoGuar_persistently (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hP : HasRank iprop(□ P) t] [hr : RankLe r t] [IntoGuar P G] : IntoGuar iprop(□ P) G :=
  ⟨(IntoGuar.into_guar.trans guar_persistently).trans (guar_mono_rank _ hP hr.le)⟩

/-- A finally target, as the until of `⌜True⌝ₜ` (`◇ₜ` is not unfolded by instance search). -/
instance intoGuar_eventually (G : TrProp (EventCfg Expr State Event)) [HasRank P s]
    [IntoGuar P (⌜True⌝ₜ Uₜ G)] : IntoGuar P (◇ₜ G) :=
  ⟨IntoGuar.into_guar (G := ⌜True⌝ₜ Uₜ G)⟩

instance intoGuar_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P s]
    [HasRank (alwaysIGuar (Expr := Expr) (State := State) N P G) t]
    [hr : RankLe (Rank.succ s) t] :
    IntoGuar (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guar_alwaysIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuar_alwaysIAs (V : IProp GF) (G : TrProp (EventCfg Expr State Event)) [HasRank P s]
    [HasRank V r] [HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t]
    [hr : RankLe (Rank.succ s) t] [IntoGuar V G] :
    IntoGuar (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guar_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) IntoGuar.into_guar⟩

instance intoGuar_alwaysI (G : TrProp (EventCfg Expr State Event)) [HasRank P s]
    [HasRank (alwaysI (Expr := Expr) (State := State) N P) t] [hr : RankLe (Rank.succ s) t]
    [IntoGuar P G] : IntoGuar (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guar_alwaysI_valid (Rank.succ_le_iff.mp hr.le) IntoGuar.into_guar⟩

instance intoGuar_untilIGuar (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] {m : GF.I} [e : RankEq (Rank.max r r') m]
    [HasRank (untilIGuar (Expr := Expr) (State := State) N k q P Q G₁ G₂) t]
    [hr : RankLe (Rank.succ m) t] [InDomain M.toInvGS m] :
    IntoGuar (untilIGuar (Expr := Expr) (State := State) N k q P Q G₁ G₂) (G₁ Uₜ G₂) := by
  obtain ⟨rfl⟩ := e
  exact ⟨guar_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuar_untilI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] {m : GF.I} [e : RankEq (Rank.max r r') m]
    [HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t]
    [hr : RankLe (Rank.succ m) t] [InDomain M.toInvGS m] [IntoGuar P G₁] [IntoGuar Q G₂] :
    IntoGuar (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) := by
  obtain ⟨rfl⟩ := e
  exact ⟨guar_untilI_valid (Rank.succ_le_iff.mp hr.le) IntoGuar.into_guar IntoGuar.into_guar⟩

instance intoGuar_finallyI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [HasRank (finallyI (Expr := Expr) (State := State) N k q Q) t]
    [hr : RankLe (Rank.succ r') t] [InDomain M.toInvGS r'] [IntoGuar (iprop(True) : IProp GF) G₁]
    [IntoGuar Q G₂] : IntoGuar (finallyI (Expr := Expr) (State := State) N k q Q) (G₁ Uₜ G₂) :=
  ⟨guar_finallyI_valid (Rank.succ_le_iff.mp hr.le) IntoGuar.into_guar IntoGuar.into_guar⟩

/-- A done until, against an until with any left formula. -/
instance intoGuar_untilIDoneGuar (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [HasRank (untilIDoneGuar (Expr := Expr) (State := State) k Q G₂) t] [hr : RankLe r' t] :
    IntoGuar (untilIDoneGuar (Expr := Expr) (State := State) k Q G₂) (G₁ Uₜ G₂) :=
  ⟨guar_untilIDoneGuar hr.le G₁⟩

instance intoGuar_untilIDone (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t] [hr : RankLe r' t]
    [IntoGuar Q G₂] : IntoGuar (untilIDone (Expr := Expr) (State := State) k Q) (G₁ Uₜ G₂) :=
  ⟨guar_untilIDone_valid hr.le G₁ IntoGuar.into_guar⟩

/-- A state fact guarantees its state atom. -/
instance intoGuar_stateFact (φ : State → ThreadPool Expr → Prop) [HasRank P s] [StateFact P φ] :
    IntoGuar P (TrProp.state φ) :=
  ⟨guar_stateFact P φ⟩

/-- A fact about the state and the events so far guarantees its atom. -/
instance intoGuar_stateEventsFact (φ : State → List Event → ThreadPool Expr → Prop)
    [HasRank P s] [StateEventsFact P φ] : IntoGuar P (TrProp.stateEvents φ) :=
  ⟨guar_stateEventsFact P φ⟩

instance intoGuar_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → IProp GF)
    [∀ k x, HasRank (Φ k x) r] [hP : HasRank iprop([∗list] k ↦ x ∈ l, Φ k x) t]
    [hr : RankLe r t] (G : Nat → A → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, IntoGuar (Φ k x) (G k x)] :
    IntoGuar iprop([∗list] k ↦ x ∈ l, Φ k x) (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x)) :=
  ⟨((forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guar_bigSepL l Φ G)).trans (guar_mono_rank _ hP hr.le)⟩

instance intoGuar_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → IProp GF) [∀ k x, HasRank (Φ k x) r]
    [hP : HasRank iprop([∗map] k ↦ x ∈ m, Φ k x) t] [hr : RankLe r t]
    (G : K → V → TrProp (EventCfg Expr State Event)) [h : ∀ k x, IntoGuar (Φ k x) (G k x)] :
    IntoGuar iprop([∗map] k ↦ x ∈ m, Φ k x) (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x)) :=
  ⟨((forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guar_bigSepM m Φ G)).trans (guar_mono_rank _ hP hr.le)⟩

instance intoGuar_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → IProp GF)
    [∀ x, HasRank (Φ x) r] [hP : HasRank iprop([∗set] x ∈ X, Φ x) t] [hr : RankLe r t]
    (G : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuar (Φ x) (G x)] :
    IntoGuar iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x)) :=
  ⟨((forall_intro fun x => (h x).into_guar).trans (guar_bigSepS X Φ G)).trans
    (guar_mono_rank _ hP hr.le)⟩

end Check

/-! ## Rank side conditions at closed worlds

At `WorldSig.closed G` the ranks are numbers, computed by `WorldSig.closed.RankValue`; a side
condition `RankLe a b` between closed ranks is decided on them, after the structural instances
of `RankLe` fail. -/

section Closed
open WorldSig.closed

/-- `a ≤ b` between closed ranks: `n - m` reduces to `0` for the numbers `n`, `m` of `a`, `b`. -/
instance (priority := low) RankLe.closed {G : GSig.{u}} {n m : Nat} (a b : (WorldSig.closed G).I)
    [ha : RankValue a n] [hb : RankValue b m] [h : RankEq (n - m) 0] : RankLe a b := by
  refine ⟨?_⟩
  change a.down ≤ b.down
  rw [ha.eq, hb.eq]
  exact Nat.sub_eq_zero_iff_le.mp h.eq

end Closed

/-! ## Reading the inferred property -/

section Read

/-- The trace property inferred for `P`: it reduces to a closed term, which no longer mentions
the instance of `GuarOf`. -/
abbrev TrProp.inferred (P : IProp GF) {s : GF.I} [HasRank P s]
    {G : TrProp (EventCfg Expr State Event)} [GuarOf P G] : TrProp (EventCfg Expr State Event) :=
  G

theorem guar_inferred (P : IProp GF) {s : GF.I} [HasRank P s]
    {G : TrProp (EventCfg Expr State Event)} [GuarOf P G] :
    ⊢ P ⊨ₜ TrProp.inferred P (G := G) :=
  GuarOf.guar_of

end Read

/-! ## Examples -/

namespace GuaranteeInfer

section Examples
variable [StateInterpRank Expr State Event GF] {E : CoPset}
  {N N₁ N₂ : Namespace} {k : OblId} {s : GF.I}

/-- Ghost quantification over the propositions of a rank, scoping over two temporal operators. -/
theorem example_iprop [FullDomain GF] :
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
theorem example_iprop_inferred [FullDomain GF] :
    ⊢@{IProp GF} iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) ⊨ₜ (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  GuarOf.guar_of

/-- Trace-visible quantification is inferred when the guarantee of the body depends on the
witness. -/
theorem example_visible_inferred (f : Nat → Prop) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜f n⌝)) ⊨ₜ
      TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ :=
  GuarOf.guar_of

/-- The inferred trace property as a closed term. -/
def exampleInferred [FullDomain GF] (N₁ N₂ : Namespace) (k : OblId) (s : GF.I) :
    TrProp (EventCfg Expr State Event) :=
  TrProp.inferred iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
    finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1)

theorem exampleInferred_eq [FullDomain GF] :
    exampleInferred (Expr := Expr) (State := State) (Event := Event) (GF := GF) N₁ N₂ k s =
      (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  rfl

/-- A done until, allocated with its right formula at hand, exports the until of any left
formula in the form the adequacy takes: a formula of the rank of `Q`, its guarantee, and `Q`
back. The bill of `p` becomes its children. -/
theorem example_until_done_export (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure)
    (Q : IProp GF) {r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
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
  · iapply (IntoGuar.into_guar :
      ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ TrProp.state φ))
  · iintro U
    icases untilIDone_elim $$ U with ⟨HQ, -⟩
    iexact HQ

/-- A strong until, once discharged, is a done until with the same guarantee. -/
theorem example_until_discharged [FullDomain GF] (p : Parent) (K : OblIds) (Q : IProp GF)
    {r r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] (P : IProp GF)
    [HasRank P r] (hN : ↑N ⊆ E) (hk : k ∈ K) :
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
  iapply (IntoGuar.into_guar :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ
      (TrProp.canon (Expr := Expr) (State := State) P Uₜ TrProp.state φ))

/-- The inferred trace property of a done until is the finally of its right formula. -/
def exampleInferredDone (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] : TrProp (EventCfg Expr State Event) :=
  TrProp.inferred (untilIDone (Expr := Expr) (State := State) k Q)

theorem exampleInferredDone_eq (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] :
    exampleInferredDone (Expr := Expr) (State := State) k Q φ = ◇ₜ TrProp.state φ :=
  rfl

theorem example_finally_done (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] :
    ⊢@{IProp GF} untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ ◇ₜ TrProp.state φ :=
  IntoGuar.into_guar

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
(compare `guar_imp`). -/
theorem example_imp_cast (φ : Prop) (P Q : IProp GF) {r r' : GF.I} [HasRank P r] [HasRank Q r']
    (G H : TrProp (EventCfg Expr State Event)) [GuarOf P G] [GuarOf Q H] :
    TrProp.canon (Expr := Expr) (State := State) iprop((⌜φ⌝ ∗ P) ∨ (⌜¬φ⌝ ∗ Q)) ⊆
      (⌜φ⌝ₜ →ₜ G) :=
  TrProp.subset_trans (TrProp.canon_le GuarOf.guar_of) fun _ h hφ => by
    rcases h with ⟨-, hG⟩ | ⟨hnφ, -⟩
    · exact hG
    · exact absurd hφ hnφ

end Examples

end GuaranteeInfer

end Lantana
