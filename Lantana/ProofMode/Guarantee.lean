/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.TemporalRun
public import Lantana.ProgramLogic.Formula.TemporalRules
public import Lantana.Upstream.RankZero

/-! # Inferring guarantees

`GuarOfAt β d s P T` (inference, `T` an output) and `IntoGuarAt β d s P T` (checking against a
target) prove the guarantee `guarAt β d s P T` from the shape of `P`, under the bound `β` at the
decoder `d`, at the level `s`. The instances of the connectives pass the level to the parts
unchanged; an existential is ghost or trace-visible (`SimplExistsAt`); a part that no instance
reads is inferred as the true property named after it (`TrProp.unread`). A token reads a level
below the level of the guarantee, which instance search compares (`RankLe` at the levels
`Ordinal.{0}`, the comparison of the package's ranks: numerals, successors, maxima).

At a level `L` of the formula layer, under `L.bound` and at `L.dec G`, the temporal formulas over
codes read the guarantees of the meanings of their codes at every knowledge, and the meaning of a
code with no syntax to read guarantees the canonical property of the code (`L.canon s p`), so
that a content that mixes formulas, propositions and stored codes is inferred; an always
registered with a chosen property guarantees that property. See `docs/adequacy.md`, §3.

The tactic `guar_check` checks a guarantee and, when the check fails, reports the property
inferred for the resource beside the stated one.

## Main statements
`GuarOfAt`, `IntoGuarAt`, `TrProp.unread`, `SimplExistsAt`, `guarOfAt_exists`, `guarOfAt_sep`,
`intoGuarAt_canonAt`, `guarOfAt_alwaysIGuarAt`, `guarOfAt_untilIDone`, `GuarOfAt.mono_level`,
`IsConst`, `guarOfAt_pred`, `intoGuarAt_canon`, `guarOfAt_alwaysIAs`, `guarOfAt_alwaysI`,
`guarOfAt_untilI`, `guarOfAt_finallyI`, `guarAt_inferred`, `guar_check` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open Ordinals (Ordinal)
open scoped Lantana.TrProp

universe u v

section General

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U]
  {Expr State Event Val : Type} {Idx : Type} [ModelIn Idx B] [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## The classes -/

/-- The trace property inferred from the shape of `P` under the bound `β` at the decoder `d`, at
the level `s`. -/
class GuarOfAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (P : iProp B GF) (T : outParam (TrProp (EventCfg Expr State Event))) :
    Prop where
  /-- The guarantee of the property inferred. -/
  guar_of : ⊢ guarAt β d s P T

/-- `P` guarantees the given `T` under the bound `β` at the decoder `d`, at the level `s`. -/
class IntoGuarAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (P : iProp B GF) (T : TrProp (EventCfg Expr State Event)) : Prop where
  /-- The guarantee of the target. -/
  into_guar : ⊢ guarAt β d s P T

/-- Checking falls back on inference. -/
instance (priority := low) intoGuarAt_of_guarOfAt (s : Ordinal.{0}) (P : iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) [GuarOfAt β d s P T] : IntoGuarAt β d s P T :=
  ⟨GuarOfAt.guar_of⟩

/-- The property inferred for a part that no instance reads: the true property, named after the
part, so that an inferred property shows the parts that were not read. -/
abbrev TrProp.unread (_P : iProp B GF) : TrProp (EventCfg Expr State Event) :=
  ⌜True⌝ₜ

/-- Inference is total: what has no other instance guarantees the true property, written
`TrProp.unread P`. -/
instance (priority := low) guarOfAt_default (s : Ordinal.{0}) (P : iProp B GF) :
    GuarOfAt β d s P (TrProp.unread (Expr := Expr) (State := State) (Event := Event) P) :=
  ⟨guarAt_true⟩

/-! ## Existentials -/

section Exist

/-- How an existential over a family of guarantees is guaranteed, when inferring. -/
class SimplExistsAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) {X : Sort u} (T : X → TrProp (EventCfg Expr State Event))
    (T' : outParam (TrProp (EventCfg Expr State Event))) : Prop where
  /-- The guarantee of the existential, from the guarantees of the bodies. -/
  simpl_exists (P : X → iProp B GF) :
    iprop(∀ x, guarAt β d s (P x) (T x)) ⊢ guarAt β d s iprop(∃ x, P x) T'

variable {s : Ordinal.{0}}

/-- The guarantee of the body does not depend on the witness: a ghost existential. -/
instance (priority := high) simplExistsAt_ghost {X : Sort u}
    (T : TrProp (EventCfg Expr State Event)) : SimplExistsAt β d s (fun _ : X => T) T :=
  ⟨fun P => guarAt_exists_ghost P⟩

/-- It does, over a type: a trace-visible existential. -/
instance simplExistsAt_visible {X : Type u} (T : X → TrProp (EventCfg Expr State Event)) :
    SimplExistsAt β d s T (TrProp.exists T) :=
  ⟨fun P => guarAt_exists P T⟩

/-- Total, so that inference never backtracks into the body. -/
instance (priority := low) simplExistsAt_true {X : Sort u}
    (T : X → TrProp (EventCfg Expr State Event)) : SimplExistsAt β d s T ⌜True⌝ₜ :=
  ⟨fun _ => affine.trans guarAt_true⟩

/-- Inference: the body's guarantee for a generic witness, collapsed by `SimplExistsAt`. -/
instance guarOfAt_exists {X : Sort u} (P : X → iProp B GF)
    (Tx : X → TrProp (EventCfg Expr State Event)) (T : TrProp (EventCfg Expr State Event))
    [h : ∀ x, GuarOfAt β d s (P x) (Tx x)] [SimplExistsAt β d s Tx T] :
    GuarOfAt β d s iprop(∃ x, P x) T :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (SimplExistsAt.simpl_exists P)⟩

/-- Checking against an existential over the same type: trace-visible. -/
instance intoGuarAt_exists_visible {X : Type u} (P : X → iProp B GF)
    (T : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt β d s (P x) (T x)] :
    IntoGuarAt β d s iprop(∃ x, P x) (TrProp.exists T) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_exists P T)⟩

/-- Checking against any other target: ghost. -/
instance (priority := mid) intoGuarAt_exists_ghost {X : Sort u} (P : X → iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt β d s (P x) T] :
    IntoGuarAt β d s iprop(∃ x, P x) T :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_exists_ghost P)⟩

end Exist

/-! ## Inference: the connectives -/

section Infer
variable {P Q : iProp B GF} {s : Ordinal.{0}}

/-- A pure fact guarantees itself. -/
instance guarOfAt_pure (φ : Prop) :
    GuarOfAt β d s (iprop(⌜φ⌝) : iProp B GF) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guarAt_pure φ⟩

/-- A state fact guarantees its state atom. -/
instance guarOfAt_stateFact (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    GuarOfAt β d s P (TrProp.state φ) :=
  ⟨guarAt_stateFact P φ⟩

/-- A fact about the state and the events so far guarantees its atom. -/
instance guarOfAt_stateEventsFact (φ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFact P φ] : GuarOfAt β d s P (TrProp.stateEvents φ) :=
  ⟨guarAt_stateEventsFact P φ⟩

/-- A separating conjunction guarantees the conjunction of the guarantees of its sides. -/
instance guarOfAt_sep (T₁ T₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt β d s P T₁]
    [GuarOfAt β d s Q T₂] : GuarOfAt β d s iprop(P ∗ Q) (T₁ ∧ₜ T₂) :=
  ⟨(GuarOfAt.guar_of (P := Q)).trans
    (wand_entails ((GuarOfAt.guar_of (P := P)).trans guarAt_sep))⟩

/-- A conjunction guarantees the conjunction of the guarantees of its sides. -/
instance guarOfAt_and (T₁ T₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt β d s P T₁]
    [GuarOfAt β d s Q T₂] : GuarOfAt β d s iprop(P ∧ Q) (T₁ ∧ₜ T₂) :=
  ⟨(GuarOfAt.guar_of (P := Q)).trans
    (wand_entails ((GuarOfAt.guar_of (P := P)).trans guarAt_and))⟩

/-- A disjunction guarantees the disjunction of the guarantees of its sides. -/
instance guarOfAt_or (T₁ T₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt β d s P T₁]
    [GuarOfAt β d s Q T₂] : GuarOfAt β d s iprop(P ∨ Q) (T₁ ∨ₜ T₂) :=
  ⟨(GuarOfAt.guar_of (P := Q)).trans
    (wand_entails ((GuarOfAt.guar_of (P := P)).trans guarAt_or))⟩

/-- An implication from a pure fact guarantees the implication from its atom. -/
instance guarOfAt_imp (φ : Prop) (T : TrProp (EventCfg Expr State Event)) [GuarOfAt β d s P T] :
    GuarOfAt β d s iprop(⌜φ⌝ → P) (⌜φ⌝ₜ →ₜ T) :=
  ⟨GuarOfAt.guar_of.trans (guarAt_imp φ)⟩

/-- A universal quantification guarantees the universal property of the guarantees. -/
instance guarOfAt_forall {X : Type u} (P : X → iProp B GF)
    (T : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOfAt β d s (P x) (T x)] :
    GuarOfAt β d s iprop(∀ x, P x) (TrProp.forall T) :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (guarAt_forall P T)⟩

/-- The persistent part of a resource guarantees what the resource does. -/
instance guarOfAt_persistently (T : TrProp (EventCfg Expr State Event)) [GuarOfAt β d s P T] :
    GuarOfAt β d s iprop(□ P) T :=
  ⟨GuarOfAt.guar_of.trans guarAt_persistently⟩

/-- A big separating conjunction over a list guarantees the guarded family of the guarantees of
its elements. -/
instance guarOfAt_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → iProp B GF)
    (T : Nat → A → TrProp (EventCfg Expr State Event)) [h : ∀ k x, GuarOfAt β d s (Φ k x) (T k x)] :
    GuarOfAt β d s iprop([∗list] k ↦ x ∈ l, Φ k x) (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ T k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans (guarAt_bigSepL l Φ T)⟩

/-- A big separating conjunction over a map guarantees the guarded family of the guarantees of
its elements. -/
instance guarOfAt_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → iProp B GF) (T : K → V → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, GuarOfAt β d s (Φ k x) (T k x)] :
    GuarOfAt β d s iprop([∗map] k ↦ x ∈ m, Φ k x) (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ T k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).guar_of).trans (guarAt_bigSepM m Φ T)⟩

/-- A big separating conjunction over a set guarantees the guarded family of the guarantees of
its elements. -/
instance guarOfAt_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → iProp B GF)
    (T : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, GuarOfAt β d s (Φ x) (T x)] :
    GuarOfAt β d s iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ T x)) :=
  ⟨(forall_intro fun x => (h x).guar_of).trans (guarAt_bigSepS X Φ T)⟩

end Infer

/-! ## Checking against a target

The instances follow the shape of the target; the fallback is inference
(`intoGuarAt_of_guarOfAt`), and then a part of a separating conjunction that the target leaves
out (`intoGuarAt_sep_drop_left`). -/

section Check
variable {P Q : iProp B GF} {s : Ordinal.{0}}

/-- The true property is guaranteed by every resource, which is then not read: a library that
holds its client's resource states `⌜True⌝ₜ` for it. -/
instance (priority := high) intoGuarAt_true :
    IntoGuarAt β d s P (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guarAt_true⟩

/-- The canonical trace property at the same level is always guaranteed. -/
instance intoGuarAt_canonAt : IntoGuarAt β d s P (TrProp.canonAt β d s P) :=
  ⟨guarAt_canon s P⟩

/-- A pure fact guarantees itself. -/
instance intoGuarAt_pure (φ : Prop) :
    IntoGuarAt β d s (iprop(⌜φ⌝) : iProp B GF) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guarAt_pure φ⟩

/-- A separating conjunction, against a conjunction. -/
instance intoGuarAt_sep (T₁ T₂ : TrProp (EventCfg Expr State Event)) [IntoGuarAt β d s P T₁]
    [IntoGuarAt β d s Q T₂] : IntoGuarAt β d s iprop(P ∗ Q) (T₁ ∧ₜ T₂) :=
  ⟨(IntoGuarAt.into_guar (P := Q)).trans
    (wand_entails ((IntoGuarAt.into_guar (P := P)).trans guarAt_sep))⟩

/-- A separating conjunction, against what its right part guarantees: the left part is not read.
Tried last, after the fallback on inference, so that a target that leaves out parts of the
resource is checked against the part it keeps. -/
instance (priority := low - 1) intoGuarAt_sep_drop_left (T : TrProp (EventCfg Expr State Event))
    [IntoGuarAt β d s Q T] : IntoGuarAt β d s iprop(P ∗ Q) T :=
  ⟨IntoGuarAt.into_guar.trans guarAt_sep_drop_left⟩

/-- A separating conjunction, against what its left part guarantees, as
`intoGuarAt_sep_drop_left`. -/
instance (priority := low - 1) intoGuarAt_sep_drop_right (T : TrProp (EventCfg Expr State Event))
    [IntoGuarAt β d s P T] : IntoGuarAt β d s iprop(P ∗ Q) T :=
  ⟨IntoGuarAt.into_guar.trans guarAt_sep_drop_right⟩

/-- A conjunction, against a conjunction. -/
instance intoGuarAt_and (T₁ T₂ : TrProp (EventCfg Expr State Event)) [IntoGuarAt β d s P T₁]
    [IntoGuarAt β d s Q T₂] : IntoGuarAt β d s iprop(P ∧ Q) (T₁ ∧ₜ T₂) :=
  ⟨(IntoGuarAt.into_guar (P := Q)).trans
    (wand_entails ((IntoGuarAt.into_guar (P := P)).trans guarAt_and))⟩

/-- A disjunction, against a disjunction. -/
instance intoGuarAt_or (T₁ T₂ : TrProp (EventCfg Expr State Event)) [IntoGuarAt β d s P T₁]
    [IntoGuarAt β d s Q T₂] : IntoGuarAt β d s iprop(P ∨ Q) (T₁ ∨ₜ T₂) :=
  ⟨(IntoGuarAt.into_guar (P := Q)).trans
    (wand_entails ((IntoGuarAt.into_guar (P := P)).trans guarAt_or))⟩

/-- An implication from a pure fact, against the implication from its atom. -/
instance intoGuarAt_imp (φ : Prop) (T : TrProp (EventCfg Expr State Event))
    [IntoGuarAt β d s P T] : IntoGuarAt β d s iprop(⌜φ⌝ → P) (⌜φ⌝ₜ →ₜ T) :=
  ⟨IntoGuarAt.into_guar.trans (guarAt_imp φ)⟩

/-- A universal quantification, against a universal property. -/
instance intoGuarAt_forall {X : Type u} (P : X → iProp B GF)
    (T : X → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt β d s (P x) (T x)] :
    IntoGuarAt β d s iprop(∀ x, P x) (TrProp.forall T) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_forall P T)⟩

/-- The persistent part of a resource, against what the resource guarantees. -/
instance intoGuarAt_persistently (T : TrProp (EventCfg Expr State Event))
    [IntoGuarAt β d s P T] : IntoGuarAt β d s iprop(□ P) T :=
  ⟨IntoGuarAt.into_guar.trans guarAt_persistently⟩

/-- A finally target, as the until of `⌜True⌝ₜ` (`◇ₜ` is not unfolded by instance search). -/
instance intoGuarAt_eventually (T : TrProp (EventCfg Expr State Event))
    [IntoGuarAt β d s P (⌜True⌝ₜ Uₜ T)] : IntoGuarAt β d s P (◇ₜ T) :=
  ⟨IntoGuarAt.into_guar (T := ⌜True⌝ₜ Uₜ T)⟩

/-- A state fact guarantees its state atom. -/
instance intoGuarAt_stateFact (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    IntoGuarAt β d s P (TrProp.state φ) :=
  ⟨guarAt_stateFact P φ⟩

/-- A fact about the state and the events so far guarantees its atom. -/
instance intoGuarAt_stateEventsFact (φ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFact P φ] : IntoGuarAt β d s P (TrProp.stateEvents φ) :=
  ⟨guarAt_stateEventsFact P φ⟩

/-- A big separating conjunction over a list, against the guarded family of its elements. -/
instance intoGuarAt_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → iProp B GF)
    (T : Nat → A → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, IntoGuarAt β d s (Φ k x) (T k x)] :
    IntoGuarAt β d s iprop([∗list] k ↦ x ∈ l, Φ k x)
      (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ T k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guarAt_bigSepL l Φ T)⟩

/-- A big separating conjunction over a map, against the guarded family of its elements. -/
instance intoGuarAt_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → iProp B GF) (T : K → V → TrProp (EventCfg Expr State Event))
    [h : ∀ k x, IntoGuarAt β d s (Φ k x) (T k x)] :
    IntoGuarAt β d s iprop([∗map] k ↦ x ∈ m, Φ k x)
      (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ T k x)) :=
  ⟨(forall_intro fun k => forall_intro fun x => (h k x).into_guar).trans
    (guarAt_bigSepM m Φ T)⟩

/-- A big separating conjunction over a set, against the guarded family of its elements. -/
instance intoGuarAt_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → iProp B GF)
    (T : A → TrProp (EventCfg Expr State Event)) [h : ∀ x, IntoGuarAt β d s (Φ x) (T x)] :
    IntoGuarAt β d s iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ T x)) :=
  ⟨(forall_intro fun x => (h x).into_guar).trans (guarAt_bigSepS X Φ T)⟩

end Check

/-! ## The tokens over labels

A token registered at the level `s` is read at a level `t` above it; the comparison is found by
instance search (`RankLe (Rank.succ s) t`, that is `s < t`). An until over a label has no
instance: its guarantee (`guarAt_untilIGuar`) needs the equation of the decoder at its label,
which instance search cannot find; at a level, `guarOfAt_untilI` reads it. A done until holds its
right formula, read at the level of the guarantee. -/

section Tokens
variable {s t : Ordinal.{0}} {N : Namespace} {c : Label Ordinal.{2} B GF U} {k : OblId}
  {Q : iProp B GF}

/-- A registered always guarantees the always of its property at a level above its own. -/
instance guarOfAt_alwaysIGuarAt (T : TrProp (EventCfg Expr State Event))
    [hst : RankLe (Rank.succ s) t] : GuarOfAt β d t (alwaysIGuarAt s N c T) (□ₜ T) :=
  ⟨guarAt_alwaysIGuarAt (Rank.succ_le_iff.mp hst.le)⟩

/-- A registered always, against the always of its property. -/
instance intoGuarAt_alwaysIGuarAt (T : TrProp (EventCfg Expr State Event))
    [hst : RankLe (Rank.succ s) t] : IntoGuarAt β d t (alwaysIGuarAt s N c T) (□ₜ T) :=
  ⟨guarAt_alwaysIGuarAt (Rank.succ_le_iff.mp hst.le)⟩

/-- A done until is inferred as the finally of what its right formula guarantees. -/
instance guarOfAt_untilIDone (T₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt β d t Q T₂] :
    GuarOfAt β d t (untilIDone k Q) (◇ₜ T₂) :=
  ⟨GuarOfAt.guar_of.trans (guarAt_untilIDone (Ordinal.le_refl t) ⌜True⌝ₜ)⟩

/-- A done until, against an until with any left property. -/
instance intoGuarAt_untilIDone (T₁ T₂ : TrProp (EventCfg Expr State Event))
    [IntoGuarAt β d t Q T₂] : IntoGuarAt β d t (untilIDone k Q) (T₁ Uₜ T₂) :=
  ⟨IntoGuarAt.into_guar.trans (guarAt_untilIDone (Ordinal.le_refl t) T₁)⟩

end Tokens

/-! ## Raising the level of an instance -/

section Mono
variable {s t : Ordinal.{0}} {P : iProp B GF} {T : TrProp (EventCfg Expr State Event)}

/-- An instance at the level `s` holds at every level above `s`. -/
theorem GuarOfAt.mono_level [hst : RankLe s t] (h : GuarOfAt β d s P T) : GuarOfAt β d t P T :=
  ⟨h.guar_of.trans (guarAt_mono_level hst.le)⟩

/-- An instance at the level `s` holds at every level above `s`. -/
theorem IntoGuarAt.mono_level [hst : RankLe s t] (h : IntoGuarAt β d s P T) :
    IntoGuarAt β d t P T :=
  ⟨h.into_guar.trans (guarAt_mono_level hst.le)⟩

end Mono

/-! ## Reading the inferred property -/

section Read

/-- The trace property inferred for `P` at `s`: it reduces to a closed term that does not mention
the instance of `GuarOfAt`. -/
abbrev TrProp.inferredAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (P : iProp B GF) {T : TrProp (EventCfg Expr State Event)}
    [GuarOfAt β d s P T] : TrProp (EventCfg Expr State Event) :=
  T

/-- `P` guarantees the trace property inferred for it. -/
theorem guarAt_inferred (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (P : iProp B GF) {T : TrProp (EventCfg Expr State Event)}
    [GuarOfAt β d s P T] : ⊢ guarAt β d s P (TrProp.inferredAt β d s P (T := T)) :=
  GuarOfAt.guar_of

end Read

end General

/-! ## A constant family -/

/-- `F` is the constant family of `a`. A class for instance search, as Iris-Lean's `IsCons`: its
instance matches `F` with a constant function. -/
class IsConst {K : Sort u} {α : Sort v} (F : K → α) (a : outParam α) : Prop where
  /-- Every value of the family is `a`. -/
  is_const : ∀ k, F k = a

/-- A constant function is constant. -/
instance isConst_const {K : Sort u} {α : Sort v} (a : α) : IsConst (fun _ : K => a) a :=
  ⟨fun _ => rfl⟩

/-! ## At a level

Under the bound of a level `L` and at its decoder at a knowledge `G`. A formula reads the meanings
of its codes (`Code.Means`) at every knowledge, at its own level `s`, and is read at a level `t`
above it (`Level.guar_alwaysI_valid`, `Level.guar_untilI_valid`, `Level.guar_finallyI_valid`); an
always registered with a chosen property reads that property (`Level.guar_alwaysIAs`).
The meaning of a code with no syntax to read, as a stored code `p.pred G`, guarantees the
canonical property of the code (`Level.guarAt_canon`); against the canonical property of a code
as target, the meaning of the code, written `P G` with `[p.Means P]`, is checked by the same rule.

Inference reads the meaning at every knowledge `G'` as a function `F G'` of the knowledge, and
asks that `F` not depend on it (`IsConst`): the content is read once. Instance search does not
return a property found under the binder of `G'` in a variable outside it while the implicit
arguments of the property (the language, the model) are still to be found, which is the case of
`L.canon s p`; once `F` is found, `IsConst` matches it with a constant function. -/

section AtLevel
open NoStepIndex.Formula

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {G : L.Know} {s t : Ordinal.{0}} {N : Namespace} {k : OblId} {q : Qp} {p p' : Code L}
  {P Q : L.PredK} {T T₁ T₂ : TrProp (EventCfg Expr State Event)}

/-- The meaning of a code guarantees the canonical property of the code. -/
instance guarOfAt_pred (p : Code L) : GuarOfAt L.bound (L.dec G) s (p.pred G) (L.canon s p) :=
  ⟨L.guarAt_canon s p G⟩

/-- The meaning of a code, against the canonical property of the code at a level not above. -/
instance intoGuarAt_canon {s' : Ordinal.{0}} (p : Code L) [p.Means P] [hs : RankLe s' s] :
    IntoGuarAt L.bound (L.dec G) s (P G) (L.canon s' p) :=
  ⟨(L.guarAt_canon s' p G).trans (guarAt_mono_level hs.le)⟩

/-- An always registered with a trace property is inferred as the always of that property. -/
instance guarOfAt_alwaysIAs [hst : RankLe (Rank.succ s) t] :
    GuarOfAt L.bound (L.dec G) t (L.alwaysIAs s N p T) (□ₜ T) :=
  ⟨Level.guar_alwaysIAs (Rank.succ_le_iff.mp hst.le)⟩

/-- An always registered with a trace property, against the always of that property. -/
instance intoGuarAt_alwaysIAs [hst : RankLe (Rank.succ s) t] :
    IntoGuarAt L.bound (L.dec G) t (L.alwaysIAs s N p T) (□ₜ T) :=
  ⟨Level.guar_alwaysIAs (Rank.succ_le_iff.mp hst.le)⟩

/-- An always is inferred as the always of what the meaning of its code guarantees at its level,
at every knowledge: found as a function `F` of the knowledge that does not depend on it. -/
instance guarOfAt_alwaysI [p.Means P] {F : L.Know → TrProp (EventCfg Expr State Event)}
    [h : ∀ G' : L.Know, GuarOfAt L.bound (L.dec G') s (P G') (F G')] [hF : IsConst F T]
    [hst : RankLe (Rank.succ s) t] : GuarOfAt L.bound (L.dec G) t (L.alwaysI s N p) (□ₜ T) :=
  ⟨Level.guar_alwaysI_valid (Rank.succ_le_iff.mp hst.le) fun G' =>
    hF.is_const G' ▸ (h G').guar_of⟩

/-- An always, against the always of what the meaning of its code guarantees at every
knowledge. -/
instance intoGuarAt_alwaysI [p.Means P]
    [h : ∀ G' : L.Know, IntoGuarAt L.bound (L.dec G') s (P G') T]
    [hst : RankLe (Rank.succ s) t] : IntoGuarAt L.bound (L.dec G) t (L.alwaysI s N p) (□ₜ T) :=
  ⟨Level.guar_alwaysI_valid (Rank.succ_le_iff.mp hst.le) fun G' => (h G').into_guar⟩

section Until
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- An until is inferred as the until of what the meanings of its codes guarantee at its level,
at every knowledge, found as in `guarOfAt_alwaysI`. -/
instance guarOfAt_untilI [p.Means P] [p'.Means Q]
    {F₁ F₂ : L.Know → TrProp (EventCfg Expr State Event)}
    [h₁ : ∀ G' : L.Know, GuarOfAt L.bound (L.dec G') s (P G') (F₁ G')] [hF₁ : IsConst F₁ T₁]
    [h₂ : ∀ G' : L.Know, GuarOfAt L.bound (L.dec G') s (Q G') (F₂ G')] [hF₂ : IsConst F₂ T₂]
    [hst : RankLe (Rank.succ s) t] :
    GuarOfAt L.bound (L.dec G) t (L.untilI s N k q p p') (T₁ Uₜ T₂) :=
  ⟨Level.guar_untilI_valid (Rank.succ_le_iff.mp hst.le)
    (fun G' => hF₁.is_const G' ▸ (h₁ G').guar_of) fun G' => hF₂.is_const G' ▸ (h₂ G').guar_of⟩

/-- An until, against the until of what the meanings of its codes guarantee at every knowledge.
A finally is reducible to an until, so that it is checked by this instance too. -/
instance intoGuarAt_untilI [p.Means P] [p'.Means Q]
    [h₁ : ∀ G' : L.Know, IntoGuarAt L.bound (L.dec G') s (P G') T₁]
    [h₂ : ∀ G' : L.Know, IntoGuarAt L.bound (L.dec G') s (Q G') T₂]
    [hst : RankLe (Rank.succ s) t] :
    IntoGuarAt L.bound (L.dec G) t (L.untilI s N k q p p') (T₁ Uₜ T₂) :=
  ⟨Level.guar_untilI_valid (Rank.succ_le_iff.mp hst.le) (fun G' => (h₁ G').into_guar)
    fun G' => (h₂ G').into_guar⟩

/-- A finally is inferred as the finally of what the meaning of its code guarantees at its level,
at every knowledge, found as in `guarOfAt_alwaysI`. Declared after `guarOfAt_untilI`, so that it
is tried first on a finally. -/
instance guarOfAt_finallyI [p'.Means Q] {F : L.Know → TrProp (EventCfg Expr State Event)}
    [h : ∀ G' : L.Know, GuarOfAt L.bound (L.dec G') s (Q G') (F G')] [hF : IsConst F T]
    [hst : RankLe (Rank.succ s) t] :
    GuarOfAt L.bound (L.dec G) t (L.finallyI s N k q p') (◇ₜ T) :=
  ⟨Level.guar_finallyI_valid (Rank.succ_le_iff.mp hst.le) fun G' =>
    hF.is_const G' ▸ (h G').guar_of⟩

end Until

end AtLevel

/-! ## A check that reports its failure -/

open Lean Elab Tactic Meta in
/-- `guar_check` proves a guarantee `⊢ guarAt β d s P T` by a check (`IntoGuarAt`). When the check
fails, it reports the property inferred for `P` (`GuarOfAt`), whose parts that no instance reads
show as `TrProp.unread`, beside the stated `T`. -/
elab "guar_check" : tactic => do
  try withoutRecover <| evalTactic (← `(tactic| exact IntoGuarAt.into_guar))
  catch _ =>
    evalTactic (← `(tactic| refine GuarOfAt.guar_of.trans (guarAt_weaken ?_)))
    let_expr HasSubset.Subset _ _ T' T := ← instantiateMVars (← getMainTarget)
      | throwError "guar_check: the goal is not a guarantee"
    throwError "the check fails: the resource guarantees{indentExpr T'}\nnot the stated \
      property{indentExpr T}"

end Lantana
