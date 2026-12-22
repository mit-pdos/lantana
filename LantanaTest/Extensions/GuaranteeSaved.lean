/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.GuaranteeSaved

/-! # Tests of the guarantees in ghost state

Under any bound at any decoder: a resource beside its own guarantee, under a ghost existential,
inferred. At a level given as a variable, over any language, with saved propositions and a ghost
map of names in the base: a saved guarantee allocated in a model update, its rank, two of one
name agreeing, and one beside its proposition inferred under a ghost existential; a ghost map of
requests allocated as an always, its rank, and its guarantee. See
`Lantana/Extensions/GuaranteeSaved.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Extensions.GuaranteeSaved

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex Formula Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## The general layer -/

section General
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type}
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-- A resource of any rank beside its guarantee at a lower level, under a ghost existential. -/
example (s t : Ordinal.{0}) [RankLe s t] (T : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d t iprop(∃ P : iProp B GF, guarAt β d s P T ∗ P) T :=
  IntoGuarAt.into_guar

end General

/-! ## At a level -/

section AtLevel
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] [GhostIn (GNamed (Over (Form S A) SavedF)) GF]
  {r : Ordinal.{2}} {L : Level S A B GF r} [GhostMapIn Nat GName NatMap B]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  (G : L.Know) (E : NSet Name) (N : Namespace) {r' : Ordinal.{2}} {s t : Ordinal.{0}}
  {T : TrProp (EventCfg Expr State Event)}

/-- A saved guarantee of a state fact, allocated in a model update. -/
example (P : iProp B GF) [HasRank P r'] (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    ⊢ L.mupdAt G E E (∃ γ, L.savedGuar r' s γ P (TrProp.state φ)) := by
  imod Level.savedGuar_alloc r' s P (TrProp.state φ) (fun _ => guarAt_stateFact P φ) with H
  iexact H

/-- It has the rank above that of its proposition. -/
example (γ : GName) (P : iProp B GF) : HasRank (L.savedGuar r' s γ P T) (Rank.succ r') :=
  inferInstance

/-- Two saved guarantees of one name save one proposition. -/
example (γ : GName) (P Q : iProp B GF) :
    L.savedGuar r' s γ P T ∗ L.savedGuar r' t γ Q T ⊢ ⌜P = Q⌝ := by
  iintro ⟨HP, HQ⟩
  iapply Level.savedGuar_agree $$ HP HQ

/-- One beside its proposition, under a ghost existential over the name, inferred at a higher
level. -/
example (P : iProp B GF) [RankLe s t] :
    ⊢ L.guarAt G t iprop(∃ γ, L.savedGuar r' s γ P T ∗ P) T :=
  IntoGuarAt.into_guar

variable (T : Nat → TrProp (EventCfg Expr State Event))

/-- A ghost map of requests has the rank above that of its propositions. -/
example (γm : GName) : HasRank (L.requestMapInv (H := NatMap) r' s γm T) (Rank.succ r') :=
  inferInstance

variable [RankLe (Rank.succ r') r]

/-- It is allocated as an always, with no request yet. -/
example : ⊢ L.mupdAt G E E
    (∃ γm, L.alwaysI 2 N (Code.ofProp (L.requestMapInv (H := NatMap) r' 1 γm T))) :=
  Level.requestMap_alloc G E 2 N T

/-- Its guarantee at a higher level: at every position, the property of each registered
request. -/
example (γm : GName) {s' : Ordinal.{0}} [RankLe s s'] (hst : s' < t) :
    ⊢ L.guarAt G t (L.alwaysI s' N (Code.ofProp (L.requestMapInv (H := NatMap) r' s γm T)))
      (□ₜ (TrProp.exists fun m : NatMap GName =>
        ⌜True⌝ₜ ∧ₜ ∀ₜ k, ∀ₜ γ, (⌜get? m k = some γ⌝ₜ →ₜ T k))) :=
  Level.guar_requestMap G γm T hst

end AtLevel

end LantanaTest.Extensions.GuaranteeSaved

end
