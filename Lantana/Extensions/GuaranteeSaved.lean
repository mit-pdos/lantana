/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.TemporalRules
public import Lantana.ProofMode.Guarantee
public import Lantana.Lib.GhostMap
public import NoStepIndex.Model.Ghost.Saved

/-! # Guarantees in ghost state

A resource beside its own guarantee at a lower level is inferred to guarantee it
(`guarOfAt_packed`). At a level, a saved proposition of a rank below the level, read by the
level's reading of the other ranks, holds a proposition together with the validity of its
guarantee at every knowledge; beside the proposition, the pair guarantees that property
(`Level.savedGuar`). A ghost map from keys to the names of saved guarantees, whose invariant holds
a proposition of that rank for each registered key, chosen at run time (`Level.requestMapInv`):
always, it guarantees the property of every registered key; the names and the propositions are
ghost, the map is trace-visible.

## Main statements
`guarOfAt_packed`, `Level.savedGuar`, `Level.savedGuar_alloc`, `Level.savedGuar_agree`,
`Level.guarAt_savedGuar_sep`, `Level.guarOfAt_savedGuar`, `Level.requestMapInv`,
`Level.requestMap_alloc`, `Level.guar_requestMap` -/

@[expose] public noncomputable section

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Iris.Std LawfulPartialMap
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

namespace Lantana

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type}
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}

/-- A resource beside its own guarantee at a lower level, inferred and checked at `t` before the
guarantee of a separating conjunction. -/
instance (priority := high) guarOfAt_packed (P : iProp B GF) {s t : Ordinal.{0}}
    [hst : RankLe s t] (T : TrProp (EventCfg Expr State Event)) :
    GuarOfAt β d t iprop(guarAt β d s P T ∗ P) T :=
  ⟨(guarAt_packed_sep s P T).trans (guarAt_mono_level hst.le)⟩

instance (priority := high) intoGuarAt_packed (P : iProp B GF) {s t : Ordinal.{0}} [RankLe s t]
    (T : TrProp (EventCfg Expr State Event)) : IntoGuarAt β d t iprop(guarAt β d s P T ∗ P) T :=
  ⟨GuarOfAt.guar_of⟩

end Lantana

namespace NoStepIndex
namespace Formula

open Lantana

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] [GhostIn (GNamed (Over (Form S A) SavedF)) GF]
  {r : Ordinal.{2}} {L : Level S A B GF r} {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {r' : Ordinal.{2}} {s t : Ordinal.{0}} {γ : GName} {P Q : iProp B GF}
  {T T' : TrProp (EventCfg Expr State Event)}

/-! ## Saved guarantees -/

variable (L) in
/-- The ghost name `γ` of the rank `r'` saves `P`, which guarantees `T` at the level `s` at every
knowledge of `L`. -/
def Level.savedGuar (r' : Ordinal.{2}) (s : Ordinal.{0}) (γ : GName) (P : iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  iprop(savedProp L.rest r' γ .discard P ∗ ⌜∀ G, ⊢ L.guarAt G s P T⌝)

instance Level.savedGuar_persistent : Persistent (L.savedGuar r' s γ P T) := by
  unfold Level.savedGuar; infer_instance

instance Level.savedGuar_hasRank : HasRank (L.savedGuar r' s γ P T) (Rank.succ r') := by
  unfold Level.savedGuar; infer_instance

/-- Allocation at a fresh ghost name of the rank of `P`. -/
theorem Level.savedGuar_alloc (r' : Ordinal.{2}) (s : Ordinal.{0}) (P : iProp B GF) [HasRank P r']
    (T : TrProp (EventCfg Expr State Event)) (hT : ∀ G, ⊢ L.guarAt G s P T) :
    ⊢ |==> ∃ γ, L.savedGuar r' s γ P T := by
  have h : ⊢ |==> ∃ γ, savedProp L.rest r' γ .discard P :=
    savedProp_alloc ⟨.native (repr r' P), (L.rest_native r' _).trans (lift_repr HasRank.fits)⟩
      .discard DFrac.valid_discard
  imod h with ⟨%γ, #Hγ⟩
  imodintro
  iexists γ
  unfold Level.savedGuar
  iframe Hγ
  ipureintro
  exact hT

/-- Two saved guarantees at one ghost name of one rank save the same proposition. -/
theorem Level.savedGuar_agree {s' : Ordinal.{0}} :
    L.savedGuar r' s γ P T ⊢ L.savedGuar r' s' γ Q T' -∗ ⌜P = Q⌝ := by
  unfold Level.savedGuar
  iintro ⟨HP, -⟩ ⟨HQ, -⟩
  iapply savedProp_agree (D := L.rest) (r := r') (γ := γ)
  iframe HP HQ

/-- A saved guarantee beside its proposition guarantees its property at every level above. -/
theorem Level.guarAt_savedGuar_sep (G : L.Know) (hst : s ≤ t) :
    ⊢ L.guarAt G t iprop(L.savedGuar r' s γ P T ∗ P) T := by
  have h : iprop(L.savedGuar r' s γ P T ∗ P) ⊢ iprop(L.guarAt G s P T ∗ P) := by
    unfold Level.savedGuar
    iintro ⟨⟨-, %hT⟩, HP⟩
    iframe HP
    iapply hT
  exact ((guarAt_packed_sep s P T).trans (guarAt_of_entails h)).trans (guarAt_mono_level hst)

instance (priority := high) Level.guarOfAt_savedGuar {G : L.Know} [hst : RankLe s t] :
    GuarOfAt L.bound (L.dec G) t iprop(L.savedGuar r' s γ P T ∗ P) T :=
  ⟨Level.guarAt_savedGuar_sep G hst.le⟩

instance (priority := high) Level.intoGuarAt_savedGuar {G : L.Know} [RankLe s t] :
    IntoGuarAt L.bound (L.dec G) t iprop(L.savedGuar r' s γ P T ∗ P) T :=
  ⟨GuarOfAt.guar_of⟩

/-! ## A ghost map of saved guarantees -/

variable {K : Type} {H : Type → Type} [LawfulFiniteMap H K] [GhostMapIn K GName H B]

variable (L) in
/-- The invariant of a ghost map of requests: each registered key `k` has a proposition that fits
at the rank `r'`, holds, and guarantees `T k` at the level `s`. -/
def Level.requestMapInv (r' : Ordinal.{2}) (s : Ordinal.{0}) (γm : GName)
    (T : K → TrProp (EventCfg Expr State Event)) : iProp B GF :=
  iprop(∃ m : H GName, (γm ↪●MAP m) ∗
    [∗map] k ↦ γ ∈ m, ∃ P : {P : iProp B GF // Fits r' P}, L.savedGuar r' s γ P.1 (T k) ∗ P.1)

instance Level.requestMapInv_hasRank (γm : GName) (T : K → TrProp (EventCfg Expr State Event)) :
    HasRank (L.requestMapInv r' s γm T) (Rank.succ r') := by
  unfold Level.requestMapInv; infer_instance

variable [RankLe (Rank.succ r') r] {N : Namespace}

/-- Inferred: the names and the propositions are ghost, the map is trace-visible. -/
theorem Level.guar_requestMap (G : L.Know) (γm : GName) (T : K → TrProp (EventCfg Expr State Event))
    {s' : Ordinal.{0}} [RankLe s s'] (hst : s' < t) :
    ⊢ L.guarAt G t (L.alwaysI s' N (Code.ofProp (L.requestMapInv r' s γm T)))
      (□ₜ (TrProp.exists fun m : H GName =>
        ⌜True⌝ₜ ∧ₜ ∀ₜ k, ∀ₜ γ, (⌜get? m k = some γ⌝ₜ →ₜ T k))) := by
  refine Level.guar_alwaysI_valid hst fun _ => ?_
  unfold Level.requestMapInv
  exact IntoGuarAt.into_guar

/-- Allocation, with no request registered yet: a registered invariant. -/
theorem Level.requestMap_alloc (G : L.Know) (E : NSet Name) (s' : Ordinal.{0}) (N : Namespace)
    (T : K → TrProp (EventCfg Expr State Event)) :
    ⊢ L.mupdAt G E E (∃ γm : GName, L.alwaysI s' N (Code.ofProp (L.requestMapInv r' s γm T))) := by
  imod ghostMap_alloc_empty (B := B) (GF := GF) (K := K) (V := GName) (H := H) with ⟨%γm, Ha⟩
  imod Level.alwaysI_alloc (G := G) (E := E) s' N (Code.ofProp (L.requestMapInv r' s γm T))
    $$ [Ha] with Hinv
  · unfold Level.requestMapInv
    iexists ∅
    iframe Ha
    iapply BigSepM.bigSepM_empty.mpr
    iempintro
  iexists γm
  iexact Hinv

end Formula
end NoStepIndex
