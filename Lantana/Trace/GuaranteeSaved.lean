/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeInfer
public import NoStepIndex.Model.Saved.Saved
public import Lantana.BaseLogic.Ghost.Lib.GhostMap

/-! # Temporal formulas in ghost state

A saved proposition (`NoStepIndex/Model/Saved/Saved.lean`) holds a temporal formula of rank `s`
under a ghost name of rank `s`; stored with its guarantee, the pair guarantees that property by
itself (`savedGuar`). The world needs saved propositions in its ghost state at the ranks
(`GhostIn (GNamed (Over GF.U SavedF)) GF.F`); they are allocated by a basic update. Also a ghost
map of formulas of rank `s` chosen at run time, one per request (`requestMapInv`), whose invariant
guarantees at all times the trace property of every registered request: the requests' names are
ghost, the map is trace-visible. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [StateInterpRank Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-! ## Saved guarantees -/

section Saved
variable [GhostIn (GNamed (Over GF.U SavedF)) GF.F]

/-- The ghost name `γ` of the rank of `P` saves the temporal formula `P`, which guarantees `G`. -/
def savedGuar (γ : GName) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(savedProp InvGS.interp s γ P ∗ (P ⊨ₜ G))

instance savedGuar_persistent (γ : GName) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : Persistent (savedGuar γ P G) := by
  unfold savedGuar; infer_instance

/-- A saved guarantee of a formula of rank `s` has rank `Rank.succ s`. -/
instance savedGuar_hasRank (γ : GName) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [e : RankEq (Rank.succ s) t] (G : TrProp (EventCfg Expr State Event)) :
    HasRank (savedGuar γ P G) t := by
  obtain ⟨rfl⟩ := e
  unfold savedGuar; infer_instance

omit [StateInterpRank Expr State Event GF] in
/-- Allocation at a fresh ghost name of the rank of `P`. -/
theorem savedGuar_alloc (E : CoPset) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ |={E}=> ∃ γ, savedGuar γ P G := by
  have h : ⊢ |==> ∃ γ, savedProp (InvGS.interp (GF := GF)) s γ P := savedProp_alloc_native
  iintro #HG
  imod h with ⟨%γ, #Hγ⟩
  imodintro
  iexists γ
  unfold savedGuar
  iframe Hγ HG

omit [StateInterpRank Expr State Event GF] in
/-- Two saved guarantees at one ghost name of one rank save the same formula, exactly. -/
theorem savedGuar_agree (γ : GName) (P Q : IProp GF) {s : GF.I} [HasRank P s]
    [HasRank Q s] (G G' : TrProp (EventCfg Expr State Event)) :
    savedGuar γ P G ⊢ savedGuar γ Q G' -∗ ⌜P = Q⌝ := by
  unfold savedGuar
  iintro ⟨HP, -⟩ ⟨HQ, -⟩
  iapply savedProp_agree (D := InvGS.interp (GF := GF)) (r := s) (γ := γ)
  iframe HP HQ

omit [GhostIn (GNamed (Over GF.U SavedF)) GF.F] in
/-- A formula packed with its guarantee guarantees that property. -/
theorem guar_packed_sep (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢ iprop((P ⊨ₜ G) ∗ P) ⊨ₜ G :=
  guarAt_packed_sep s P G

theorem guar_savedGuar_sep (γ : GName) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢ iprop(savedGuar γ P G ∗ P) ⊨ₜ G := by
  iapply guar_mono (P := iprop((P ⊨ₜ G) ∗ P)) (Rank.le_succ s) $$ []
  · imodintro
    iintro ⟨H, HP⟩
    unfold savedGuar
    icases H with ⟨-, #HG⟩
    iframe HP HG
  · iapply guar_packed_sep

omit [StateInterpRank Expr State Event GF] [GhostIn (GNamed (Over GF.U SavedF)) GF.F] in
/-- A formula beside its own guarantee at a rank below `s`: inferred and checked at `s` before the
guarantee of a separating conjunction. -/
instance (priority := high) guarOfAt_packed (P : IProp GF) {r s : GF.I} [hr : RankLe r s]
    (G : TrProp (EventCfg Expr State Event)) : GuarOfAt s iprop((P ⊨ₜ[r] G) ∗ P) G :=
  ⟨(guarAt_packed_sep r P G).trans (guarAt_mono_rank hr.le)⟩

omit [StateInterpRank Expr State Event GF] [GhostIn (GNamed (Over GF.U SavedF)) GF.F] in
instance (priority := high) intoGuarAt_packed (P : IProp GF) {r s : GF.I} [RankLe r s]
    (G : TrProp (EventCfg Expr State Event)) : IntoGuarAt s iprop((P ⊨ₜ[r] G) ∗ P) G :=
  ⟨GuarOfAt.guar_of⟩

omit [StateInterpRank Expr State Event GF] in
theorem guarAt_savedGuar_sep (γ : GName) (P : IProp GF) {r s : GF.I} [HasRank P r]
    (hrs : r ≤ s) (G : TrProp (EventCfg Expr State Event)) :
    ⊢ iprop(savedGuar γ P G ∗ P) ⊨ₜ[s] G := by
  have h : iprop(savedGuar γ P G ∗ P) ⊢ iprop((P ⊨ₜ G) ∗ P) := by
    unfold savedGuar
    iintro ⟨⟨-, #HG⟩, HP⟩
    iframe HP HG
  exact ((guarAt_packed_sep r P G).trans (guarAt_of_entails h)).trans (guarAt_mono_rank hrs)

omit [StateInterpRank Expr State Event GF] in
instance (priority := high) guarOfAt_savedGuar (γ : GName) (P : IProp GF) {r s : GF.I}
    [HasRank P r] [hr : RankLe r s] (G : TrProp (EventCfg Expr State Event)) :
    GuarOfAt s iprop(savedGuar γ P G ∗ P) G :=
  ⟨guarAt_savedGuar_sep γ P hr.le G⟩

omit [StateInterpRank Expr State Event GF] in
instance (priority := high) intoGuarAt_savedGuar (γ : GName) (P : IProp GF) {r s : GF.I}
    [HasRank P r] [RankLe r s] (G : TrProp (EventCfg Expr State Event)) :
    IntoGuarAt s iprop(savedGuar γ P G ∗ P) G :=
  ⟨GuarOfAt.guar_of⟩

end Saved

/-! ## A ghost map of temporal formulas -/

/-- Finite maps from requests. -/
abbrev RequestMap (V : Type _) := Std.ExtTreeMap Nat V compare

section RequestMap
variable [GhostIn (GNamed (Over GF.U SavedF)) GF.F] [GhostMapG GF.G Nat GName RequestMap]

/-- The invariant of a ghost map of requests: each registered request `r` has a formula of rank
`s`, which holds and guarantees `G r`. -/
def requestMapInv (s : GF.I) (γm : GName) (G : Nat → TrProp (EventCfg Expr State Event)) :
    IProp GF :=
  iprop(∃ m : RequestMap GName, (γm ↪●MAP m) ∗
    [∗map] r ↦ γ ∈ m, ∃ P : IPropAt GF s, savedGuar γ P.1 (G r) ∗ P.1)

/-- The invariant of a ghost map of formulas of rank `s` has rank `Rank.succ s`. -/
instance requestMapInv_hasRank (s : GF.I) (γm : GName)
    (G : Nat → TrProp (EventCfg Expr State Event)) :
    HasRank (requestMapInv s γm G) (Rank.succ s) := by
  unfold requestMapInv; infer_instance

/-- Inferred: the requests' names are ghost, the map is trace-visible. -/
theorem guar_requestMap (N : Namespace) (s : GF.I) (γm : GName)
    (G : Nat → TrProp (EventCfg Expr State Event)) :
    ⊢ alwaysI (Expr := Expr) (State := State) N (requestMapInv s γm G) ⊨ₜ
      □ₜ (TrProp.exists fun m : RequestMap GName =>
        ⌜True⌝ₜ ∧ₜ ∀ₜ r, ∀ₜ γ, (⌜get? m r = some γ⌝ₜ →ₜ G r)) := by
  refine guar_alwaysI_valid (Rank.lt_succ _) ?_
  unfold requestMapInv
  exact IntoGuarAt.into_guar

/-- Allocation, with no request registered yet: a registered invariant. -/
theorem requestMap_alloc (E : CoPset) (N : Namespace) (s : GF.I)
    (G : Nat → TrProp (EventCfg Expr State Event)) :
    ⊢ |={E}=>m ∃ γm : GName, alwaysI (Expr := Expr) (State := State) N (requestMapInv s γm G) := by
  imod ghost_map_alloc_empty (G := GF.G) (K := Nat) (V := GName)
    (H := RequestMap) with ⟨%γm, Ha⟩
  imod alwaysI_alloc (E := E) (N := N) (P := requestMapInv s γm G) $$ [Ha] with H
  · unfold requestMapInv
    iexists ∅
    iframe Ha
    iapply BigSepM.bigSepM_empty.mpr
    iempintro
  imodintro
  iexists γm
  iexact H

end RequestMap

end Lantana
