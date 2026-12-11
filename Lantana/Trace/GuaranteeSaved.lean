/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeInfer
public import Lantana.Trace.GuaranteeAtInfer
public import NoStepIndex.Tower.Saved
public import NoStepIndex.Ghost.Lib.GhostMap

/-! # Temporal formulas in ghost state

A saved proposition names a temporal formula of rank `s` at a name of rank `s`; stored with its
guarantee, the pair guarantees that property by itself (`savedGuar`). The world needs saved labels
(`SavedLabel GF.U`) that its interpretation decodes trivially (`SavedDec`). Also a ghost map of
formulas of rank `s` chosen at run time, one per request (`requestMapInv`), whose invariant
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
variable [SavedLabel GF.U]

/-- `k` names the temporal formula `P`, which guarantees `G`. -/
def savedGuar (k : IName GF.I) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(savedProp k P ∗ (P ⊨ₜ G))

instance savedGuar_persistent (k : IName GF.I) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : Persistent (savedGuar k P G) := by
  unfold savedGuar; infer_instance

/-- A saved guarantee of a formula of rank `s` has rank `Rank.succ s`. -/
instance savedGuar_hasRank (k : IName GF.I) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [e : RankEq (Rank.succ s) t] (G : TrProp (EventCfg Expr State Event)) :
    HasRank (savedGuar k P G) t := by
  obtain ⟨rfl⟩ := e
  unfold savedGuar; infer_instance

omit [StateInterpRank Expr State Event GF] in
/-- Allocation at a fresh name of the rank of `P`, which the domain contains. -/
theorem savedGuar_alloc [SavedDec (InvGS.interp (GF := GF))] [InvDomain GF] (E : CoPset)
    (P : IProp GF) {s : GF.I} [HasRank P s] [InDomain GF s]
    (G : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ |={E}=> ∃ k, savedGuar k P G := by
  have h : ⊢ |={E}=> ∃ k, ⌜nspace s (fun _ => True) k⌝ ∗ savedProp k P :=
    savedProp_alloc (D := InvGS.interp (GF := GF)) exists_not_mem
      (InvDomain.invGS.nspace_subset_dom _)
  iintro #HG
  imod h with ⟨%k, -, #Hk⟩
  imodintro
  iexists k
  unfold savedGuar
  iframe Hk HG

omit [StateInterpRank Expr State Event GF] in
/-- Two saved guarantees at one name save the same formula, exactly. -/
theorem savedGuar_agree (k : IName GF.I) (P Q : IProp GF) {s s' : GF.I} [HasRank P s]
    [HasRank Q s'] (G G' : TrProp (EventCfg Expr State Event)) :
    savedGuar k P G ⊢ savedGuar k Q G' -∗ ⌜P = Q⌝ := by
  unfold savedGuar
  iintro ⟨HP, -⟩ ⟨HQ, -⟩
  iapply savedProp_agree (k := k)
  iframe HP HQ

omit [SavedLabel GF.U] in
/-- A formula packed with its guarantee guarantees that property. -/
theorem guar_packed_sep (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢ iprop((P ⊨ₜ G) ∗ P) ⊨ₜ G :=
  guarAt_packed_sep s P G

theorem guar_savedGuar_sep (k : IName GF.I) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢ iprop(savedGuar k P G ∗ P) ⊨ₜ G := by
  iapply guar_mono (P := iprop((P ⊨ₜ G) ∗ P)) (Rank.le_succ s) $$ []
  · imodintro
    iintro ⟨H, HP⟩
    unfold savedGuar
    icases H with ⟨-, #HG⟩
    iframe HP HG
  · iapply guar_packed_sep

/-- Inferred before the guarantee of a separating conjunction. -/
instance (priority := high) guarOf_packed (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : GuarOf iprop((P ⊨ₜ G) ∗ P) G :=
  ⟨guar_packed_sep P G⟩

instance (priority := high) guarOf_savedGuar (k : IName GF.I) (P : IProp GF) {s : GF.I}
    [HasRank P s] (G : TrProp (EventCfg Expr State Event)) :
    GuarOf iprop(savedGuar k P G ∗ P) G :=
  ⟨guar_savedGuar_sep k P G⟩

omit [StateInterpRank Expr State Event GF] [SavedLabel GF.U] in
/-- A formula beside its own guarantee at a rank below `s`: inferred and checked at `s` before the
guarantee of a separating conjunction. -/
instance (priority := high) guarOfAt_packed (P : IProp GF) {r s : GF.I} [hr : RankLe r s]
    (G : TrProp (EventCfg Expr State Event)) : GuarOfAt s iprop((P ⊨ₜ[r] G) ∗ P) G :=
  ⟨(guarAt_packed_sep r P G).trans (guarAt_mono_rank hr.le)⟩

omit [StateInterpRank Expr State Event GF] [SavedLabel GF.U] in
instance (priority := high) intoGuarAt_packed (P : IProp GF) {r s : GF.I} [RankLe r s]
    (G : TrProp (EventCfg Expr State Event)) : IntoGuarAt s iprop((P ⊨ₜ[r] G) ∗ P) G :=
  ⟨GuarOfAt.guar_of⟩

omit [StateInterpRank Expr State Event GF] in
theorem guarAt_savedGuar_sep (k : IName GF.I) (P : IProp GF) {r s : GF.I} [HasRank P r]
    (hrs : r ≤ s) (G : TrProp (EventCfg Expr State Event)) :
    ⊢ iprop(savedGuar k P G ∗ P) ⊨ₜ[s] G := by
  have h : iprop(savedGuar k P G ∗ P) ⊢ iprop((P ⊨ₜ G) ∗ P) := by
    unfold savedGuar
    iintro ⟨⟨-, #HG⟩, HP⟩
    iframe HP HG
  exact ((guarAt_packed_sep r P G).trans (guarAt_of_entails h)).trans (guarAt_mono_rank hrs)

omit [StateInterpRank Expr State Event GF] in
instance (priority := high) guarOfAt_savedGuar (k : IName GF.I) (P : IProp GF) {r s : GF.I}
    [HasRank P r] [hr : RankLe r s] (G : TrProp (EventCfg Expr State Event)) :
    GuarOfAt s iprop(savedGuar k P G ∗ P) G :=
  ⟨guarAt_savedGuar_sep k P hr.le G⟩

omit [StateInterpRank Expr State Event GF] in
instance (priority := high) intoGuarAt_savedGuar (k : IName GF.I) (P : IProp GF) {r s : GF.I}
    [HasRank P r] [RankLe r s] (G : TrProp (EventCfg Expr State Event)) :
    IntoGuarAt s iprop(savedGuar k P G ∗ P) G :=
  ⟨GuarOfAt.guar_of⟩

end Saved

/-! ## A ghost map of temporal formulas -/

/-- Finite maps from requests. -/
abbrev RequestMap (V : Type _) := Std.ExtTreeMap Nat V compare

section RequestMap
variable [SavedLabel GF.U] [GhostMapG GF.G Nat (IName GF.I) RequestMap]

/-- The invariant of a ghost map of requests: each registered request `r` has a formula of rank
`s`, which holds and guarantees `G r`. -/
def requestMapInv (s : GF.I) (γm : GName) (G : Nat → TrProp (EventCfg Expr State Event)) :
    IProp GF :=
  iprop(∃ m : RequestMap (IName GF.I), (γm ↪●MAP m) ∗
    [∗map] r ↦ k ∈ m, ∃ P : IPropAt GF s, savedGuar k P.1 (G r) ∗ P.1)

/-- The invariant of a ghost map of formulas of rank `s` has rank `Rank.succ s`. -/
instance requestMapInv_hasRank (s : GF.I) (γm : GName)
    (G : Nat → TrProp (EventCfg Expr State Event)) :
    HasRank (requestMapInv s γm G) (Rank.succ s) := by
  unfold requestMapInv; infer_instance

/-- Inferred: the requests' names are ghost, the map is trace-visible. -/
theorem guar_requestMap (N : Namespace) (s : GF.I) (γm : GName)
    (G : Nat → TrProp (EventCfg Expr State Event)) :
    ⊢ alwaysI (Expr := Expr) (State := State) N (requestMapInv s γm G) ⊨ₜ
      □ₜ (TrProp.exists fun m : RequestMap (IName GF.I) =>
        ⌜True⌝ₜ ∧ₜ ∀ₜ r, ∀ₜ k, (⌜get? m r = some k⌝ₜ →ₜ G r)) := by
  refine guar_alwaysI_valid (Rank.lt_succ _) ?_
  unfold requestMapInv
  exact (intoGuar_exists_visible _ _).into_guar

/-- Allocation, with no request registered yet: a registered invariant. -/
theorem requestMap_alloc [InvDomain GF] (E : CoPset) (N : Namespace) (s : GF.I)
    [InDomain GF (Rank.succ s)] (G : Nat → TrProp (EventCfg Expr State Event)) :
    ⊢ |={E}=>m ∃ γm : GName, alwaysI (Expr := Expr) (State := State) N (requestMapInv s γm G) := by
  imod ghost_map_alloc_empty (G := GF.G) (K := Nat) (V := IName GF.I)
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
