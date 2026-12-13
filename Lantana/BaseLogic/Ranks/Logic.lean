/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Mask.CoPset
public import NoStepIndex.Model.Ghost.Own
public import NoStepIndex.Model.InvTower.Registry

/-! # The tower of worlds, a model of the logic

The propositions `NoStepIndex.IProp I (GRes G) F` of the tower whose base is the ghost resource
of the cameras `G`: ownership of the ghost state is `ownBase` (`Tower.instGhostG`); with the
registry of invariants of the tower (`InvIn F U`), a name `(r, i)` has the local name `i`
(`Tower.instLogicG`), and masked updates are sound at a decoder chosen after a basic update
(`Tower.instSoundG`). -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI NoStepIndex ORA Ghost

universe u

namespace Tower

variable {I : Type u} [Rank I] {G : GSig.{u}} {F : Type u → Type u} [∀ X, UCMRA (F X)]

/-- Ownership of the ghost state of the tower is ownership of its base. -/
instance instGhostG : GhostG (NoStepIndex.IProp I (GRes G) F) G where
  ownG := ownBase
  ownG_op := ownBase_op
  ownG_valid := ownBase_valid
  ownG_ord_mono h := Pred.ownM_ord_mono (World.base_ord_mono h)
  ownG_updateP h := (ownBase_updV (UpdV.of_updateP h)).trans
    (BIUpdate.mono (exists_mono fun _ => persistent_and_sep_mp))
  ownG_unit := ownBase_unit
  ownG_persistent := inferInstance

variable {U : Type u → Type u} [InvIn F U]

/-- The tower with its registry of invariants: a name `(r, i)` has the local name `i`, and admits
the labels of rank `r`. -/
instance instLogicG : LogicG (NoStepIndex.IProp I (GRes G) F) G (IName I) (Label I (GRes G) F U)
    where
  toGhostG := instGhostG
  toBUpdPure := inferInstance
  toBIPersistentlyForall := inferInstance
  toRegistry := instRegistry
  localName k := Pos.ofNat k.2
  localName_fresh c N l := by
    obtain ⟨i, hi, hN⟩ := Mask.localNames_fresh N (l.map Prod.snd)
    exact ⟨(c.1, i), fun h => hi (List.mem_map.mpr ⟨_, h, rfl⟩), hN, rfl⟩

/-- Masked updates of the tower are sound, at a decoder chosen after a basic update: the initial
world holds the pending cells and the enabled tokens beside the ghost resource. -/
instance instSoundG : SoundG (NoStepIndex.IProp I (GRes G) F) where
  fupd_soundness_dec_late hb h := fupd_soundness_dec_late_of_holds ⟨_, initW_holds hb⟩ h

end Tower

end Lantana
