/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Mask.CoPset
public import NoStepIndex.Model.Inv.Flat

/-! # The flat model of the logic

`NoStepIndex.Flat.FlatProp (GRes G) K`, the propositions of a flat world (a ghost resource of
the cameras `G` and one registry of invariants with labels `K`), is a model of the logic:
ownership of the ghost state is ownership of the base (`Flat.instGhostG`), a name `i` of the
registry has the local name `Pos.ofNat i` and admits every label (`Flat.instLogicG`), and masked
updates are sound at a decoder chosen after a basic update (`Flat.instSoundG`). It has no
rank. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI NoStepIndex NoStepIndex.Flat ORA Ghost

universe u v

namespace Flat

variable {G : GSig.{u}} {K : Type v}

/-- A non-deterministic update of the base is a basic update of its ownership. -/
theorem ownB_updateP {b : GRes G} {P : GRes G → Prop} (h : b ~~>: P) :
    (ownB b : FlatProp (GRes G) K) ⊢ |==> ∃ b', ⌜P b'⌝ ∗ ownB b' := by
  have hv := UpdateP.discrete_total.mp h
  refine (Pred.bupd_ownM_updateP_of_valid (Φ := fun w => ∃ b', w = (b', unit) ∧ P b')
    fun z hz => ?_).trans (BIUpdate.mono ?_)
  · obtain ⟨b', hb', hv'⟩ := hv z.1 hz.1
    exact ⟨(b', unit), ⟨b', rfl, hb'⟩, hv', hz.2⟩
  · refine exists_elim fun w => pure_elim_left fun ⟨b', e, hb'⟩ => ?_
    subst e
    exact exists_intro_trans b' ((and_intro (pure_intro hb') .rfl).trans persistent_and_sep_mp)

/-- Ownership of the ghost state of the flat world is ownership of its base. -/
instance instGhostG : GhostG (FlatProp (GRes G) K) G where
  ownG := ownB
  ownG_op := ownB_op
  ownG_valid := ownB_valid
  ownG_ord_mono h := Pred.ownM_ord_mono ⟨h, ord_refl _⟩
  ownG_updateP := ownB_updateP
  ownG_unit := ownB_unit
  ownG_persistent := inferInstance

/-- The flat world with its registry: a name `i` has the local name `Pos.ofNat i`, and admits
every label. -/
instance instLogicG : LogicG (FlatProp (GRes G) K) G Nat K where
  toGhostG := instGhostG
  toBUpdPure := inferInstance
  toBIPersistentlyForall := inferInstance
  toRegistry := instRegistry
  localName i := Pos.ofNat i
  localName_fresh _ N l :=
    let ⟨i, hi, hN⟩ := Mask.localNames_fresh N l
    ⟨i, hi, hN, trivial⟩

/-- Masked updates of the flat world are sound, at a decoder chosen after a basic update: the
initial world holds the pending cells and the enabled tokens beside the ghost resource. -/
instance instSoundG : SoundG (FlatProp (GRes G) K) where
  fupd_soundness_dec_late hb h :=
    fupd_soundness_dec_late_of_holds ⟨_, NoStepIndex.Flat.initW_holds hb⟩ h

end Flat

end Lantana
