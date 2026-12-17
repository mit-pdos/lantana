/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import NoStepIndex.Model.Tower.Floor
public import NoStepIndex.Model.Tower.HasRank

/-! # The floor of a proposition, in the proof mode

What the floored task of the task queue (`Task.isTask`, `Lantana/HeapLang/Examples/Task.lean`)
uses: `floor s P` has the rank `s` (`floor_hasRank`), and in the proof mode it is a modality
(`modalityFloor`): `imodintro` on a goal `floor s Q` asks that every hypothesis fit below `s`
(`FitsBelow`), and `imod` strips the floor of a hypothesis. A floor written by the user is not the
normal form of stored code, which is a known claim (`Task.isKnownTask`). The floor of a persistent
proposition is persistent (`floor_persistent`). See `docs/program-logic.md`, §2.3. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI ORA Iris.ProofMode NoStepIndex

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

instance floor_hasRank {s : I} {P : NoStepIndex.IProp I B GF} : HasRank (floor s P) s :=
  ⟨fits_floor⟩

/-- `P` fits at `s`, found by instance search: the condition of the introduction rule of the
floor modality on the hypotheses of the context. -/
class FitsBelow (s : I) (P : NoStepIndex.IProp I B GF) : Prop where
  /-- `P` fits at `s`. -/
  fits : Fits s P

/-- A proposition fits at every rank above the rank found for it. -/
instance FitsBelow.of_hasRank {r s : I} {P : NoStepIndex.IProp I B GF} [HasRank P r]
    [h : RankLe r s] : FitsBelow s P :=
  ⟨HasRank.fits_of_le h.le⟩

variable {s : I} {P Q : NoStepIndex.IProp I B GF}

instance floor_persistent [Persistent P] : Persistent (floor s P) where
  persistent w hw := by
    obtain ⟨hv, hP⟩ := floor_holds_sect.mp hw
    have hP' := (Pred.persistently_holds.mp (Persistent.persistent (P := P) _ hP)).2
    refine Pred.persistently_holds.mpr ⟨hv, floor_holds_sect.mpr ⟨valid_core hv, ?_⟩⟩
    rwa [proj_core, sect_core]

/-! ## The modality -/

/-- The floor modality of the proof mode: introduced on a context whose hypotheses all fit below
`s`, found by instance search (`FitsBelow`), on both the spatial and the intuitionistic
context. -/
def modalityFloor (s : I) :
    Modality (NoStepIndex.IProp I B GF) (NoStepIndex.IProp I B GF) where
  M := floor s
  action _ := .forall (FitsBelow s)
  spec _ := fun _ hP => floor_intro hP.fits.intuitionisticallyIf .rfl
  emp := floor_intro (fits_emp s) .rfl
  mono := floor_mono
  sep := floor_intro (fits_floor.sep fits_floor) (sep_mono floor_elim floor_elim)

/-- `imodintro` on the goal `floor s Q`. -/
instance fromModal_floor (io : InOut) (s : I) (P : NoStepIndex.IProp I B GF) :
    FromModal io (modalityFloor s) True (floor s P) (floor s P) P where
  from_modal _ := .rfl

/-- `imod H` strips the floor of a hypothesis, keeping it intuitionistic if it was. -/
instance elimModal_floor (p : Bool) (io : InOut) (s : I) (P Q : NoStepIndex.IProp I B GF) :
    ElimModal True p io p (floor s P) P Q Q where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono floor_elim)).trans wand_elim_right

end

end Lantana
