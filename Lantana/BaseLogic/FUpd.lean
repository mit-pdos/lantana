/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.IProp
public import NoStepIndex.Mask.FUpd
public import NoStepIndex.Inv.Plain

/-! # The fancy update

The invariant state of the tower at the world signature `GF` (`NoStepIndex.InvGS`) is split in
two classes: `InvGS GF`, the interpretation of the application labels, which propositions may
depend on, and `InvDomain GF`, the domain of world satisfaction, which only updates and
judgments take, such as the full domain `InvDomain.full`. The instance `InvDomain.invGS` puts
them together for the library; its fancy update `|={E₁,E₂}=> P` has `CoPset` masks.
`FullDomain GF`: every name is in the domain; `InDomain GF r`: the names of rank `r` are. The
laws of `NoStepIndex.Mask` under Iris-Lean's names, the pure facts under updates
(`fupd_pure_keep`, …) and soundness (`fupd_soundness`, and from nothing `fupd_soundness_emp`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

universe u

/-! ## The invariant state -/

export NoStepIndex (Carrier Stratified)

section InvG

/-- The interpretation of the application labels of the world: the part of the invariant
state that propositions depend on. -/
class InvGS (GF : WorldSig.{u}) where
  /-- The interpretation of the application labels. -/
  interp : (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.U r) → IProp GF
  /-- The interpretation is stratified. -/
  [stratified : Stratified interp]

/-- The domain of the invariants that updates may open. -/
class InvDomain (GF : WorldSig.{u}) where
  /-- The names in the domain. -/
  dom : NSet (IName GF.I)

variable {GF : WorldSig.{u}}

/-- The invariant state of the tower at the interpretation and the domain. -/
@[reducible] instance InvDomain.invGS [G : InvGS GF] [D : InvDomain GF] :
    NoStepIndex.InvGS GF.I (GRes GF.G) GF.U :=
  ⟨G.interp, G.stratified, D.dom⟩

/-- The full domain. -/
@[instance_reducible] def InvDomain.full : InvDomain GF := ⟨NSet.univ⟩

/-- Every name is in the domain, as for a closed program. -/
class FullDomain (GF : WorldSig.{u}) [D : InvDomain GF] : Prop where
  /-- Every name is in the domain. -/
  mem : ∀ k, D.dom k

/-- The names of rank `r` are in the domain. -/
class InDomain (GF : WorldSig.{u}) [D : InvDomain GF] (r : GF.I) : Prop where
  /-- Every name of rank `r` is in the domain. -/
  mem : ∀ i, D.dom (r, i)

instance FullDomain.inDomain [InvDomain GF] [FullDomain GF] (r : GF.I) : InDomain GF r :=
  ⟨fun i => FullDomain.mem (GF := GF) (r, i)⟩

instance FullDomain.full : @FullDomain GF InvDomain.full :=
  @FullDomain.mk GF InvDomain.full fun _ => trivial

/-- The library's form of `InDomain`, at the invariant state of the tower. -/
instance InDomain.invGS [InvGS GF] [InvDomain GF] {r : GF.I} [h : InDomain GF r] :
    NoStepIndex.InDomain (InvDomain.invGS (GF := GF)) r :=
  ⟨h.mem⟩

/-- A full domain is `InvDomain.full`. -/
theorem FullDomain.eq_full [D : InvDomain GF] [h : FullDomain GF] : D = InvDomain.full := by
  obtain ⟨dom⟩ := D
  exact congrArg InvDomain.mk (funext fun k => propext ⟨fun _ => trivial, fun _ => h.mem k⟩)

/-- An update at a full domain is the update at `InvDomain.full`. -/
theorem fupd_eq_full [InvGS GF] [InvDomain GF] [FullDomain GF] {E₁ E₂ : CoPset} (P : IProp GF) :
    iprop(|={E₁,E₂}=> P) = (letI : InvDomain GF := InvDomain.full; iprop(|={E₁,E₂}=> P)) := by
  rw [FullDomain.eq_full (GF := GF)]

end InvG

/-! ## The fancy update -/

export NoStepIndex.Mask (fupd_eq fupd_of_bupd fupd_intro fupd_mono fupd_trans
  fupd_mask_intro_subseteq fupd_mask_subseteq fupd_mask_frame_right fupd_mask_intro
  fupd_mask_intro_discard fupd_elim fupd_frame_right fupd_frame_left fupd_wand_left
  fupd_wand_right fupd_sep fupd_mask_weaken fupd_idem fupd_or fupd_and fupd_exist fupd_forall
  fupd_mask_mono fupd_mask_frame fupd_trans_frame bigSepL_fupd bigSepM_fupd bigSepS_fupd
  fupd_soundness fupd_soundness_mask)

section FUpd

variable {GF : WorldSig.{u}} [G : InvGS GF] [D : InvDomain GF] {E E₁ E₂ : CoPset}
  {P R : IProp GF}

/-- Unfold the fancy update. -/
theorem fupd_unfold :
    (|={E₁,E₂}=> P) ⊣⊢ (wsat D.dom (dec G.interp) ∗ Registry.ownE (InvDomain.invGS.mask E₁) -∗
      |==> (wsat D.dom (dec G.interp) ∗ Registry.ownE (InvDomain.invGS.mask E₂) ∗ P)) := .rfl

/-! ## Pure facts under fancy updates -/

/-- A pure fact proved by a fancy update from world satisfaction and the tokens of `E`. -/
theorem fupd_pure_elim {φ : Prop} :
    (|={E}=> ⌜φ⌝) ∗ wsat D.dom (dec G.interp) ∗ Registry.ownE (InvDomain.invGS.mask E) ⊢@{IProp GF}
      ⌜φ⌝ :=
  NoStepIndex.fupd_pure_elim

/-- The hypothetical run: a pure fact proved by a fancy update from `R` holds, and `R` is kept. -/
theorem fupd_pure_keep {φ : Prop} : (R -∗ |={E}=> ⌜φ⌝) ∗ R ⊢ |={E}=> ⌜φ⌝ ∗ R :=
  NoStepIndex.fupd_pure_keep

/-- A family of fancy updates of pure facts is a fancy update of their conjunction. -/
theorem fupd_pure_forall {α : Sort _} {φ : α → Prop} :
    (∀ a, |={E}=> ⌜φ a⌝) ⊢@{IProp GF} |={E}=> ⌜∀ a, φ a⌝ :=
  NoStepIndex.fupd_pure_forall

/-- The hypothetical runs of a family, from one resource `R`, which is kept. -/
theorem fupd_pure_forall_keep {α : Sort _} {φ : α → Prop} :
    (∀ a, R -∗ |={E}=> ⌜φ a⌝) ∗ R ⊢ |={E}=> ⌜∀ a, φ a⌝ ∗ R :=
  NoStepIndex.fupd_pure_forall_keep

end FUpd

/-- Soundness from nothing, as for a closed program: a pure fact proved under a fancy update
from the full mask is true. -/
theorem fupd_soundness_emp (GF : WorldSig.{u}) [InvGS GF] [InvDomain GF] {φ : Prop}
    (h : ⊢@{IProp GF} |={⊤}=> ⌜φ⌝) : φ :=
  fupd_soundness UCMRA.unit_valid (BI.Affine.affine.trans h)

export NoStepIndex (bupd_pure)

end Lantana
