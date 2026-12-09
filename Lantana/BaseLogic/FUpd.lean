/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.IProp
public import NoStepIndex.Mask.FUpd
public import NoStepIndex.Inv.Plain

/-! # The fancy update

`InvGS GF` is the invariant state of the tower at the world signature `GF` (`NoStepIndex.InvGS`:
the interpretation of the application labels and the domain of world satisfaction, the whole
domain `InvGS.full D` or a cut `G.cut b`); its fancy update `|={E₁,E₂}=> P` has `CoPset` masks.
`FullDomain GF`: every rank is in the domain (`InDomain G r`, exported with the lifting of a cut
`fupd_lift_cut`). The laws of `NoStepIndex.Mask` under Iris-Lean's names, the pure facts under
updates (`fupd_pure_keep`, …) and soundness (`fupd_soundness`, and from nothing
`fupd_soundness_emp`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

universe u

/-! ## The invariant state -/

export NoStepIndex (Carrier Stratified InDomain fupd_lift_cut)

namespace InDomain

export NoStepIndex.InDomain (mem full cut_of_lt)

end InDomain

section InvG

/-- The invariant state at the world signature `GF`: the interpretation of the application
labels and the domain of world satisfaction. -/
abbrev InvGS (GF : WorldSig.{u}) := NoStepIndex.InvGS GF.I (GRes GF.G) GF.U

/-- Every rank is in the domain of the invariant state, as for a closed program. -/
class FullDomain (GF : WorldSig.{u}) [G : InvGS GF] : Prop where
  /-- Every name is in the domain. -/
  mem : ∀ k, G.dom k

variable {GF : WorldSig.{u}}

instance FullDomain.inDomain [G : InvGS GF] [FullDomain GF] (r : GF.I) : InDomain G r :=
  ⟨fun i => FullDomain.mem (GF := GF) (r, i)⟩

instance FullDomain.full (D : (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.U r) → IProp GF)
    [Stratified D] : @FullDomain GF (InvGS.full D) :=
  @FullDomain.mk GF (InvGS.full D) fun _ => trivial

end InvG

/-! ## The fancy update -/

export NoStepIndex.Mask (fupd_eq fupd_of_bupd fupd_intro fupd_mono fupd_trans
  fupd_mask_intro_subseteq fupd_mask_subseteq fupd_mask_frame_right fupd_mask_intro
  fupd_mask_intro_discard fupd_elim fupd_frame_right fupd_frame_left fupd_wand_left
  fupd_wand_right fupd_sep fupd_mask_weaken fupd_idem fupd_or fupd_and fupd_exist fupd_forall
  fupd_mask_mono fupd_mask_frame fupd_trans_frame bigSepL_fupd bigSepM_fupd bigSepS_fupd
  fupd_soundness fupd_soundness_mask)

section FUpd

variable {GF : WorldSig.{u}} [G : InvGS GF] {E E₁ E₂ : CoPset} {P R : IProp GF}

/-- Unfold the fancy update. -/
theorem fupd_unfold :
    (|={E₁,E₂}=> P) ⊣⊢ (wsat G.dom (dec G.interp) ∗ Registry.ownE (G.mask E₁) -∗
      |==> (wsat G.dom (dec G.interp) ∗ Registry.ownE (G.mask E₂) ∗ P)) := .rfl

/-! ## Pure facts under fancy updates -/

/-- A pure fact proved by a fancy update from world satisfaction and the tokens of `E`. -/
theorem fupd_pure_elim {φ : Prop} :
    (|={E}=> ⌜φ⌝) ∗ wsat G.dom (dec G.interp) ∗ Registry.ownE (G.mask E) ⊢@{IProp GF} ⌜φ⌝ :=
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
theorem fupd_soundness_emp (GF : WorldSig.{u}) [InvGS GF] {φ : Prop}
    (h : ⊢@{IProp GF} |={⊤}=> ⌜φ⌝) : φ :=
  fupd_soundness UCMRA.unit_valid (BI.Affine.affine.trans h)

export NoStepIndex (bupd_pure)

end Lantana
