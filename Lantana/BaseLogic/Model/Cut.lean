/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.MUpd
public import NoStepIndex.Tower.Cut

/-! # The model updates over a cut domain

`M.cut b` is the ghost state of the model `M` with the invariant domain cut at `b`. Over it the
model updates `mupd`, `mprog`, `mcrash` and `mphys` fit at every rank `t ≥ b` at which their
postcondition fits (`fits_mupd_cut`, …; the instances `mupd_cut_hasRank`, …), so they can be
stored in an invariant, and they lift to every domain that contains the cut (`mupd_lift_cut`, …).
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Fairness.FairnessAssumption (CounterMove)

variable {GF : WorldSig} {Idx : Type}

/-- The ghost state of the model with the invariant domain cut at `b`. -/
@[instance_reducible] def ModelGS.cut (M : ModelGS Idx GF) (b : GF.I) : ModelGS Idx GF where
  toInvGS := M.toInvGS.cut b
  toOSatGS := M.toOSatGS
  toOWitGS := M.toOWitGS
  toOForestGS := M.toOForestGS
  toMHistGS := M.toMHistGS
  toOFairGS := M.toOFairGS

namespace ModelGS

variable (M : ModelGS Idx GF) (b : GF.I)

@[simp] theorem cut_toInvGS : (M.cut b).toInvGS = M.toInvGS.cut b := rfl

theorem cut_dom : (M.cut b).toInvGS.dom = NoStepIndex.cut b := rfl

@[simp] theorem cut_toOSatGS : (M.cut b).toOSatGS = M.toOSatGS := rfl

@[simp] theorem cut_toOWitGS : (M.cut b).toOWitGS = M.toOWitGS := rfl

@[simp] theorem cut_toOForestGS : (M.cut b).toOForestGS = M.toOForestGS := rfl

@[simp] theorem cut_toMHistGS : (M.cut b).toMHistGS = M.toMHistGS := rfl

@[simp] theorem cut_toOFairGS : (M.cut b).toOFairGS = M.toOFairGS := rfl

end ModelGS

/-- Every cut is in the full domain. -/
theorem FullDomain.cut_subset_dom [G : InvGS GF] [FullDomain GF] (b : GF.I) :
    NSet.Subset (NoStepIndex.cut b) G.dom :=
  fun k _ => FullDomain.mem k

namespace Model

variable [M : ModelGS Idx GF] {b t : GF.I}

/-- The model interpretation does not depend on the domain. -/
theorem modelInterp_cut (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    (letI := M.cut b; modelInterp (GF := GF) h i Ω W FW n tc crashed) =
      modelInterp h i Ω W FW n tc crashed :=
  rfl

/-! ## Ranks -/

private theorem fits_zero {X : IProp GF} [HasRank X Rank.zero] : Fits t X :=
  HasRank.fits_of_le (Rank.zero_le t)

/-- A fancy update over the cut at `b` fits at every rank `t ≥ b` at which its postcondition
fits. -/
theorem fits_fupd_cut {E₁ E₂ : CoPset} {P : IProp GF} (hb : b ≤ t) (hP : Fits t P) :
    Fits t (letI := M.cut b; iprop(|={E₁,E₂}=> P)) := by
  haveI : HasRank P t := ⟨hP⟩
  haveI : RankEq (Rank.max b t) t :=
    ⟨Rank.le_antisymm (Rank.max_le hb Rank.le_rfl) (Rank.le_max_right b t)⟩
  exact HasRank.fits

/-- The body of the model update over the cut at `b` preserves fitting at `t ≥ b`. -/
theorem fits_mupdPre_cut (hb : b ≤ t) (n : Nat) (X : IProp GF → IProp GF)
    (hX : ∀ Q, Fits t Q → Fits t (X Q)) {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := M.cut b; mupdPre n X P) := by
  unfold mupdPre
  exact (fits_fupd_cut hb hP).or <| Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    fits_zero.wand <| fits_fupd_cut hb <| Fits.exists fun _ => Fits.exists fun _ =>
    (fits_pure _ _).sep <| Fits.forall fun _ => Fits.forall fun _ =>
    (fits_pure _ _).wand <| fits_fupd_cut hb <| fits_zero.sep (hX P hP)

theorem fits_mupd_cut (hb : b ≤ t) (n : Nat) {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := M.cut b; mupd n P) :=
  fits_lfp_of (fun Q => Fits t Q) (letI := M.cut b; mupdPre_monoPred n)
    (fun X hX _ hQ => fits_mupdPre_cut hb n X hX hQ) hP

theorem fits_mprog_cut (hb : b ≤ t) (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) (i : ThreadId) {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := M.cut b; mprog n tc crashed mv i P) := by
  unfold mprog
  exact Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => fits_zero.wand <| fits_fupd_cut hb <| Fits.exists fun _ =>
    (fits_pure _ _).sep <| Fits.forall fun _ => Fits.forall fun _ =>
    (fits_pure _ _).wand <| fits_fupd_cut hb <| fits_zero.sep hP

theorem fits_mcrash_cut (hb : b ≤ t) (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := M.cut b; mcrash n tc crashed₁ crashed₂ P) := by
  unfold mcrash
  exact Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => fits_zero.wand <| fits_fupd_cut hb <|
    fits_zero.sep hP

theorem fits_mphys_cut (hb : b ≤ t) (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    {P : IProp GF} (hP : Fits t P) :
    Fits t (letI := M.cut b; mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) := by
  unfold mphys
  exact Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => fits_zero.wand <| fits_fupd_cut hb <|
    fits_zero.sep <| fits_mupd_cut hb n₂ <| fits_mcrash_cut hb n₂ tc₂ _ _ hP

section HasRank

variable {r : GF.I} {P : IProp GF} [HasRank P r] [e : RankEq (Rank.max b r) t]

omit M in
private theorem le_fits_of_rankEq (P : IProp GF) (r : GF.I) [HasRank P r]
    [e : RankEq (Rank.max b r) t] : b ≤ t ∧ Fits t P :=
  ⟨e.eq ▸ Rank.le_max_left b r, HasRank.fits_of_le (e.eq ▸ Rank.le_max_right b r)⟩

instance mupd_cut_hasRank {n : Nat} : HasRank (letI := M.cut b; mupd n P) t :=
  have h := le_fits_of_rankEq (b := b) P r
  ⟨fits_mupd_cut h.1 n h.2⟩

instance mprog_cut_hasRank {n tc : Nat} {crashed : ThreadId → Prop} {mv : Idx → CounterMove}
    {i : ThreadId} : HasRank (letI := M.cut b; mprog n tc crashed mv i P) t :=
  have h := le_fits_of_rankEq (b := b) P r
  ⟨fits_mprog_cut h.1 n tc crashed mv i h.2⟩

instance mcrash_cut_hasRank {n tc : Nat} {crashed₁ crashed₂ : ThreadId → Prop} :
    HasRank (letI := M.cut b; mcrash n tc crashed₁ crashed₂ P) t :=
  have h := le_fits_of_rankEq (b := b) P r
  ⟨fits_mcrash_cut h.1 n tc crashed₁ crashed₂ h.2⟩

instance mphys_cut_hasRank {n₁ n₂ tc₁ tc₂ : Nat} {crashed₁ crashed₂ : ThreadId → Prop} :
    HasRank (letI := M.cut b; mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) t :=
  have h := le_fits_of_rankEq (b := b) P r
  ⟨fits_mphys_cut h.1 n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ h.2⟩

end HasRank

/-! ## Lifting a cut -/

section Lift

variable (hb : NSet.Subset (NoStepIndex.cut b) M.toInvGS.dom)
include hb

private theorem fupd_empty_lift_cut {P : IProp GF} :
    (letI := M.cut b; iprop(|={∅}=> P)) ⊢ |={∅}=> P :=
  fupd_lift_cut M.toInvGS hb Iris.Std.LawfulSet.subset_refl

theorem mupdPre_lift_cut (n : Nat) (X : IProp GF → IProp GF) (P : IProp GF) :
    (letI := M.cut b; mupdPre n X P) ⊢ mupdPre n X P := by
  unfold mupdPre
  exact or_mono (fupd_empty_lift_cut hb) <| forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right <| (fupd_empty_lift_cut hb).trans <| fupd_mono <|
    exists_mono fun _ => exists_mono fun _ => sep_mono_right <| forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right (fupd_empty_lift_cut hb)

theorem mupd_lift_cut (n : Nat) (P : IProp GF) : (letI := M.cut b; mupd n P) ⊢ mupd n P :=
  lfp_ind (X := mupd n) (fun Q => (mupdPre_lift_cut hb n (mupd n) Q).trans (mupd_unfold n Q).2) P

theorem mprog_lift_cut (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : IProp GF) :
    (letI := M.cut b; mprog n tc crashed mv i P) ⊢ mprog n tc crashed mv i P := by
  unfold mprog
  exact forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right <| (fupd_empty_lift_cut hb).trans <| fupd_mono <|
    exists_mono fun _ => sep_mono_right <| forall_mono fun _ => forall_mono fun _ =>
    wand_mono_right (fupd_empty_lift_cut hb)

theorem mcrash_lift_cut (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF) :
    (letI := M.cut b; mcrash n tc crashed₁ crashed₂ P) ⊢ mcrash n tc crashed₁ crashed₂ P := by
  unfold mcrash
  exact forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right (fupd_empty_lift_cut hb)

theorem mphys_lift_cut (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P : IProp GF) :
    (letI := M.cut b; mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  unfold mphys
  exact forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right <| (fupd_empty_lift_cut hb).trans <| fupd_mono <|
    sep_mono_right <| (mupd_lift_cut hb n₂ _).trans (mupd_mono (mcrash_lift_cut hb _ _ _ _ P))

end Lift

end Model

end Lantana
