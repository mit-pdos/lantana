/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Update
public import NoStepIndex.Model.Inv.Fits
public import NoStepIndex.Model.Tower.FitsFix

/-! # The model update fits under a bound

Every cell and predicate of the model has the rank zero (its instance is beside its definition),
so the rounds of the model observe only the world below any rank `m` at which their masked
updates fit: under the bound `.rank b`, at a decoder that fits below `b`, for `b ≤ m` and
`m` above zero, as for the package's `fits_fupd_of_le`. The model update, a least fixed point,
fits at `m` because its body preserves fitting at `m` (`fits_lfp_on`).

## Main statements
`fits_mupdBase_of_le`, `fits_mprog_of_le`, `fits_mphys_of_le`, `mupdBase_hasRank` -/

@[expose] public section

namespace Lantana.Model

open Iris NoStepIndex
open Ordinals (Ordinal)
open Fairness.FairnessAssumption (CounterMove)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B] {U : Type 3 → Type 3} [InvIn GF U]
  {d : Label Ordinal.{2} B GF U → iProp B GF} {b m : Ordinal.{2}}

/-! ## The rounds and the model update -/

section Fits

variable {n tc : Nat} {P : iProp B GF}

private theorem fits_modelInterp (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    Fits m (modelInterp h i Ω W FW n tc crashed : iProp B GF) :=
  HasRank.fits_of_le (Rank.zero_le m)

theorem fits_mupdPre_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    {M : iProp B GF → iProp B GF} (hM : ∀ P, Fits m P → Fits m (M P)) (hP : Fits m P) :
    Fits m (mupdPre (.rank b) d n M P) :=
  (fits_fupd_of_le hbm hm hP).or <| Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    (fits_modelInterp _ _ _ _ _ _ _ _).wand <| fits_fupd_of_le hbm hm <| Fits.exists fun _ =>
    Fits.exists fun _ => (fits_pure _ _).sep <| Fits.forall fun _ => Fits.forall fun _ =>
    (fits_pure _ _).wand <| fits_fupd_of_le hbm hm <|
    (fits_modelInterp _ _ _ _ _ _ _ _).sep (hM P hP)

theorem fits_mupdBase_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m) (hP : Fits m P) :
    Fits m (mupdBase (.rank b) d n P) :=
  fits_lfp_on (fun P => Fits m P) (mupdPre_monotone n)
    (fun _ hM _ hP => fits_mupdPre_of_le hbm hm hM hP) hP

theorem fits_mupdBase [DecBelow d b] (hb : Rank.zero < b) (hP : Fits b P) :
    Fits b (mupdBase (.rank b) d n P) :=
  fits_mupdBase_of_le (Std.le_refl b) hb hP

theorem fits_mprog_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    {crashed : ThreadId → Prop} {mv : Idx → CounterMove} {i : ThreadId} (hP : Fits m P) :
    Fits m (mprog (.rank b) d n tc crashed mv i P) :=
  Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => (fits_modelInterp _ _ _ _ _ _ _ _).wand <| fits_fupd_of_le hbm hm <|
    Fits.exists fun _ => (fits_pure _ _).sep <| Fits.forall fun _ => Fits.forall fun _ =>
    (fits_pure _ _).wand <| fits_fupd_of_le hbm hm <| (fits_modelInterp _ _ _ _ _ _ _ _).sep hP

theorem fits_mprog [DecBelow d b] (hb : Rank.zero < b) {crashed : ThreadId → Prop}
    {mv : Idx → CounterMove} {i : ThreadId} (hP : Fits b P) :
    Fits b (mprog (.rank b) d n tc crashed mv i P) :=
  fits_mprog_of_le (Std.le_refl b) hb hP

theorem fits_mcrash_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    {crashed₁ crashed₂ : ThreadId → Prop} (hP : Fits m P) :
    Fits m (mcrash (Idx := Idx) (.rank b) d n tc crashed₁ crashed₂ P) :=
  Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => (fits_modelInterp _ _ _ _ _ _ _ _).wand <| fits_fupd_of_le hbm hm <|
    (fits_modelInterp _ _ _ _ _ _ _ _).sep hP

theorem fits_mcrash [DecBelow d b] (hb : Rank.zero < b) {crashed₁ crashed₂ : ThreadId → Prop}
    (hP : Fits b P) : Fits b (mcrash (Idx := Idx) (.rank b) d n tc crashed₁ crashed₂ P) :=
  fits_mcrash_of_le (Std.le_refl b) hb hP

theorem fits_mphys_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m) {n₁ n₂ tc₁ tc₂ : Nat}
    {crashed₁ crashed₂ : ThreadId → Prop} (hP : Fits m P) :
    Fits m (mphys (Idx := Idx) (.rank b) d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) :=
  Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => (fits_modelInterp _ _ _ _ _ _ _ _).wand <| fits_fupd_of_le hbm hm <|
    (fits_modelInterp _ _ _ _ _ _ _ _).sep
      (fits_mupdBase_of_le hbm hm (fits_mcrash_of_le hbm hm hP))

theorem fits_mphys [DecBelow d b] (hb : Rank.zero < b) {n₁ n₂ tc₁ tc₂ : Nat}
    {crashed₁ crashed₂ : ThreadId → Prop} (hP : Fits b P) :
    Fits b (mphys (Idx := Idx) (.rank b) d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) :=
  fits_mphys_of_le (Std.le_refl b) hb hP

end Fits

/-! ## Rank inference -/

section HasRank

variable {n tc : Nat} {P : iProp B GF} {r t : Ordinal.{2}}

/-- The model update under `.rank b` has the larger of `b` and the rank of its body. -/
instance mupdBase_hasRank [DecBelow d b] [HasRank P r] [h : RankLe (Rank.succ Rank.zero) b]
    [e : RankEq (max b r) t] : HasRank (mupdBase (.rank b) d n P) t :=
  ⟨e.eq ▸ fits_mupdBase_of_le Std.left_le_max
    (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) Std.left_le_max)
    (HasRank.fits_of_le Std.right_le_max)⟩

/-- The progress round under `.rank b` has the larger of `b` and the rank of its body. -/
instance mprog_hasRank [DecBelow d b] [HasRank P r] [h : RankLe (Rank.succ Rank.zero) b]
    [e : RankEq (max b r) t] {crashed : ThreadId → Prop} {mv : Idx → CounterMove}
    {i : ThreadId} : HasRank (mprog (.rank b) d n tc crashed mv i P) t :=
  ⟨e.eq ▸ fits_mprog_of_le Std.left_le_max
    (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) Std.left_le_max)
    (HasRank.fits_of_le Std.right_le_max)⟩

/-- The change of the crash map under `.rank b` has the larger of `b` and the rank of its body. -/
instance mcrash_hasRank [DecBelow d b] [HasRank P r] [h : RankLe (Rank.succ Rank.zero) b]
    [e : RankEq (max b r) t] {crashed₁ crashed₂ : ThreadId → Prop} :
    HasRank (mcrash (Idx := Idx) (.rank b) d n tc crashed₁ crashed₂ P) t :=
  ⟨e.eq ▸ fits_mcrash_of_le Std.left_le_max
    (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) Std.left_le_max)
    (HasRank.fits_of_le Std.right_le_max)⟩

/-- The physical round under `.rank b` has the larger of `b` and the rank of its body. -/
instance mphys_hasRank [DecBelow d b] [HasRank P r] [h : RankLe (Rank.succ Rank.zero) b]
    [e : RankEq (max b r) t] {n₁ n₂ tc₁ tc₂ : Nat} {crashed₁ crashed₂ : ThreadId → Prop} :
    HasRank (mphys (Idx := Idx) (.rank b) d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) t :=
  ⟨e.eq ▸ fits_mphys_of_le Std.left_le_max
    (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) Std.left_le_max)
    (HasRank.fits_of_le Std.right_le_max)⟩

end HasRank

end Lantana.Model

end
