/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Mask.FUpd

/-! # Invariants in `CoPset` namespaces

`Mask.inv N P`, for a namespace `N` and a body `P` of rank `r` (`HasRank P r`), is the tower's
`invP` at the local names of `↑N`, in the registry of the ghost state (`InvIn GF.F GF.U`): a tag at a name of rank `r` in `↑N`, of rank `Rank.succ r`
(`HasRank.inv`), and not of rank `r` (`not_fits_inv`; its floor at `r` is `False`, `floor_inv`).
Lantana's rules without the later (`inv_alloc`, `inv_alloc_open`, `inv_acc`, `inv_acc_strong`,
`inv_open_fupd`), and `iinv` opens the handle (`IntoInv`, `IntoAcc`). -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

universe u

/-- An opening whose final mask shrinks, with its closer. -/
theorem Mask.fupd_acc_mask_subset {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP]
    {Nm K : Type _} [Registry PROP Nm K] {S E₁ E₂ E₂' : NSet Nm} {d : K → PROP} {X Y : PROP}
    (h : NSet.Subset E₂' E₂) :
    fupd S d E₁ E₂ iprop(X ∗ (Y -∗ fupd S d E₂ E₁ emp)) ⊢
      fupd S d E₁ E₂' iprop(X ∗ (Y -∗ fupd S d E₂' E₁ emp)) := by
  iintro H
  imod H with ⟨HX, Hclose⟩
  imod fupd_mask_subset (S := S) (d := d) h with Hrestore
  imodintro
  isplitl [HX]
  · iexact HX
  iintro HY
  imod Hrestore
  iapply Hclose
  iexact HY

section
variable {GF : WorldSig.{u}} [InvIn GF.F GF.U]

namespace Mask

/-- The invariant with body `P` in the namespace `N`: the tower's `invP` at the local names of
`↑N`, at the rank found for `P`. -/
def inv (N : Namespace) (P : IProp GF) {r : GF.I} [HasRank P r] : IProp GF :=
  invP (localNames ↑N) P

variable {N : Namespace} {P Q R : IProp GF} {r : GF.I}

instance inv_persistent [HasRank P r] : Persistent (inv N P) := by
  unfold inv; infer_instance

/-- The floor at `r` of the handle of an invariant of rank `r` is `False` (`floor_invP`). -/
theorem floor_inv [HasRank P r] : floor r (inv N P) ⊢ iprop(False) :=
  floor_invP

/-- The handle of an invariant of rank `r` does not fit at `r` (`not_fits_invP`). -/
theorem not_fits_inv [HasRank P r] : ¬Fits r (inv N P) :=
  not_fits_invP ((localNames_fresh N []).imp fun _ h => h.2)

end Mask

/-- The handle of a body of rank `r` has rank `Rank.succ r`. -/
instance HasRank.inv {N : Namespace} {P : IProp GF} {r t : GF.I} [HasRank P r]
    [RankEq (Rank.succ r) t] : HasRank (Mask.inv N P) t :=
  inferInstanceAs (HasRank (NoStepIndex.invP (Mask.localNames ↑N) P) t)

end

section
variable {GF : WorldSig.{u}}

namespace Mask

variable [G : InvGS GF] {N : Namespace} {P Q R : IProp GF} {r : GF.I}

/-- Allocation from the body. -/
theorem inv_alloc (N : Namespace) (E : CoPset) (P : IProp GF) [HasRank P r] :
    ⊢ P ={E}=∗ inv N P :=
  entails_wand <| invP_alloc (D := G.interp) (S := NSet.univ) (E := names E)
    (localNames_fresh N) nspace_subset_univ

/-- Allocation of an open invariant, the body given when it is closed. -/
theorem inv_alloc_open (N : Namespace) (E : CoPset) (P : IProp GF) [HasRank P r]
    (hsub : ↑N ⊆ E) :
    ⊢ |={E, E \ ↑N}=> inv N P ∗ (P ={E \ ↑N, E}=∗ True) :=
  (invP_alloc_open (D := G.interp) (S := NSet.univ) (E := names E) (P := P)
    (localNames_fresh N) nspace_subset_univ (nspace_subset_names hsub)).trans <|
    (fupd_acc_mask_subset (names_diff_subset r E ↑N)).trans <|
      NoStepIndex.fupd_mono (sep_mono_right (wand_mono_right (NoStepIndex.fupd_mono true_intro)))

/-- Opening an invariant gives its body itself, and the means to close it. -/
theorem inv_acc {E : CoPset} {N : Namespace} {P : IProp GF} [HasRank P r]
    (hsub : ↑N ⊆ E) : ⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True) :=
  entails_wand <| (invP_acc (D := G.interp) (S := NSet.univ) (E := names E)
    nspace_subset_univ (nspace_subset_names hsub)).trans <|
    (fupd_acc_mask_subset (names_diff_subset r E ↑N)).trans <|
      NoStepIndex.fupd_mono (sep_mono_right (wand_mono_right (NoStepIndex.fupd_mono true_intro)))

/-- Opening an invariant, closing it at any mask `E'` to the mask `↑N ∪ E'`. -/
theorem inv_acc_strong {E : CoPset} {N : Namespace} {P : IProp GF} [HasRank P r]
    (hsub : ↑N ⊆ E) :
    ⊢ inv N P ={E, E \ ↑N}=∗ P ∗ ∀ E', P ={E', ↑N ∪ E'}=∗ True := by
  iintro Hinv
  icases inv_acc LawfulSet.subset_refl $$ Hinv with H
  rw [LawfulSet.diff_all]
  icases fupd_mask_frame_right LawfulSet.disjoint_diff_right (Ef := (E \ ↑N)) $$ H with H
  rw [LawfulSet.union_empty_left, ← LawfulSet.union_comm, ← LawfulSet.diff_subset_decomp hsub]
  imod H with ⟨HP, H⟩
  imodintro
  isplitl [HP]
  · iexact HP
  iintro %E' HP
  ispecialize H $$ HP
  icases fupd_mask_frame_right LawfulSet.disjoint_empty_left (Ef := E') $$ H with H
  rw [LawfulSet.union_empty_left]
  imod H
  imodintro
  itrivial

/-- Open an invariant around an update at the mask without its names. -/
theorem inv_open_fupd {E : CoPset} {N : Namespace} {P Q R : IProp GF} [HasRank P r]
    (hsub : ↑N ⊆ E) :
    ⊢ inv N P -∗ (P ∗ Q ={E \ ↑N}=∗ P ∗ R) -∗ Q ={E}=∗ R := by
  iintro #Hinv H HQ
  imod inv_acc hsub $$ Hinv with ⟨HP, Hclose⟩
  imod H $$ [$] with ⟨HP, HR⟩
  iframe
  imod Hclose $$ [$HP] with -
  itrivial

/-! ## `iinv` -/

instance intoInv_inv (N : Namespace) (P : IProp GF) [HasRank P r] : IntoInv (inv N P) N := {}

set_option synthInstance.checkSynthOrder false in
/-- `iinv` on `inv N P` at the mask `E`: the side condition asks for the names in `E`. -/
instance intoAcc_inv (N : Namespace) (P : IProp GF) [HasRank P r] (E : CoPset) :
    IntoAcc (X := Unit) (inv N P) (↑N ⊆ E) iprop(True) (FUpd.fupd E (E \ ↑N))
      (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := fun hsub => by
    dsimp only [accessor, Option.getD]
    iintro #Hinv -
    imod inv_acc hsub $$ Hinv with ⟨HP, Hclose⟩
    iexists ()
    imodintro
    isplitl [HP]
    · iexact HP
    · iintro HP
      iapply fupd_mono true_emp.1
      iapply Hclose $$ HP

end Mask

end

end Lantana

end
