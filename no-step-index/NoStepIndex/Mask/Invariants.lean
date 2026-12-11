/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Mask.FUpd

/-! # Invariants in `CoPset` namespaces

`Mask.inv N P`, for a namespace `N` and a body `P` of rank `r` (`HasRank P r`), is the tower's
`invP` at the local names of `↑N`: a tag at a name of rank `r` in `↑N`, of rank `Rank.succ r`
(`HasRank.inv`), and not of rank `r` (`not_fits_inv`; its floor at `r` is `False`, `floor_inv`).
Lantana's rules without the later (`inv_alloc`, `inv_alloc_open`, `inv_acc`, `inv_acc_strong`,
`inv_open_fupd`) hold when the rank `r` is in the domain (`InDomain G r`), and `iinv` opens the
handle (`IntoInv`, `IntoAcc`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std

universe u

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- An opening whose final mask shrinks, with its closer. -/
theorem fupd_acc_mask_subseteq {S E₁ E₂ E₂' : NSet (IName I)} {d : Label I B U → IProp I B U}
    {X Y : IProp I B U} (h : NSet.Subset E₂' E₂) :
    fupd S d E₁ E₂ iprop(X ∗ (Y -∗ fupd S d E₂ E₁ emp)) ⊢
      fupd S d E₁ E₂' iprop(X ∗ (Y -∗ fupd S d E₂' E₁ emp)) := by
  iintro H
  imod H with ⟨HX, Hclose⟩
  imod fupd_mask_subseteq (S := S) (d := d) h with Hrestore
  imodintro
  isplitl [HX]
  · iexact HX
  iintro HY
  imod Hrestore
  iapply Hclose
  iexact HY

/-- The names of `E \ N` are those of `E` without the names of `N` at any rank. -/
theorem InvGS.mask_diff_subset (G : InvGS I B U) (r : I) (E N : CoPset) :
    NSet.Subset (G.mask (E \ N)) (NSet.diff (G.mask E) (nspace r (Mask.localNames N))) := by
  rw [G.mask_diff]
  exact fun _ hk => ⟨hk.1, fun h => hk.2 ⟨h.2, hk.1.2⟩⟩

namespace Mask

/-- The invariant with body `P` in the namespace `N`: the tower's `invP` at the local names of
`↑N`, at the rank found for `P`. -/
def inv (N : Namespace) (P : IProp I B U) {r : I} [HasRank P r] : IProp I B U :=
  invP (localNames ↑N) P

variable {N : Namespace} {P Q R : IProp I B U} {r : I}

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
instance HasRank.inv {N : Namespace} {P : IProp I B U} {r t : I} [HasRank P r]
    [RankEq (Rank.succ r) t] : HasRank (Mask.inv N P) t :=
  inferInstanceAs (HasRank (NoStepIndex.invP (Mask.localNames ↑N) P) t)

namespace Mask

variable [G : InvGS I B U] {N : Namespace} {P Q R : IProp I B U} {r : I}

/-- Allocation from the body. -/
theorem inv_alloc (N : Namespace) (E : CoPset) (P : IProp I B U) [HasRank P r]
    [InDomain G r] : ⊢ P ={E}=∗ inv N P :=
  entails_wand <| invP_alloc (D := G.interp) (S := G.dom) (E := G.mask E)
    (localNames_fresh N) (G.nspace_subset_dom _)

/-- Allocation of an open invariant, the body given when it is closed. -/
theorem inv_alloc_open (N : Namespace) (E : CoPset) (P : IProp I B U) [HasRank P r]
    [InDomain G r] (hsub : ↑N ⊆ E) :
    ⊢ |={E, E \ ↑N}=> inv N P ∗ (P ={E \ ↑N, E}=∗ True) :=
  (invP_alloc_open (D := G.interp) (S := G.dom) (E := G.mask E) (P := P)
    (localNames_fresh N) (G.nspace_subset_dom _) (G.nspace_subset_mask hsub)).trans <|
    (fupd_acc_mask_subseteq (G.mask_diff_subset r E ↑N)).trans <|
      NoStepIndex.fupd_mono (sep_mono_right (wand_mono_right (NoStepIndex.fupd_mono true_intro)))

/-- Opening an invariant gives its body itself, and the means to close it. -/
theorem inv_acc {E : CoPset} {N : Namespace} {P : IProp I B U} [HasRank P r] [InDomain G r]
    (hsub : ↑N ⊆ E) : ⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True) :=
  entails_wand <| (invP_acc (D := G.interp) (S := G.dom) (E := G.mask E)
    (G.nspace_subset_dom _) (G.nspace_subset_mask hsub)).trans <|
    (fupd_acc_mask_subseteq (G.mask_diff_subset r E ↑N)).trans <|
      NoStepIndex.fupd_mono (sep_mono_right (wand_mono_right (NoStepIndex.fupd_mono true_intro)))

/-- Opening an invariant, closing it at any mask `E'` to the mask `↑N ∪ E'`. -/
theorem inv_acc_strong {E : CoPset} {N : Namespace} {P : IProp I B U} [HasRank P r]
    [InDomain G r] (hsub : ↑N ⊆ E) :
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
theorem inv_open_fupd {E : CoPset} {N : Namespace} {P Q R : IProp I B U} [HasRank P r]
    [InDomain G r] (hsub : ↑N ⊆ E) :
    ⊢ inv N P -∗ (P ∗ Q ={E \ ↑N}=∗ P ∗ R) -∗ Q ={E}=∗ R := by
  iintro #Hinv H HQ
  imod inv_acc hsub $$ Hinv with ⟨HP, Hclose⟩
  imod H $$ [$] with ⟨HP, HR⟩
  iframe
  imod Hclose $$ [$HP] with -
  itrivial

/-! ## `iinv` -/

instance intoInv_inv (N : Namespace) (P : IProp I B U) [HasRank P r] : IntoInv (inv N P) N := {}

set_option synthInstance.checkSynthOrder false in
/-- `iinv` on `inv N P` at the mask `E`: the side condition asks for the names in `E` and the
rank of `P` in the domain. -/
instance intoAcc_inv (N : Namespace) (P : IProp I B U) [HasRank P r] (E : CoPset) :
    IntoAcc (X := Unit) (inv N P) (↑N ⊆ E ∧ InDomain G r) iprop(True) (FUpd.fupd E (E \ ↑N))
      (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := fun ⟨hsub, hD⟩ => by
    haveI := hD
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

end NoStepIndex

end
