/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Mask.FUpd
public import NoStepIndex.Model.Inv.Invariants

/-! # Invariants in `CoPset` namespaces

`Mask.invL N c` is the handle of an invariant of the namespace `N` with the label `c`: a name
whose local name is in `↑N` is registered with `c`. `Mask.inv N P`, for a body `P` stored under a
label (`Stored P c`), is `invL N c`. The rules have no later: allocation from the body
(`inv_alloc`, `inv_alloc_open`), opening gives the body itself (`inv_acc`, `inv_acc_strong`,
`inv_open_fupd`), and `iinv` opens a handle (`IntoInv`, `IntoAcc`). -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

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
variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]

namespace Mask

/-- The handle of an invariant of the namespace `N` with the label `c`. -/
def invL (N : Namespace) (c : K) : PROP := NoStepIndex.inv (names PROP ↑N) c

instance invL_persistent (N : Namespace) (c : K) : Persistent (invL (PROP := PROP) N c) := by
  unfold invL; infer_instance

/-- The invariant with body `P` in the namespace `N`, at the label that `P` is stored under. -/
def inv [DecGS PROP K] (N : Namespace) (P : PROP) {c : K} [Stored P c] : PROP := invL N c

instance inv_persistent [DecGS PROP K] (N : Namespace) (P : PROP) {c : K} [Stored P c] :
    Persistent (inv N P) := by
  unfold inv; infer_instance

/-- A namespace has a fresh name for every label, outside any list. -/
theorem names_fresh (N : Namespace) (c : K) (l : List Nm) :
    ∃ k, k ∉ l ∧ NSet.univ k ∧ names PROP ↑N k ∧ Registry.admits (PROP := PROP) k c :=
  let ⟨k, h₁, h₂, h₃⟩ := MaskG.localName_fresh (PROP := PROP) c N l
  ⟨k, h₁, trivial, h₂, h₃⟩

variable [D : DecGS PROP K]

/-- Allocation from the body. -/
theorem inv_alloc (N : Namespace) (E : CoPset) (P : PROP) {c : K} [h : Stored P c] :
    ⊢ P ={E}=∗ inv N P := by
  have := NoStepIndex.inv_alloc (S := NSet.univ) (d := D.dec) (E := names PROP E)
    (N := names PROP ↑N) (names_fresh N c)
  rw [h.dec_eq] at this
  exact entails_wand this

/-- Allocation of an open invariant, the body given when it is closed. -/
theorem inv_alloc_open (N : Namespace) (E : CoPset) (P : PROP) {c : K} [h : Stored P c]
    (hsub : ↑N ⊆ E) :
    ⊢ |={E, E \ ↑N}=> inv N P ∗ (P ={E \ ↑N, E}=∗ True) := by
  have := NoStepIndex.inv_alloc_open (S := NSet.univ) (d := D.dec) (E := names PROP E)
    (names_fresh N c) (names_subset hsub)
  rw [h.dec_eq, ← names_diff] at this
  exact this.trans <| NoStepIndex.fupd_mono
    (sep_mono_right (wand_mono_right (NoStepIndex.fupd_mono true_intro)))

/-- Opening an invariant gives its body itself, and the means to close it. -/
theorem inv_acc {E : CoPset} {N : Namespace} {P : PROP} {c : K} [h : Stored P c]
    (hsub : ↑N ⊆ E) : ⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True) := by
  have := NoStepIndex.inv_acc (S := NSet.univ) (d := D.dec) (E := names PROP E) (c := c)
    (NSet.subset_univ _) (names_subset hsub)
  rw [h.dec_eq, ← names_diff] at this
  exact entails_wand <| this.trans <| NoStepIndex.fupd_mono
    (sep_mono_right (wand_mono_right (NoStepIndex.fupd_mono true_intro)))

/-- Opening an invariant, closing it at any mask `E'` to the mask `↑N ∪ E'`. -/
theorem inv_acc_strong {E : CoPset} {N : Namespace} {P : PROP} {c : K} [Stored P c]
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
theorem inv_open_fupd {E : CoPset} {N : Namespace} {P Q R : PROP} {c : K} [Stored P c]
    (hsub : ↑N ⊆ E) :
    ⊢ inv N P -∗ (P ∗ Q ={E \ ↑N}=∗ P ∗ R) -∗ Q ={E}=∗ R := by
  iintro #Hinv H HQ
  imod inv_acc hsub $$ Hinv with ⟨HP, Hclose⟩
  imod H $$ [$] with ⟨HP, HR⟩
  iframe
  imod Hclose $$ [$HP] with -
  itrivial

/-! ## `iinv` -/

instance intoInv_inv (N : Namespace) (P : PROP) {c : K} [Stored P c] : IntoInv (inv N P) N := {}

set_option synthInstance.checkSynthOrder false in
/-- `iinv` on `inv N P` at the mask `E`: the side condition asks for the names in `E`. -/
instance intoAcc_inv (N : Namespace) (P : PROP) {c : K} [Stored P c] (E : CoPset) :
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
