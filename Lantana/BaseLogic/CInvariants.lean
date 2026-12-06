/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Iris-Lean's `Iris.Instances.Lib.CInvariants`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Markus de Medeiros
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.BaseLogic.Invariants
public import Iris.BI.Lib.Fractional
public import Iris.Algebra.Frac
public import Iris.Std.Infinite

/-! # Cancelable invariants

`cinv N γ P` is `inv N (P ∨ own γ 1)`, where `own γ p` owns the fraction `p` of `γ`. The full
token `own γ 1` cancels the invariant and gives `▷ P` back (`cancel`).

This file is Iris-Lean's `Iris.Instances.Lib.CInvariants` re-instantiated over `Lantana.InvGS` and
Lantana's `inv`: the same declarations and statements, in namespace `Lantana.CancelableInvariant`,
with the original's names except `own_one_left` (Iris-Lean's `own_one_l`). The camera class
`CInvG` is repeated, since Lantana does not import Iris-Lean's invariants. The declarations about
the token come first and do not take `[InvGS GF]`. This is the representation of Transfinite Iris:
its rules hold for every step-index type.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.OFE Iris.COFE Iris.ProofMode Iris.Std LawfulSet

universe u

/-- The functor of the tokens of cancelable invariants. -/
abbrev CInvF : OFunctorPre := constOF Qp

/-- `GF` contains the tokens of cancelable invariants. -/
class CInvG (GF : BundledGFunctors.{u}) where
  inv : ElemG GF CInvF

attribute [reducible, instance] CInvG.inv

namespace CancelableInvariant

/-! ## The tokens -/

section Own

variable {GF : BundledGFunctors.{u}} [W : CInvG GF]

/-- The fraction `p` of the token `γ`. -/
def own (γ : GName) (p : Qp) : IProp GF := iOwn (E := W.inv) γ p

instance instTimelessOwn (γ : GName) (p : Qp) : Timeless (own (GF := GF) γ p) :=
  iOwn_timeless

theorem own_valid {γ : GName} {q1 q2 : Qp} :
    ⊢@{IProp GF} own γ q1 -∗ own γ q2 -∗ ⌜(q1 + q2).val ≤ 1⌝ := by
  unfold own
  iintro H1 H2
  ihave H := iOwn_op $$ [H1 H2]
  · isplitl [H1]
    · iexact H1
    · iexact H2
  ihave H := iOwn_cmraValid $$ H
  icases internalCmraValid_discrete $$ H with %H
  ipureintro
  exact H

instance instFractionalOwn (γ : GName) :
    Fractional (fun p : Qp => own (GF := GF) γ p) where
  fractional p q := by
    change iOwn (E := W.inv) γ (p + q) ⊣⊢ _
    refine .trans ?_ iOwn_op
    exact equiv_iff.mp rfl

instance instAsFractionalOwn (γ : GName) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (own (GF := GF) γ q) ioΦ (fun p : Qp => own γ p) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := instFractionalOwn γ

theorem own_one_left {γ : GName} {q : Qp} :
    ⊢ own (GF := GF) γ (1 : Qp) -∗ own γ q -∗ False := by
  iintro H1 H2
  icases own_valid $$ H1 H2 with %H
  exact absurd H (by have := q.2; have : (1 : Qp).val = 1 := rfl; grind)

end Own

/-! ## Cancelable invariants -/

variable {GF : BundledGFunctors.{u}} [InvGS GF] [W : CInvG GF]

/-- The cancelable invariant `P` in the namespace `N`, with token `γ`. -/
def cinv (N : Namespace) (γ : GName) (P : IProp GF) : IProp GF :=
  inv N iprop(P ∨ own γ (1 : Qp))

instance instContractiveCinv (N : Namespace) (γ : GName) :
    Contractive (cinv (GF := GF) N γ) where
  distLater_dist {n x y} H := by
    unfold cinv
    refine Contractive.distLater_dist fun m hm => or_ne.ne (H _ hm) .rfl

instance instNonExpansiveCinv (N : Namespace) (γ : GName) :
    NonExpansive (cinv (GF := GF) N γ) :=
  ne_of_contractive _

instance instPersistentCinv (N : Namespace) (γ : GName) (P : IProp GF) :
    Persistent (cinv N γ P) := by
  unfold cinv; infer_instance

nonrec theorem cinv_iff {N : Namespace} {γ : GName} {P Q : IProp GF} :
    ⊢ cinv (GF := GF) N γ P -∗ ▷ □ (P ↔ Q) -∗ cinv N γ Q := by
  unfold cinv
  iintro HI #⟨HPQ₁, HPQ₂⟩
  iapply inv_iff $$ HI
  iintro !> !>
  isplit
  · iintro (HP | Htok)
    · ileft
      iapply HPQ₁ $$ HP
    · iright; iframe
  · iintro (HQ | Htok)
    · ileft
      iapply HPQ₂ $$ HQ
    · iright; iframe

theorem alloc_strong (P : GName → Prop) (HP : PredInfinite P) (E : CoPset) (N : Namespace) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜P γ⌝ ∗ own γ (1 : Qp) ∗
      ∀ Q, ▷ Q ={E}=∗ cinv N γ Q := by
  imod iOwn_alloc_strong (E := W.inv) (1 : Qp) P HP.exists_ge Qp.valid_one with ⟨%γ, %HPγ, Hown⟩
  imodintro
  iexists γ
  iframe %HPγ
  isplitl [Hown]
  · unfold own; iexact Hown
  iintro %Q HQ
  unfold cinv
  iapply inv_alloc
  inext
  ileft
  iexact HQ

theorem alloc_strong_open (P : GName → Prop) (HP : PredInfinite P) (E : CoPset) (N : Namespace)
    (Hsub : ↑N ⊆ E) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜P γ⌝ ∗ own γ (1 : Qp) ∗
      ∀ (Q : IProp GF), |={E, E \ ↑N}=> cinv N γ Q ∗ (▷ Q ={E \ ↑N, E}=∗ True) := by
  imod iOwn_alloc_strong (E := W.inv) (1 : Qp) P HP.exists_ge Qp.valid_one with ⟨%γ, %HPγ, Hown⟩
  imodintro
  iexists γ
  iframe %HPγ
  isplitl [Hown]
  · unfold own; iexact Hown
  iintro %Q
  imod inv_alloc_open N E iprop(Q ∨ own γ (1 : Qp)) Hsub with ⟨HI, Hclose⟩
  imodintro
  unfold cinv
  iframe
  iintro HQ
  iapply Hclose
  inext
  ileft
  iexact HQ

theorem alloc_cofinite (G : List GName) (E : CoPset) (N : Namespace) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜γ ∉ G⌝ ∗ own γ (1 : Qp) ∗
      ∀ Q, ▷ Q ={E}=∗ cinv N γ Q :=
  alloc_strong (· ∉ G) (PredInfinite.not_mem G) E N

theorem alloc (E : CoPset) (N : Namespace) (P : IProp GF) :
    ⊢ ▷ P ={E}=∗ ∃ γ, cinv N γ P ∗ own γ (1 : Qp) := by
  iintro HP
  imod alloc_cofinite [] E N with ⟨%γ, %Hγ, Hown, Halloc⟩
  imod Halloc $$ HP with HI
  imodintro
  iexists γ
  iframe

theorem alloc_open (E : CoPset) (N : Namespace) (P : IProp GF) (Hsub : ↑N ⊆ E) :
    ⊢@{IProp GF} |={E, E \ ↑N}=> ∃ γ, cinv N γ P ∗ own γ (1 : Qp) ∗
      (▷ P ={E \ ↑N, E}=∗ True) := by
  imod alloc_strong_open (fun _ => True) PredInfinite.true E N Hsub
    with ⟨%γ, _, Hown, Hmake⟩
  imod Hmake $$ %P with ⟨HI, Hclose⟩
  imodintro
  iexists γ
  iframe

theorem acc_strong (E : CoPset) (N : Namespace) (γ : GName) (p : Qp) (P : IProp GF)
    (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ own γ p ={E, E \ ↑N}=∗
      ▷ P ∗ own γ p ∗ ∀ (E' : CoPset), ▷ P ∨ own γ (1 : Qp) ={E', ↑N ∪ E'}=∗ True := by
  unfold cinv
  iintro #Hinv Hown
  imod inv_acc_strong Hsub $$ Hinv with ⟨(HP | >Hown'), Hclose⟩
  · imodintro
    iframe
    iintro %E' HPor
    iapply Hclose
    icases HPor with (HP | Hown1)
    · inext; ileft; iexact HP
    · inext; iright; iexact Hown1
  · iexfalso
    iapply own_one_left $$ Hown' Hown

theorem acc {E : CoPset} {N : Namespace} {γ : GName} {p : Qp} {P : IProp GF}
    (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ own γ p ={E, E \ ↑N}=∗ ▷ P ∗ own γ p ∗ (▷ P ={E \ ↑N, E}=∗ True) := by
  iintro #Hinv Hγ
  imod acc_strong _ _ _ _ _ Hsub $$ Hinv Hγ with ⟨HP, Hγ, Hcl⟩
  imodintro
  iframe
  iintro HP
  imod Hcl $$ [HP] with _
  · ileft; iframe
  rw [subset_union_diff Hsub]
  imodintro
  itrivial

theorem inv_open_fupd {E : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P Q R : IProp GF}
    (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ (▷ P ∗ Q ∗ own γ q ={E \ N}=∗ P ∗ R) -∗
      (Q ∗ own γ q) ={E}=∗ R := by
  iintro #Hinv H ⟨HQ, Hown⟩
  imod acc Hsub $$ Hinv Hown with ⟨HP, Hown, Hclose⟩
  imod H $$ [$] with ⟨HP, HR⟩; iframe
  imod Hclose $$ [$HP] with -
  itrivial

theorem cancel (E : CoPset) {N : Namespace} {γ : GName} {P : IProp GF} (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ own γ (1 : Qp) ={E}=∗ ▷ P := by
  iintro #Hinv Hγ
  imod acc_strong _ _ _ _ _ Hsub $$ Hinv Hγ with ⟨HP, Hγ, Hcl⟩
  imod Hcl $$ [Hγ] with _
  · iright; iexact Hγ
  rw [subset_union_diff Hsub]
  imodintro
  iexact HP

instance intoInv_cinv (N : Namespace) (γ : GName) (P : IProp GF) :
    IntoInv (cinv N γ P) N := {}

set_option synthInstance.checkSynthOrder false in
instance intoAcc_cinv (E : CoPset) (N : Namespace) (γ : GName) (P : IProp GF) (p : Qp) :
    IntoAcc (X := Unit) (cinv N γ P) (↑N ⊆ E) (own γ p) (fupd E (E \ ↑N)) (fupd (E \ ↑N) E)
      (fun _ => iprop(▷ P ∗ own γ p)) (fun _ => iprop(▷ P)) (fun _ => none) where
  into_acc := by
    dsimp only [accessor, Option.getD]
    iintro %x #Hinv Hown
    imod acc x $$ Hinv Hown with ⟨HP, Hγ, Hcl⟩
    imodintro
    iexists ()
    isplitl [HP Hγ]
    · iframe
    · iintro HP
      iapply (BIFUpdate.mono true_emp.mp)
      iapply Hcl $$ HP

end CancelableInvariant

end Lantana
