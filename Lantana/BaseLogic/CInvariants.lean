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
token `own γ 1` cancels the invariant and gives `P` back (`cancel`).

This file is Iris-Lean's `Iris.Instances.Lib.CInvariants` re-instantiated over `Lantana.InvGS` and
Lantana's `inv`: the same declarations and statements without the later, in namespace
`Lantana.CancelableInvariant`, with the original's names except `own_one_left` (Iris-Lean's
`own_one_l`). The body has a rank (`HasRank P r`) in the domain (`InDomain GF r`); an allocation
that chooses the body after the token takes the body's rank and its domain condition as
premises in the logic (`∀ Q r (_ : HasRank Q r) (_ : InDomain GF r), …`). `inv` records its body exactly, so there is no `cinv_iff`. The
camera class `CInvG` is repeated, since Lantana does not import Iris-Lean's invariants; `own` and
`cinv` do not take `[InvGS GF] [InvDomain GF]`.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulSet NoStepIndex

universe u

/-- `GF` contains the tokens of cancelable invariants. -/
class CInvG (GF : WorldSig.{u}) where
  inv : ElemG GF Qp

attribute [reducible, instance] CInvG.inv

namespace CancelableInvariant

/-! ## The tokens -/

section Own

variable {GF : WorldSig.{u}} [W : CInvG GF]

/-- The fraction `p` of the token `γ`. -/
def own (γ : GName) (p : Qp) : IProp GF := iOwn (E := W.inv) γ p

instance instHasRankOwn (γ : GName) (p : Qp) : HasRank (own (GF := GF) γ p) Rank.zero := by
  unfold own; infer_instance

theorem own_valid {γ : GName} {q1 q2 : Qp} :
    ⊢@{IProp GF} own γ q1 -∗ own γ q2 -∗ ⌜(q1 + q2).val ≤ 1⌝ := by
  unfold own
  iintro H1 H2
  ihave %H := iOwn_valid_op $$ [H1 H2]
  · isplitl [H1]
    · iexact H1
    · iexact H2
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

section CInv

variable {GF : WorldSig.{u}} [W : CInvG GF]

/-- The cancelable invariant `P` in the namespace `N`, with token `γ`. -/
def cinv (N : Namespace) (γ : GName) (P : IProp GF) {r : GF.I} [HasRank P r] : IProp GF :=
  inv N iprop(P ∨ own γ (1 : Qp))

instance instHasRankCinv (N : Namespace) (γ : GName) (P : IProp GF) {r t : GF.I} [HasRank P r]
    [RankEq (Rank.succ r) t] : HasRank (cinv N γ P) t := by
  unfold cinv; infer_instance

instance instPersistentCinv (N : Namespace) (γ : GName) (P : IProp GF) {r : GF.I}
    [HasRank P r] : Persistent (cinv N γ P) := by
  unfold cinv; infer_instance

end CInv

variable {GF : WorldSig.{u}} [InvGS GF] [InvDomain GF] [W : CInvG GF] {r : GF.I}

theorem alloc_strong (P : GName → Prop) (HP : PredInfinite P) (E : CoPset) (N : Namespace) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜P γ⌝ ∗ own γ (1 : Qp) ∗
      ∀ (Q : IProp GF) (r : GF.I) (_ : HasRank Q r) (_ : InDomain GF r),
        Q ={E}=∗ cinv N γ Q := by
  imod iOwn_alloc_strong (E := W.inv) (1 : Qp) P HP.exists_ge Qp.valid_one with ⟨%γ, %HPγ, Hown⟩
  imodintro
  iexists γ
  iframe %HPγ
  isplitl [Hown]
  · unfold own; iexact Hown
  iintro %Q %r %_ %_ HQ
  unfold cinv
  iapply inv_alloc
  ileft
  iexact HQ

theorem alloc_strong_open (P : GName → Prop) (HP : PredInfinite P) (E : CoPset) (N : Namespace)
    (Hsub : ↑N ⊆ E) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜P γ⌝ ∗ own γ (1 : Qp) ∗
      ∀ (Q : IProp GF) (r : GF.I) (_ : HasRank Q r) (_ : InDomain GF r),
        |={E, E \ ↑N}=> cinv N γ Q ∗ (Q ={E \ ↑N, E}=∗ True) := by
  imod iOwn_alloc_strong (E := W.inv) (1 : Qp) P HP.exists_ge Qp.valid_one with ⟨%γ, %HPγ, Hown⟩
  imodintro
  iexists γ
  iframe %HPγ
  isplitl [Hown]
  · unfold own; iexact Hown
  iintro %Q %r %_ %_
  imod inv_alloc_open N E iprop(Q ∨ own γ (1 : Qp)) Hsub with ⟨HI, Hclose⟩
  imodintro
  unfold cinv
  iframe
  iintro HQ
  iapply Hclose
  ileft
  iexact HQ

theorem alloc_cofinite (l : List GName) (E : CoPset) (N : Namespace) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜γ ∉ l⌝ ∗ own γ (1 : Qp) ∗
      ∀ (Q : IProp GF) (r : GF.I) (_ : HasRank Q r) (_ : InDomain GF r),
        Q ={E}=∗ cinv N γ Q :=
  alloc_strong (· ∉ l) (PredInfinite.not_mem l) E N

theorem alloc (E : CoPset) (N : Namespace) (P : IProp GF) [HasRank P r] [InDomain GF r] :
    ⊢ P ={E}=∗ ∃ γ, cinv N γ P ∗ own γ (1 : Qp) := by
  iintro HP
  imod alloc_cofinite [] E N with ⟨%γ, %Hγ, Hown, Halloc⟩
  imod Halloc $$ %P %r %inferInstance %inferInstance HP with HI
  imodintro
  iexists γ
  iframe

theorem alloc_open (E : CoPset) (N : Namespace) (P : IProp GF) [HasRank P r] [InDomain GF r]
    (Hsub : ↑N ⊆ E) :
    ⊢@{IProp GF} |={E, E \ ↑N}=> ∃ γ, cinv N γ P ∗ own γ (1 : Qp) ∗
      (P ={E \ ↑N, E}=∗ True) := by
  imod alloc_strong_open (fun _ => True) PredInfinite.true E N Hsub
    with ⟨%γ, _, Hown, Hmake⟩
  imod Hmake $$ %P %r %inferInstance %inferInstance with ⟨HI, Hclose⟩
  imodintro
  iexists γ
  iframe

theorem acc_strong (E : CoPset) (N : Namespace) (γ : GName) (p : Qp) (P : IProp GF)
    [HasRank P r] [InDomain GF r] (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ own γ p ={E, E \ ↑N}=∗
      P ∗ own γ p ∗ ∀ (E' : CoPset), P ∨ own γ (1 : Qp) ={E', ↑N ∪ E'}=∗ True := by
  unfold cinv
  iintro #Hinv Hown
  imod inv_acc_strong Hsub $$ Hinv with ⟨(HP | Hown'), Hclose⟩
  · imodintro
    iframe
  · iexfalso
    iapply own_one_left $$ Hown' Hown

theorem acc {E : CoPset} {N : Namespace} {γ : GName} {p : Qp} {P : IProp GF} [HasRank P r]
    [InDomain GF r] (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ own γ p ={E, E \ ↑N}=∗ P ∗ own γ p ∗ (P ={E \ ↑N, E}=∗ True) := by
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
    [HasRank P r] [InDomain GF r] (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ (P ∗ Q ∗ own γ q ={E \ N}=∗ P ∗ R) -∗
      (Q ∗ own γ q) ={E}=∗ R := by
  iintro #Hinv H ⟨HQ, Hown⟩
  imod acc Hsub $$ Hinv Hown with ⟨HP, Hown, Hclose⟩
  imod H $$ [$] with ⟨HP, HR⟩; iframe
  imod Hclose $$ [$HP] with -
  itrivial

theorem cancel (E : CoPset) {N : Namespace} {γ : GName} {P : IProp GF} [HasRank P r]
    [InDomain GF r] (Hsub : ↑N ⊆ E) :
    ⊢ cinv N γ P -∗ own γ (1 : Qp) ={E}=∗ P := by
  iintro #Hinv Hγ
  imod acc_strong _ _ _ _ _ Hsub $$ Hinv Hγ with ⟨HP, Hγ, Hcl⟩
  imod Hcl $$ [Hγ] with _
  · iright; iexact Hγ
  rw [subset_union_diff Hsub]
  imodintro
  iexact HP

instance intoInv_cinv (N : Namespace) (γ : GName) (P : IProp GF) [HasRank P r] :
    IntoInv (cinv N γ P) N := {}

set_option synthInstance.checkSynthOrder false in
/-- `iinv` on `cinv N γ P` at the mask `E`, with a fraction of the token: the side condition asks
for the names in `E` and the rank of `P` in the domain. -/
instance intoAcc_cinv (E : CoPset) (N : Namespace) (γ : GName) (P : IProp GF) [HasRank P r]
    (p : Qp) :
    IntoAcc (X := Unit) (cinv N γ P) (↑N ⊆ E ∧ InDomain GF r) (own γ p) (FUpd.fupd E (E \ ↑N))
      (FUpd.fupd (E \ ↑N) E) (fun _ => iprop(P ∗ own γ p)) (fun _ => P) (fun _ => none) where
  into_acc := fun ⟨hsub, hD⟩ => by
    haveI := hD
    dsimp only [accessor, Option.getD]
    iintro #Hinv Hown
    imod acc hsub $$ Hinv Hown with ⟨HP, Hγ, Hcl⟩
    imodintro
    iexists ()
    isplitl [HP Hγ]
    · iframe
    · iintro HP
      iapply fupd_mono true_emp.mp
      iapply Hcl $$ HP

end CancelableInvariant

end Lantana
