/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Invariants
public import Lantana.BaseLogic.Model.OSat

/-! # Invariants over the state of an obligation

An invariant whose content depends on the state of an obligation `k`: `P` while `k` is
assigned, `R` once it is discharged. The invariant holds a fraction `q` of the assignment, so
that opening it with any other fraction pins the assigned state, and opening it with
`OSat.discharged k` pins the discharged one.
See `docs/model.md`, §3.
-/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode NoStepIndex

variable {GF : WorldSig} [OSatGS GF] [InvGS GF] [D : InvDomain GF]

namespace OSat

/-- The content of an obligation invariant. -/
def variant (k : OblId) (q : Qp) (P R : IProp GF) : IProp GF :=
  iprop((assigned k q ∗ P) ∨ (discharged k ∗ R))

omit [InvGS GF] [InvDomain GF] in
instance variant_hasRank (k : OblId) (q : Qp) (P R : IProp GF) {r₁ r₂ t : GF.I}
    [HasRank P r₁] [HasRank R r₂] [RankEq (Rank.max r₁ r₂) t] :
    HasRank (variant (GF := GF) k q P R) t := by
  unfold variant; infer_instance

/-- The invariant over the state of obligation `k`. -/
def oinv (N : Namespace) (k : OblId) (q : Qp) (P R : IProp GF) {r₁ r₂ : GF.I} [HasRank P r₁]
    [HasRank R r₂] : IProp GF :=
  Lantana.inv N (variant k q P R)

omit [InvGS GF] [InvDomain GF] in
theorem variant_unfold (k : OblId) (q : Qp) (P R : IProp GF) :
    variant k q P R ⊣⊢ (assigned k q ∗ P) ∨ (discharged k ∗ R) := .rfl

omit [InvGS GF] [InvDomain GF] in
instance oinv_persistent (N : Namespace) (k : OblId) (q : Qp) (P R : IProp GF) {r₁ r₂ : GF.I}
    [HasRank P r₁] [HasRank R r₂] : Persistent (oinv (GF := GF) N k q P R) := by
  unfold oinv; infer_instance

omit [InvGS GF] [InvDomain GF] in
instance oinv_hasRank (N : Namespace) (k : OblId) (q : Qp) (P R : IProp GF)
    {r₁ r₂ r t : GF.I} [HasRank P r₁] [HasRank R r₂] [e : RankEq (Rank.max r₁ r₂) r]
    [RankEq (Rank.succ r) t] : HasRank (oinv (GF := GF) N k q P R) t := by
  obtain ⟨rfl⟩ := e
  unfold oinv; infer_instance

section Rules

variable (E : CoPset) (N : Namespace) (k : OblId) (q : Qp) (P R : IProp GF) {r₁ r₂ r : GF.I}
  [HasRank P r₁] [HasRank R r₂]

theorem oinv_acc [e : RankEq (Rank.max r₁ r₂) r] [InDomain GF r] (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{IProp GF}
      |={E, E \ ↑N}=> variant k q P R ∗ (variant k q P R ={E \ ↑N, E}=∗ True) := by
  obtain ⟨rfl⟩ := e
  unfold oinv
  iintro #I
  iapply inv_acc hN $$ I

/-- Opening with any fraction of the assignment pins the assigned branch. -/
theorem oinv_acc_assigned [RankEq (Rank.max r₁ r₂) r] [InDomain GF r] (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{IProp GF} |={E, E \ ↑N}=> ∀ q', assigned k q' -∗
      (assigned k q' ∗ assigned k q ∗ P) ∗ (variant k q P R ={E \ ↑N, E}=∗ True) := by
  iintro I
  imod oinv_acc E N k q P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro %q' A
  iframe Hclose
  icases (variant_unfold k q P R).1 $$ V with (⟨A', HP⟩ | ⟨D, -⟩)
  · iframe
  · iexfalso
    iapply assigned_discharged_false k q' $$ [$A $D]

/-- Opening with the discharge pins the discharged branch. -/
theorem oinv_acc_discharged [RankEq (Rank.max r₁ r₂) r] [InDomain GF r] (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{IProp GF} |={E, E \ ↑N}=> discharged k -∗
      R ∗ (variant k q P R ={E \ ↑N, E}=∗ True) := by
  iintro I
  imod oinv_acc E N k q P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro #D
  iframe Hclose
  icases (variant_unfold k q P R).1 $$ V with (⟨A, -⟩ | ⟨-, HR⟩)
  · iexfalso
    iapply assigned_discharged_false k q $$ [$A $D]
  · iexact HR

/-- A persistent `R` can be read out of a discharged invariant. -/
theorem oinv_acc_discharged_persistent [Persistent R] [RankEq (Rank.max r₁ r₂) r]
    [InDomain GF r] (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{IProp GF} discharged k ={E}=∗ R := by
  iintro #I #D
  imod oinv_acc_discharged E N k q P R hN $$ I with H
  icases H $$ D with ⟨#HR, Hclose⟩
  imod Hclose $$ [] with -
  · iapply (variant_unfold k q P R).2
    iright
    isplitl []
    · iexact D
    · iexact HR
  · imodintro
    iexact HR

theorem oinv_alloc_assigned [e : RankEq (Rank.max r₁ r₂) r] [InDomain GF r] :
    assigned k q ∗ P ⊢@{IProp GF} |={E}=> oinv N k q P R := by
  obtain ⟨rfl⟩ := e
  unfold oinv
  iintro H
  iapply inv_alloc N E
  iapply (variant_unfold k q P R).2
  ileft
  iexact H

theorem oinv_alloc_discharged [e : RankEq (Rank.max r₁ r₂) r] [InDomain GF r] :
    discharged k ∗ R ⊢@{IProp GF} |={E}=> oinv N k q P R := by
  obtain ⟨rfl⟩ := e
  unfold oinv
  iintro H
  iapply inv_alloc N E
  iapply (variant_unfold k q P R).2
  iright
  iexact H

end Rules

end OSat

end Lantana.Model
