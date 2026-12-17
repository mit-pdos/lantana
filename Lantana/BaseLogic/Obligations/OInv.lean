/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Invariants
public import Lantana.BaseLogic.Obligations.OSat

/-! # Invariants over the state of an obligation

An invariant whose content depends on the state of an obligation `k`: `P` while `k` is
assigned, `R` once it is discharged. The invariant holds a fraction `q` of the assignment, so
that opening it with any other fraction pins the assigned state, and opening it with
`OSat.discharged k` pins the discharged one.
See `docs/model.md`, §3.
-/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode

namespace OSat

section Variant

variable {PROP : Type _} {G : GSig} [GhostG PROP G] [OSatGS_gen G]

/-- The content of an obligation invariant. -/
def variant (k : OblId) (q : Qp) (P R : PROP) : PROP :=
  iprop((assigned k q ∗ P) ∨ (discharged k ∗ R))

theorem variant_unfold (k : OblId) (q : Qp) (P R : PROP) :
    variant k q P R ⊣⊢ (assigned k q ∗ P) ∨ (discharged k ∗ R) := .rfl

end Variant

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] [DecGS PROP K]
  [OSatGS_gen G]

/-- The invariant over the state of obligation `k`. -/
def oinv (N : Namespace) (k : OblId) (q : Qp) (P R : PROP) {c : K}
    [Stored (variant k q P R) c] : PROP :=
  Lantana.inv N (variant k q P R)

instance oinv_persistent (N : Namespace) (k : OblId) (q : Qp) (P R : PROP) {c : K}
    [Stored (variant k q P R) c] : Persistent (oinv N k q P R) := by
  unfold oinv; infer_instance

section Rules

variable (E : CoPset) (N : Namespace) (k : OblId) (q : Qp) (P R : PROP) {c : K}
  [Stored (variant k q P R) c]

theorem oinv_acc (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{PROP}
      |={E, E \ ↑N}=> variant k q P R ∗ (variant k q P R ={E \ ↑N, E}=∗ True) := by
  unfold oinv
  iintro #I
  iapply inv_acc hN $$ I

/-- Opening with any fraction of the assignment pins the assigned branch. -/
theorem oinv_acc_assigned (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{PROP} |={E, E \ ↑N}=> ∀ q', assigned k q' -∗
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
theorem oinv_acc_discharged (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{PROP} |={E, E \ ↑N}=> discharged k -∗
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
theorem oinv_acc_discharged_persistent [Persistent R] (hN : ↑N ⊆ E) :
    oinv N k q P R ⊢@{PROP} discharged k ={E}=∗ R := by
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

theorem oinv_alloc_assigned :
    assigned k q ∗ P ⊢@{PROP} |={E}=> oinv N k q P R := by
  unfold oinv
  iintro H
  iapply inv_alloc N E
  iapply (variant_unfold k q P R).2
  ileft
  iexact H

theorem oinv_alloc_discharged :
    discharged k ∗ R ⊢@{PROP} |={E}=> oinv N k q P R := by
  unfold oinv
  iintro H
  iapply inv_alloc N E
  iapply (variant_unfold k q P R).2
  iright
  iexact H

end Rules

end OSat

end Lantana.Model
