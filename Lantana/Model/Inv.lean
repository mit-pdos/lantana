/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Preds
public import NoStepIndex.Model.Inv.Invariants

/-! # Invariants over the state of an obligation

An invariant whose content depends on the state of an obligation `k`: `P` while `k` is assigned,
`R` once it is discharged (`OSat.variant`). The invariant holds a fraction `q` of the assignment,
so that opening it with any other fraction pins the assigned state, and opening it with
`OSat.discharged k` pins the discharged one. It is the package's invariant with a native body,
`invP N (OSat.variant k q P R)` (`NoStepIndex/Model/Inv/Invariants.lean`), at the rank found for
the content, the larger rank of `P` and `R`: its rules hold under every bound that contains that
rank, at every interpretation that reads native labels, and from every mask that contains `N`.

`OPreds.oblInv N k P R` is the invariant that the user sees: `k` exists, and the invariant holds a
quarter of the assignment, the user's half being the other half (`OPreds.oblVariant`).
See `docs/model.md`, §3.

## Main statements
`OSat.oinv_acc`, `OSat.oinv_alloc_assigned`, `OSat.oinv_alloc_discharged`,
`OPreds.oblInv_acc`, `OPreds.oblInv_alloc_assigned`, `OPreds.oblInv_alloc_discharged` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

namespace OSat

/-! ## The content -/

/-- The content of an invariant over the obligation `k`: a fraction `q` of the assignment and `P`
while `k` is assigned, `R` once it is discharged. -/
def variant (k : OblId) (q : Qp) (P R : iProp B GF) : iProp B GF :=
  iprop((assigned k q ∗ P) ∨ (discharged k ∗ R))

/-- The content has the larger rank of its two bodies. -/
instance variant_hasRank (k : OblId) (q : Qp) (P R : iProp B GF) {r₁ r₂ t : Ordinal.{2}}
    [HasRank P r₁] [HasRank R r₂] [RankEq (max r₁ r₂) t] :
    HasRank (variant k q P R) t := by
  unfold variant; infer_instance

theorem variant_unfold (k : OblId) (q : Qp) (P R : iProp B GF) :
    variant k q P R ⊣⊢ (assigned k q ∗ P) ∨ (discharged k ∗ R) := .rfl

/-! ## The invariant -/

variable {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U]

/-- The invariant over the state of the obligation `k` in the namespace `N`: the package's
invariant with the native body `variant k q P R`, at the rank `r` found for it. -/
def oinv (N : NSet Name) (k : OblId) (q : Qp) (P R : iProp B GF) {r : Ordinal.{2}}
    [HasRank (variant k q P R) r] : iProp B GF :=
  invP N (variant k q P R)

instance oinv_persistent (N : NSet Name) (k : OblId) (q : Qp) (P R : iProp B GF)
    {r : Ordinal.{2}} [HasRank (variant k q P R) r] : Persistent (oinv N k q P R) := by
  unfold oinv; infer_instance

/-- The invariant has the rank above that of its content. -/
instance oinv_hasRank (N : NSet Name) (k : OblId) (q : Qp) (P R : iProp B GF)
    {r t : Ordinal.{2}} [HasRank (variant k q P R) r] [RankEq (Rank.succ r) t] :
    HasRank (oinv N k q P R) t := by
  unfold oinv; infer_instance

/-! ## The rules -/

section Rules

variable {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF} [ReadsNative D]
  {β : Bound Ordinal.{2}}

variable (E N : NSet Name) (k : OblId) (q : Qp) (P R : iProp B GF) {r : Ordinal.{2}}
  [HasRank (variant k q P R) r] [RankIn r β]

/-- Opening the invariant from a mask that contains `N` yields its content, with the update that
closes it. -/
theorem oinv_acc (hN : N ⊆ E) :
    oinv N k q P R ⊢ fupd β (dec D) E (E \ N)
      iprop(variant k q P R ∗ (variant k q P R -∗ fupd β (dec D) (E \ N) E emp)) := by
  unfold oinv
  exact invP_acc hN

/-- Opening the invariant with a fraction of the assignment pins the assigned state. -/
theorem oinv_acc_assigned (hN : N ⊆ E) :
    oinv N k q P R ⊢ fupd β (dec D) E (E \ N) iprop(∀ q', assigned k q' -∗
      (assigned k q' ∗ assigned k q ∗ P) ∗
        (variant k q P R -∗ fupd β (dec D) (E \ N) E emp)) := by
  iintro I
  imod oinv_acc E N k q P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro %q' A
  iframe Hclose
  icases (variant_unfold k q P R).1 $$ V with (⟨A', HP⟩ | ⟨D, -⟩)
  · iframe
  · iexfalso
    iapply assigned_discharged_false k q' $$ [$A $D]

/-- Opening the invariant with the discharged state yields `R`. -/
theorem oinv_acc_discharged (hN : N ⊆ E) :
    oinv N k q P R ⊢ fupd β (dec D) E (E \ N) iprop(discharged k -∗
      R ∗ (variant k q P R -∗ fupd β (dec D) (E \ N) E emp)) := by
  iintro I
  imod oinv_acc E N k q P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro #D
  iframe Hclose
  icases (variant_unfold k q P R).1 $$ V with (⟨A, -⟩ | ⟨-, HR⟩)
  · iexfalso
    iapply assigned_discharged_false k q $$ [$A $D]
  · iexact HR

/-- A persistent `R` is read out of the invariant once `k` is discharged. -/
theorem oinv_acc_discharged_persistent [Persistent R] (hN : N ⊆ E) :
    oinv N k q P R ⊢ discharged k -∗ fupd β (dec D) E E R := by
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

/-- A fraction of the assignment and `P` allocate the invariant in its assigned branch. -/
theorem oinv_alloc_assigned [InfiniteNames N] :
    assigned k q ∗ P ⊢ fupd β (dec D) E E (oinv N k q P R) := by
  unfold oinv
  iintro H
  iapply invP_alloc N
  iapply (variant_unfold k q P R).2
  ileft
  iexact H

/-- The discharged state and `R` allocate the invariant in its discharged branch. -/
theorem oinv_alloc_discharged [InfiniteNames N] :
    discharged k ∗ R ⊢ fupd β (dec D) E E (oinv N k q P R) := by
  unfold oinv
  iintro H
  iapply invP_alloc N
  iapply (variant_unfold k q P R).2
  iright
  iexact H

end Rules

end OSat

/-! ## The invariant that the user sees -/

namespace OPreds

/-- The content stored at a quarter, with the existence of `k`, is the content the user sees. -/
theorem oblVariant_of_variant (k : OblId) (P R : iProp B GF) :
    OSat.elem k ∗ OSat.variant k (Qp.half (Qp.half 1)) P R ⊢@{iProp B GF} oblVariant k P R := by
  unfold oblVariant oblAssigned oblDischarged
  iintro ⟨#He, H⟩
  icases (OSat.variant_unfold k _ P R).1 $$ H with (⟨Ha, HP⟩ | ⟨Hd, HR⟩)
  · ileft
    iframe Ha HP
    iexact He
  · iright
    iframe Hd HR
    iexact He

/-- The content the user sees is the content stored at a quarter. -/
theorem variant_of_oblVariant (k : OblId) (P R : iProp B GF) :
    oblVariant k P R ⊢@{iProp B GF} OSat.variant k (Qp.half (Qp.half 1)) P R := by
  unfold oblVariant oblAssigned oblDischarged
  iintro (⟨⟨-, Ha⟩, HP⟩ | ⟨⟨-, Hd⟩, HR⟩)
  · iapply (OSat.variant_unfold k _ P R).2
    ileft
    iframe
  · iapply (OSat.variant_unfold k _ P R).2
    iright
    iframe

variable {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U]

/-- A user invariant over the obligation `k`: `k` exists, and `OSat.oinv` at a quarter. -/
def oblInv (N : NSet Name) (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}}
    [HasRank (OSat.variant k (Qp.half (Qp.half 1)) P R) r] : iProp B GF :=
  iprop(OSat.elem k ∗ OSat.oinv N k (Qp.half (Qp.half 1)) P R)

instance oblInv_persistent (N : NSet Name) (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}}
    [HasRank (OSat.variant k (Qp.half (Qp.half 1)) P R) r] : Persistent (oblInv N k P R) := by
  unfold oblInv; infer_instance

/-- The invariant has the rank above that of its content. -/
instance oblInv_hasRank (N : NSet Name) (k : OblId) (P R : iProp B GF) {r t : Ordinal.{2}}
    [HasRank (OSat.variant k (Qp.half (Qp.half 1)) P R) r] [RankEq (Rank.succ r) t] :
    HasRank (oblInv N k P R) t := by
  unfold oblInv; infer_instance

section Rules

variable {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF} [ReadsNative D]
  {β : Bound Ordinal.{2}}

variable (E N : NSet Name) (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}}
  [HasRank (OSat.variant k (Qp.half (Qp.half 1)) P R) r] [RankIn r β]

/-- Half of the user's assignment and `P` allocate the invariant in its assigned branch. -/
theorem oblInv_alloc_assigned [InfiniteNames N] :
    ⊢ oblAssigned k (Qp.half 1) -∗ P -∗ fupd β (dec D) E E (oblInv N k P R) := by
  unfold oblAssigned oblInv
  iintro ⟨#He, Ha⟩ HP
  imod OSat.oinv_alloc_assigned E N k (Qp.half (Qp.half 1)) P R $$ [$Ha $HP] with H
  imodintro
  iframe H
  iexact He

/-- The discharged state and `R` allocate the invariant in its discharged branch. -/
theorem oblInv_alloc_discharged [InfiniteNames N] :
    ⊢ oblDischarged k -∗ R -∗ fupd β (dec D) E E (oblInv N k P R) := by
  unfold oblDischarged oblInv
  iintro ⟨#He, #Hd⟩ HR
  imod OSat.oinv_alloc_discharged E N k (Qp.half (Qp.half 1)) P R $$ [$Hd $HR] with H
  imodintro
  iframe H
  iexact He

/-- Opening the invariant from a mask that contains `N` yields its content as the user sees it,
with the update that closes it. -/
theorem oblInv_acc (hN : N ⊆ E) :
    oblInv N k P R ⊢ fupd β (dec D) E (E \ N)
      iprop(oblVariant k P R ∗ (oblVariant k P R -∗ fupd β (dec D) (E \ N) E emp)) := by
  unfold oblInv
  iintro ⟨#He, #I⟩
  imod OSat.oinv_acc E N k _ P R hN $$ I with ⟨HV, Hclose⟩
  imodintro
  isplitl [HV]
  · iapply oblVariant_of_variant k P R
    iframe HV
    iexact He
  · iintro HV
    iapply Hclose
    iapply variant_of_oblVariant k P R $$ HV

end Rules

end OPreds

end Lantana.Model
