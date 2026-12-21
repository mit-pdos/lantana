/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World
public import Lantana.Model.Inv

/-! # Tests of the invariants over obligations

At the base of `LantanaTest/Model/World.lean`, under any bound that contains the ranks of the
contents and at any interpretation that reads native labels: the ranks found for an invariant
over an obligation, from its bodies; an invariant allocated with half of the user's assignment
and opened with the other half, whose discharged branch is refuted; a persistent body read once
the obligation is discharged; and an invariant over an obligation that stores an invariant. See
`Lantana/Model/Inv.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.Inv

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex Lantana Lantana.Model
open Ordinals (Ordinal)
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  [NativeLabel U] {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF} [ReadsNative D]
  {β : Bound Ordinal.{2}} [RankIn Rank.zero β] {E : NSet Name}

/-! ## Ranks -/

/-- Over bodies of the least rank, the invariant has the next rank. -/
example (N : NSet Name) (k : OblId) (P R : iProp Base GF) [HasRank P Rank.zero]
    [HasRank R Rank.zero] : HasRank (OPreds.oblInv N k P R) (Rank.succ Rank.zero) :=
  inferInstance

/-- The content has the larger rank of its bodies, here an invariant, and the invariant the next
one. -/
example (N N' : NSet Name) (k : OblId) (q : Qp) (P Q : iProp Base GF) [HasRank P Rank.zero]
    [HasRank Q Rank.zero] :
    HasRank (OSat.oinv N k q P (invP N' Q)) (Rank.succ (Rank.succ Rank.zero)) :=
  inferInstance

/-! ## Allocation and opening -/

/-- Half of the user's assignment allocates the invariant with `P`; the other half opens it, and
the body is the assigned branch, since the discharged one contradicts the half kept. -/
example (N : NSet Name) [InfiniteNames N] (k : OblId) (P : iProp Base GF) [HasRank P Rank.zero]
    (hN : N ⊆ E) :
    OPreds.oblAssigned k 1 ∗ P ⊢
      fupd β (dec D) E E iprop(OPreds.oblAssigned k (Qp.half 1) ∗ OPreds.oblInv N k P emp) := by
  have hsplit := (OPreds.oblAssigned_fractional (B := Base) (GF := GF) k).fractional
    (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at hsplit
  iintro ⟨Ha, HP⟩
  icases hsplit.1 $$ Ha with ⟨Ha, Ha'⟩
  imod OPreds.oblInv_alloc_assigned (D := D) (β := β) E N k P emp $$ Ha HP with #Hinv
  imod OPreds.oblInv_acc (D := D) E N k P emp hN $$ Hinv with ⟨HV, Hclose⟩
  unfold OPreds.oblVariant
  icases HV with (HV | ⟨Hd, -⟩)
  · imod Hclose $$ [HV] with -
    · ileft
      iexact HV
    imodintro
    iframe Ha' Hinv
  · iexfalso
    iapply OPreds.oblAssigned_discharged_false k _ $$ Ha' Hd

/-- A persistent body is read out of the invariant once the obligation is discharged. -/
example (N : NSet Name) (k : OblId) (q : Qp) (P : iProp Base GF) [HasRank P Rank.zero]
    (φ : Prop) (hN : N ⊆ E) :
    OSat.oinv N k q P iprop(⌜φ⌝) ∗ OSat.discharged k ⊢ fupd β (dec D) E E iprop(⌜φ⌝) := by
  iintro ⟨#I, #Hd⟩
  iapply OSat.oinv_acc_discharged_persistent (D := D) E N k q P iprop(⌜φ⌝) hN $$ I Hd

/-- An invariant over a discharged obligation that stores an invariant, under a bound that
contains its rank. -/
example (N N' : NSet Name) [InfiniteNames N] (k : OblId) (Q : iProp Base GF) [HasRank Q Rank.zero]
    [RankIn 1 β] :
    OSat.discharged k ∗ invP N' Q ⊢
      fupd β (dec D) E E (OSat.oinv N k (Qp.half 1) emp (invP N' Q)) :=
  OSat.oinv_alloc_discharged E N k _ _ _

end LantanaTest.Model.Inv
