/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for Lantana's fancy update and invariants: a closed world `TestGF` (ranks `Nat`, the
tokens of cancelable invariants, no application labels) at the empty interpretation `testInvGS`
and the full domain `testInvDomain`; then any world with `FullDomain`: `iinv` under `|={⊤}=>`,
an invariant inside an invariant, and the first test over a cut, lifted; last, the names of the
laws inside `namespace Lantana`. -/

namespace LantanaTest.FUpd

open Iris Iris.BI Iris.ProofMode Lantana

/-- No application labels. -/
abbrev U₀ : Type → Type := fun _ => PEmpty

/-- Ranks `Nat`, the tokens of cancelable invariants at index `0`, no application labels. A
`def`: instances stated over a generic `GF` are not found at a reducible signature. -/
noncomputable def TestGF : WorldSig.{0} where
  I := Nat
  G := fun
    | 0 => ⟨Qp⟩
    | _ => ⟨Unit⟩
  U := U₀

noncomputable instance : CInvG TestGF where
  inv := NoStepIndex.ElemG.ofEq 0 rfl

/-- The empty interpretation. -/
noncomputable def interp₀ :
    (r : TestGF.I) → TestGF.U (Carrier (GRes TestGF.G) TestGF.U r) → IProp TestGF :=
  fun _ u => nomatch u

instance : Stratified interp₀ := ⟨fun _ u => nomatch u⟩

/-- The empty interpretation. -/
noncomputable instance testInvGS : InvGS TestGF := ⟨interp₀⟩

/-- The full domain. -/
@[reducible] noncomputable instance testInvDomain : InvDomain TestGF := InvDomain.full

/-! The fancy update of `IProp TestGF` is the tower's, and every rank is in the domain. -/

example (P : IProp TestGF) :
    iprop(|={⊤}=> P) = (InvDomain.invGS (GF := TestGF)).fupd ⊤ ⊤ P := rfl

example : FullDomain TestGF := inferInstance

example (r : TestGF.I) : InDomain TestGF r := inferInstance

section Invariants

variable {N : Namespace} {r : TestGF.I}

/-- Allocate an invariant and open it with `iinv`. -/
example (P : IProp TestGF) [Persistent P] [HasRank P r] : ⊢ P -∗ |={⊤}=> P := by
  iintro HP
  imod inv_alloc N ⊤ P $$ HP with #Hinv
  iinv Hinv with #HP Hclose
  imod Hclose $$ HP with -
  imodintro
  iexact HP

/-- `iinv` without closing hypothesis. -/
example {P : IProp TestGF} [HasRank P r] : inv N iprop(<pers> P) ={⊤}=∗ P := by
  iintro #Hinv
  iinv Hinv with #H
  imodintro
  isplit
  · iexact H
  · imodintro
    iexact H

/-- `iinv` with a mask given by a hypothesis. -/
example {E} {P : IProp TestGF} [HasRank P r] {h : ↑N ⊆ E} :
    inv N iprop(<pers> P) ={E}=∗ P := by
  iintro #Hinv
  iinv Hinv with #H Hclose
  imod Hclose $$ H
  imodintro
  iexact H

/-- Opening an invariant gives its body. -/
example {P : IProp TestGF} [HasRank P r] (h : ↑N ⊆ (⊤ : CoPset)) :
    inv N P ={⊤}=∗ True := by
  iintro #Hinv
  imod inv_acc h $$ Hinv with ⟨HP, Hclose⟩
  iapply Hclose $$ HP

/-- A cancelable invariant: allocate, open with `iinv` and a fraction of the token, cancel. -/
example (P : IProp TestGF) [HasRank P r] (h : ↑N ⊆ (⊤ : CoPset)) : ⊢ P ={⊤}=∗ P := by
  iintro HP
  imod CancelableInvariant.alloc ⊤ N P $$ HP with ⟨%γ, #Hinv, Htok⟩
  iinv Hinv $$ Htok with ⟨HP, Htok⟩ Hclose
  imod Hclose $$ HP
  imod CancelableInvariant.cancel ⊤ h $$ Hinv Htok with HP
  imodintro
  iexact HP

/-- Soundness: a pure fact stored in an invariant, read under the update. -/
example (φ : Prop) (hφ : φ) : φ := by
  refine fupd_soundness (G := InvDomain.invGS (GF := TestGF)) UCMRA.unit_valid ?_
  iintro -
  imod inv_alloc N ⊤ iprop(⌜φ⌝) $$ [] with #Hinv
  · ipureintro; exact hφ
  iinv Hinv with %h Hclose
  imod Hclose $$ []
  · ipureintro; exact h
  imodintro
  ipureintro
  exact h

end Invariants

/-! ## Any world with every rank in the domain -/

section Generic

variable {GF : WorldSig} [InvGS GF] [InvDomain GF] [FullDomain GF] {N : Namespace}

/-- `iinv` on an invariant under `|={⊤}=>`. -/
example (P Q : IProp GF) {r : GF.I} [HasRank P r] : inv N P ∗ (P -∗ P ∗ Q) ⊢ |={⊤}=> Q := by
  iintro ⟨#Hinv, Huse⟩
  iinv Hinv with HP Hclose
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose $$ HP
  imodintro
  iexact HQ

/-- An invariant inside an invariant: the rank of the outer body is found by instance search. -/
example (P Q R : IProp GF) {r s : GF.I} [HasRank P r] [HasRank Q s] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ |={⊤}=> R := by
  have h₁ : (↑(N.@1) : CoPset) ⊆ ⊤ \ ↑(N.@2) := fun _ hp => CoPset.in_diff.2
    ⟨CoPset.mem_full, fun h => ndot_ne_disjoint N (show (1 : Nat) ≠ 2 by decide) _ ⟨hp, h⟩⟩
  iintro ⟨HP, HQ, Huse⟩
  imod inv_alloc (N.@1) ⊤ P $$ HP with #Hinner
  imod inv_alloc (N.@2) ⊤ iprop(inv (N.@1) P ∗ Q) $$ [HQ] with #Houter
  · isplitr
    · iexact Hinner
    · iexact HQ
  iinv Houter with ⟨#Hinner', HQ⟩ Hclose
  iinv Hinner' with HP Hclose'
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · isplitr
    · iexact Hinner'
    · iexact HQ
  imodintro
  iexact HR

/-- The first test over the cut at a rank `b` above the body's, lifted to the whole domain. -/
example (P Q : IProp GF) {r b : GF.I} [HasRank P r] (hrb : r < b) :
    P ∗ (P -∗ P ∗ Q) ⊢ |={⊤}=> Q := by
  refine Entails.trans ?_
    (fupd_lift_cut (b := b) (fun k _ => FullDomain.mem k) CoPset.subseteq_top)
  letI : InvDomain GF := InvDomain.cut b
  haveI := InDomain.cut_of_lt hrb
  iintro ⟨HP, Huse⟩
  imod inv_alloc N ⊤ P $$ HP with #Hinv
  iinv Hinv with HP Hclose
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose $$ HP
  imodintro
  iexact HQ

/-- The update over the cut has a rank, found by instance search, so it can be stored. -/
example (P : IProp GF) {r b : GF.I} [HasRank P r] :
    HasRank (letI := InvDomain.cut b; iprop(|={⊤}=> P)) (Rank.max b r) :=
  inferInstance

end Generic

end LantanaTest.FUpd

/-! The laws resolve to Lantana's inside `namespace Lantana` under `open Iris Iris.BI NoStepIndex`:
in term mode, with `iapply` and with `imod`. -/

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex

variable {GF : WorldSig} [InvGS GF] [InvDomain GF] {E E₁ E₂ : CoPset} {P Q : IProp GF}

example (h : P ⊢ Q) : (|={E₁,E₂}=> P) ⊢ |={E₁,E₂}=> Q := fupd_mono h

example : P ⊢ |={E}=> P := fupd_intro

example : (|={E₁,E₂}=> P) ∗ Q ⊢ |={E₁,E₂}=> P ∗ Q := fupd_frame_right

example (h : E₂ ⊆ E₁) : P ⊢ |={E₁,E₂}=> P := by
  iintro HP
  iapply fupd_mask_intro h
  iintro -
  iexact HP

example (h : E₂ ⊆ E₁) : P ⊢ |={E₁}=> P := by
  iintro HP
  imod fupd_mask_subseteq h with Hclose
  imod Hclose
  imodintro
  iexact HP

example {φ : Prop} : (P -∗ |={E}=> ⌜φ⌝) ∗ P ⊢ |={E}=> ⌜φ⌝ ∗ P := fupd_pure_keep

end Lantana
