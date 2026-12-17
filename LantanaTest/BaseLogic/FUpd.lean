/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic
public import Lantana.BaseLogic.Ranks

/-! # Tests of the fancy update and invariants

At a closed world (the tokens of cancelable invariants, the registry of invariants at the ranks,
native labels only), then at any world: allocating and opening invariants with `iinv`, an
invariant inside an invariant, cancelable invariants, soundness; last, that the names of the laws
resolve to Lantana's inside `namespace Lantana`.
See `Lantana/BaseLogic/FUpd.lean`. -/

namespace LantanaTest.BaseLogic.FUpd

open Iris Iris.BI Iris.ProofMode Lantana

/-- The tokens of cancelable invariants at index `0`, the registry of invariants at the ranks,
native labels only. A `def`: instances stated over a generic `GF` are not found at a reducible
signature. -/
noncomputable def TestGF : WorldSig.{0} where
  G := fun
    | 0 => ⟨ULift.{1} Qp⟩
    | _ => ⟨ULift.{1} Unit⟩
  F := NoStepIndex.Over NoStepIndex.NativeOnly NoStepIndex.RegF
  U := NoStepIndex.NativeOnly

noncomputable instance : CInvG TestGF where
  inv := ElemG.ofEqLift 0 rfl

/-- The interpretation of the native labels: a raw predicate reads as its lift. -/
noncomputable def interp₀ :
    (r : TestGF.I) → TestGF.U (Carrier (GRes TestGF.G) TestGF.F r) → IProp TestGF :=
  NoStepIndex.nativeOnlyDec

instance : Stratified interp₀ := NoStepIndex.nativeOnlyDec_stratified

instance : ReadsNative interp₀ := NoStepIndex.nativeOnlyDec_readsNative

/-- The invariant state that reads the native labels by `interp₀`. -/
noncomputable instance testInvGS : InvGS TestGF := ⟨interp₀⟩

/-! The fancy update of `IProp TestGF` is the tower's. -/

example (P : IProp TestGF) : iprop(|={⊤}=> P) = InvGS.fupd (GF := TestGF) ⊤ ⊤ P := rfl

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
  refine fupd_soundness UCMRA.unit_valid (?_ : _ ⊢@{IProp TestGF} _)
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

/-! ## Any world -/

section Generic

variable {GF : WorldSig} [InvGS GF] {N : Namespace}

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

end Generic

end LantanaTest.BaseLogic.FUpd

/-! ## Names of the laws inside `namespace Lantana`

Under `open Iris Iris.BI NoStepIndex` they resolve to Lantana's: in term mode, with `iapply` and
with `imod`. -/

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex

variable {GF : WorldSig} [InvGS GF] {E E₁ E₂ : CoPset} {P Q : IProp GF}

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
