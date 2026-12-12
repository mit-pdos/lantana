/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import Iris.BI
public import Iris.ProofMode
public import Lantana.BaseLogic.Obligation

/-! # Big separating conjunctions along a pointwise relation between maps

The invariants of the model are big separating conjunctions over the obligation and witness
maps; a round replaces the map by a pointwise related one (`MapForall2 R m₁ m₂`).
`Model.bigSepM_mapForall2` and `Model.bigSepM_mapForall2_bupd` transfer the big conjunction from
`m₁` to `m₂`.
See `docs/model.md`, §5.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap

variable {PROP : Type _} [BI PROP] {A B : Type _}

namespace Model

/-- Transfer a big separating conjunction along `MapForall2 R m₁ m₂`. -/
theorem bigSepM_mapForall2 {R : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 R m₁ m₂) {Φ : Nat → A → PROP} {Ψ : Nat → B → PROP}
    (hΦΨ : ∀ k a b, R k a b → Φ k a ⊢ Ψ k b) :
    ([∗map] k ↦ a ∈ m₁, Φ k a) ⊢ [∗map] k ↦ b ∈ m₂, Ψ k b := by
  induction m₁ using LawfulFiniteMap.induction_on generalizing m₂ with
  | hemp =>
    rw [h.eq_empty]
    exact (BigSepM.bigSepM_empty.1.trans BigSepM.bigSepM_empty.2)
  | hins k a m₁ hk ih =>
    obtain ⟨b, hb, hR⟩ := h.insert_some
    refine (BigSepM.bigSepM_insert hk).1.trans ?_
    refine (sep_mono (hΦΨ k a b hR) (ih (h.delete_of_insert hk))).trans ?_
    exact (BigSepM.bigSepM_delete hb).2

/-- Transfer a big separating conjunction along `MapForall2 R m₁ m₂` under a basic update,
keeping a by-product for every entry of `m₁`. -/
theorem bigSepM_mapForall2_bupd [BIAffine PROP] [BIUpdate PROP] {R : Nat → A → B → Prop}
    {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 R m₁ m₂) {Φ Θ : Nat → A → PROP} {Ψ : Nat → B → PROP}
    (hΦΨ : ∀ k a b, R k a b → Φ k a ⊢ |==> (Ψ k b ∗ Θ k a)) :
    ([∗map] k ↦ a ∈ m₁, Φ k a) ⊢
      |==> (([∗map] k ↦ b ∈ m₂, Ψ k b) ∗ [∗map] k ↦ a ∈ m₁, Θ k a) := by
  induction m₁ using LawfulFiniteMap.induction_on generalizing m₂ with
  | hemp =>
    rw [h.eq_empty]
    iintro -
    imodintro
    isplitl []
    · iapply BigSepM.bigSepM_empty.2
      iempintro
    · iapply BigSepM.bigSepM_empty.2
      iempintro
  | hins k a m₁ hk ih =>
    obtain ⟨b, hb, hR⟩ := h.insert_some
    iintro H
    icases (BigSepM.bigSepM_insert hk).1 $$ H with ⟨Hk, HM⟩
    imod hΦΨ k a b hR $$ Hk with ⟨Hψ, Hθ⟩
    imod ih (h.delete_of_insert hk) $$ HM with ⟨HΨ, HΘ⟩
    imodintro
    isplitl [Hψ HΨ]
    · iapply (BigSepM.bigSepM_delete hb).2
      iframe
    · iapply (BigSepM.bigSepM_insert hk).2
      iframe

end Model

end Lantana
