module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Inv.WorldOrder

/-! # The order on the worlds of the tower

The order on worlds (`Model/Inv/WorldOrder.lean`) in the tower: a name admits only the labels of
its own rank and a native label decodes the same way under every interpretation, so over the
names below `b` the decoders `dec D` and `dec D'` agree when `D` and `D'` agree below `b`
(`decAgree_dec`). The resulting extensions of worlds, to the names below a larger rank and an
interpretation that agrees below the smaller one (`subWorld_below`, `subWorld_below_dec`), weaken a
judgment to a larger rank and change the interpretation of the names above a rank. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Registry

universe u v

/-! ## Locality of the decoder in the tower -/

section decoder

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {D D' : (r : I) → U (Carrier B GF r) → IProp I B GF} {S : NSet (IName I)} {r b : I}

theorem decAgree_dec_of_subset (hS : NSet.Subset S (below b))
    (h : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) : DecAgree S (dec D) (dec D') := by
  intro k c hk ha
  obtain ⟨s, x⟩ := c
  have hs : s < b := by
    rw [show s = k.1 from admits_iff.mp ha]
    exact hS k hk
  cases x with
  | inl p => exact .rfl
  | inr u => exact h s hs u

theorem decAgree_dec (h : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) :
    DecAgree (below b) (dec D) (dec D') :=
  decAgree_dec_of_subset (NSet.Subset.refl _) h

end decoder

/-! ## Extensions of the worlds of the tower -/

section subWorld

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {D D' : (r : I) → U (Carrier B GF r) → IProp I B GF} {d : Label I B GF U → IProp I B GF}
  {r b b' : I} {N : Name → Prop}

theorem subWorld_below (h : b ≤ b') : SubWorld (below b) d (below b') d :=
  .of_subset (below_mono h)

theorem subWorld_below_dec (h : b ≤ b') (hD : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) :
    SubWorld (below b) (dec D) (below b') (dec D') :=
  .of_subset_decAgree (below_mono h) (decAgree_dec hD)

end subWorld

end NoStepIndex

end

end
