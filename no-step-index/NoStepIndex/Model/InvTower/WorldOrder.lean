import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.Model.Inv.WorldOrder

/-! # The order on the worlds of the tower

The order on worlds (`Model/Inv/WorldOrder.lean`) instantiated in the tower, at the domains built
from the names below a rank (`below b`) and namespaces of one rank (`nspace r N`), and at the
decoders `dec D` (`Model/Ghost/Labels.lean`).

* The domains: the names below a rank are contained in the names below every larger rank
  (`below_mono`), and a namespace of rank `r` in the names below every rank above `r`
  (`nspace_subset_below`).
* The locality of the decoder in the tower: a name admits only the labels of its own rank, and a
  native label decodes the same way under every interpretation `D` of the names. So over a
  domain below `b`, the decoders `dec D` and `dec D'` agree as soon as `D` and `D'` agree on the
  names of the ranks below `b` (`decAgree_dec_of_subset`, `decAgree_dec`).
* The resulting extensions of worlds: the names below a larger rank (`subWorld_below`), and below a
  larger rank with an interpretation that agrees below the smaller one (`subWorld_below_dec`).

These extensions weaken a judgment over the names below a rank to the names below a larger rank
(`ProgramLogic/Level/WeakestPre.lean`) and change the interpretation of the names above a rank
(`ProgramLogic/Formula/Formula.lean`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Registry

universe u v

/-! ## Locality of the decoder in the tower -/

section decoder

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {D D' : (r : I) → U (Carrier B GF r) → IProp I B GF} {S : NSet (IName I)} {r b : I}

/-- Over a domain below `b`, the decoders of two interpretations that agree on the names of the
ranks below `b` agree: an invariant name admits only the labels of its own rank, and native
labels decode the same way under every interpretation. -/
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

/-- Over the names below `b`, the decoders of two interpretations that agree on the names of the
ranks below `b` agree. -/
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

/-- The names below a larger rank `b'`, at the same decoder, extend the names below `b`. -/
theorem subWorld_below (h : b ≤ b') : SubWorld (below b) d (below b') d :=
  .of_subset (below_mono h)

/-- The names below a larger rank `b'`, at the decoder of an interpretation that agrees on the
names of the ranks below `b`, extend the names below `b`. -/
theorem subWorld_below_dec (h : b ≤ b') (hD : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) :
    SubWorld (below b) (dec D) (below b') (dec D') :=
  .of_subset_decAgree (below_mono h) (decAgree_dec hD)

end subWorld

end NoStepIndex

end
