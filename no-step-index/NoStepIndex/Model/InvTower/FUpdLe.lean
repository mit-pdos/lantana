module

public import NoStepIndex.Model.InvTower.Registry
public import NoStepIndex.Model.Inv.FUpdLe

/-! # Extending the domain and the decoder in the tower

The extension of a domain and a decoder (`Model/Inv/FUpdLe.lean`) in the tower: a cell admits only
the labels of its own rank, so over the cells of rank below `b` the decoders `dec D` and `dec D'`
agree when `D` and `D'` agree on the labels of the ranks below `b` (`decAgree_dec`). The resulting
extensions, to a larger bound (`fupdLe_below`) and, under a rank, to an interpretation that agrees
below the smaller rank (`fupdLe_below_dec`), carry a weakest precondition to a larger bound and
change the interpretation of the labels above a rank. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Registry Iris.Std.LawfulSet

universe u v

/-! ## Locality of the decoder in the tower -/

section decoder

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {D D' : (r : I) → LabelAt B GF U r → IProp I B GF} {S : NSet (IName I)} {b : I}

theorem decAgree_dec_of_subset (hS : S ⊆ below (.rank b))
    (h : ∀ r, r < b → ∀ x, D r x ⊣⊢ D' r x) : DecAgree S (dec D) (dec D') := by
  intro k c hk ha
  obtain ⟨s, x⟩ := c
  have hs : s < b := by
    rw [show s = k.1 from admits_iff.mp ha]
    exact mem_below_rank.1 (hS k hk)
  exact h s hs x

theorem decAgree_dec (h : ∀ r, r < b → ∀ x, D r x ⊣⊢ D' r x) :
    DecAgree (below (.rank b)) (dec D) (dec D') :=
  decAgree_dec_of_subset subset_refl h

end decoder

/-! ## Extensions in the tower -/

section fupdLe

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {D D' : (r : I) → LabelAt B GF U r → IProp I B GF} {d : Label I B GF U → IProp I B GF}
  {β β' : Bound I} {b b' : I}

theorem fupdLe_below [h : BoundLe β β'] : FUpdLe (below β) d (below β') d :=
  .of_subset h.subset

theorem fupdLe_below_dec (h : b ≤ b') (hD : ∀ r, r < b → ∀ x, D r x ⊣⊢ D' r x) :
    FUpdLe (below (.rank b)) (dec D) (below (.rank b')) (dec D') :=
  .of_subset_decAgree (below_mono h) (decAgree_dec hD)

end fupdLe

end NoStepIndex

end
