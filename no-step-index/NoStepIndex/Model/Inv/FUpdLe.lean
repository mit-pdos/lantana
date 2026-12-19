module

public import NoStepIndex.Model.Inv.Invariants

/-! # A larger bound and another decoder

`FUpdLe`, the order along which a proof moves to a larger bound and another decoder. A masked
update reads its decoder only at the labels of the ranks that its bound contains
(`fupd_congr_on`), so an interpretation that agrees below the smaller rank gives an extension to
a larger rank (`fupdLe_below_dec`), while it changes the labels above.

## Main statements
`FUpdLe`, `fupd_congr_on`, `fupdLe_below_dec` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.Std.LawfulSet

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}

/-! ## Locality of the decoder -/

section DecAgree

/-- The decoders `d` and `d'` agree on the labels of every rank that the bound `β` contains. -/
def DecAgree (β : Bound I) (d d' : Label I B GF U → IProp I B GF) : Prop :=
  ∀ c : Label I B GF U, RankIn c.1 β → (d c ⊣⊢ d' c)

variable {β : Bound I} {d d' : Label I B GF U → IProp I B GF} {E₁ E₂ : NSet Name}
  {P : IProp I B GF}

theorem fupd_congr_on [InvIn GF U] (h : DecAgree β d d') :
    fupd β d E₁ E₂ P ⊣⊢ fupd β d' E₁ E₂ P :=
  have hw : wsat (below β) d ⊣⊢ wsat (below β) d' :=
    wsat_congr_on fun k hk x => h ⟨k.1, x⟩ (RankIn.of_mem hk)
  wand_congr (sep_congr_left hw) ⟨bupd_mono (sep_mono_left hw.1), bupd_mono (sep_mono_left hw.2)⟩

variable {D D' : (r : I) → LabelAt B GF U r → IProp I B GF} {b : I}

theorem decAgree_dec (h : ∀ r, r < b → ∀ x, D r x ⊣⊢ D' r x) :
    DecAgree (.rank b) (dec D) (dec D') :=
  fun ⟨r, x⟩ hr => h r (RankIn.lt (h := hr)) x

end DecAgree

/-! ## Extensions -/

variable [InvIn GF U]

/-- `(β', d')` extends `(β, d)`: the bound grows and every masked update under `β` at `d` is one
under `β'` at `d'`. The decoder may grow with the bound: `d'` is free on the labels of the ranks
that `β'` contains and `β` does not (`fupdLe_below_dec`). -/
structure FUpdLe (β : Bound I) (d : Label I B GF U → IProp I B GF) (β' : Bound I)
    (d' : Label I B GF U → IProp I B GF) : Prop where
  /-- The bound grows. -/
  boundLe : BoundLe β β'
  /-- Every masked update under `β` at `d` is one under `β'` at `d'`. -/
  fupd_le : ∀ (E₁ E₂ : NSet Name) (P : IProp I B GF), fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P

namespace FUpdLe

variable {β β' β'' : Bound I} {d d' d'' : Label I B GF U → IProp I B GF}

theorem refl (β : Bound I) (d : Label I B GF U → IProp I B GF) : FUpdLe β d β d :=
  ⟨BoundLe.refl β, fun _ _ _ => .rfl⟩

theorem trans (h₁ : FUpdLe β d β' d') (h₂ : FUpdLe β' d' β'' d'') : FUpdLe β d β'' d'' :=
  ⟨⟨subset_trans h₁.boundLe.subset h₂.boundLe.subset⟩,
    fun E₁ E₂ P => (h₁.fupd_le E₁ E₂ P).trans (h₂.fupd_le E₁ E₂ P)⟩

theorem of_decAgree (h : DecAgree β d d') : FUpdLe β d β d' :=
  ⟨BoundLe.refl β, fun _ _ _ => (fupd_congr_on h).1⟩

theorem invAt_acc {D : (r : I) → LabelAt B GF U r → IProp I B GF} (h : FUpdLe β (dec D) β' d')
    {E N : NSet Name} {r : I} (x : LabelAt B GF U r) [RankIn r β] (hNE : N ⊆ E) :
    invAt N r x ⊢ fupd β' d' E (E \ N) iprop(D r x ∗ (D r x -∗ fupd β' d' (E \ N) E emp)) :=
  (NoStepIndex.invAt_acc x hNE).trans <|
    (fupd_mono (sep_mono_right (wand_mono_right (h.fupd_le _ _ _)))).trans (h.fupd_le _ _ _)

end FUpdLe

section fupdLe

variable {D D' : (r : I) → LabelAt B GF U r → IProp I B GF} {d : Label I B GF U → IProp I B GF}
  {β β' : Bound I} {b b' : I}

theorem fupdLe_below [h : BoundLe β β'] : FUpdLe β d β' d :=
  ⟨h, fun _ _ _ => fupd_mono_bound⟩

theorem fupdLe_below_dec (h : b ≤ b') (hD : ∀ r, r < b → ∀ x, D r x ⊣⊢ D' r x) :
    FUpdLe (.rank b) (dec D) (.rank b') (dec D') :=
  (FUpdLe.of_decAgree (decAgree_dec hD)).trans (fupdLe_below (h := ⟨below_mono h⟩))

end fupdLe

end NoStepIndex

end
