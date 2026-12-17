import NoStepIndex.Model.Inv.Invariants

/-! # The order on worlds

A world is a domain `S` of invariant names with a decoder `d`; the masked updates depend on it
only through `fupd S d`. The world `(S', d')` extends `(S, d)` (`FUpdLe`) when the domain
grows and every masked update of the smaller world is one of the larger. That is so when the
domain is larger and the decoder agrees with the smaller one on the labels admitted by the
smaller domain (`FUpdLe.of_subset_decAgree`); it may be arbitrary on the labels admitted only
by the added names. The judgment is monotone in this order
(`ProgramLogic/WeakestPre/FUpdLe.lean`). -/

namespace NoStepIndex
open Iris BI Registry

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

/-- The world `(S', d')` extends the world `(S, d)`: the domain grows and every masked update
of the smaller world is one of the larger. -/
structure FUpdLe (S : NSet Nm) (d : K → PROP) (S' : NSet Nm) (d' : K → PROP) : Prop where
  /-- The domain grows. -/
  subset : NSet.Subset S S'
  /-- Every masked update of the smaller world is one of the larger. -/
  fupd_le : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P

namespace FUpdLe

variable {S S' S'' : NSet Nm} {d d' d'' : K → PROP}

omit [BIAffine PROP] in
theorem refl (S : NSet Nm) (d : K → PROP) : FUpdLe S d S d :=
  ⟨NSet.Subset.refl S, fun _ _ _ => .rfl⟩

omit [BIAffine PROP] in
theorem trans (h₁ : FUpdLe S d S' d') (h₂ : FUpdLe S' d' S'' d'') : FUpdLe S d S'' d'' :=
  ⟨h₁.subset.trans h₂.subset, fun E₁ E₂ P => (h₁.fupd_le E₁ E₂ P).trans (h₂.fupd_le E₁ E₂ P)⟩

theorem of_subset (h : NSet.Subset S S') : FUpdLe S d S' d :=
  ⟨h, fun _ _ _ => fupd_mono_domain h⟩

omit [BIAffine PROP] in
theorem of_decAgree (h : DecAgree S d d') : FUpdLe S d S d' :=
  ⟨NSet.Subset.refl S, fun _ _ _ => (fupd_congr_on h).1⟩

theorem of_subset_decAgree (hS : NSet.Subset S S') (h : DecAgree S d d') : FUpdLe S d S' d' :=
  (of_decAgree h).trans (of_subset hS)

omit [BIAffine PROP] in
theorem fupd_mask (h : FUpdLe S d S' d') {E E' : NSet Nm} {P : PROP}
    (hE : NSet.Subset E E') : fupd S d E E P ⊢ fupd S' d' E' E' P :=
  (h.fupd_le E E P).trans (fupd_mask_mono hE)

theorem inv_acc (h : FUpdLe S d S' d') {E N : NSet Nm} {c : K} (hNS : NSet.Subset N S)
    (hNE : NSet.Subset N E) :
    inv N c ⊢
      fupd S' d' E (NSet.diff E N) iprop(d c ∗ (d c -∗ fupd S' d' (NSet.diff E N) E emp)) :=
  (NoStepIndex.inv_acc hNS hNE).trans <|
    (fupd_mono (sep_mono_right (wand_mono_right (h.fupd_le _ _ _)))).trans (h.fupd_le _ _ _)

end FUpdLe

end NoStepIndex
