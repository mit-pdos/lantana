module

public import NoStepIndex.Model.Inv.Invariants

/-! # Extending the domain and the decoder

The masked updates depend on a domain `S` of cells and a decoder `d` only through `fupd S d`. The
pair `(S', d')` extends `(S, d)` (`FUpdLe`) when the domain grows and every masked update over `S`
at `d` is one over `S'` at `d'`. That is so when the domain is larger and the decoder agrees with
the smaller one on the labels admitted by the smaller domain (`FUpdLe.of_subset_decAgree`); it may
be arbitrary on the labels admitted only by the added cells, which is what the domain is for. The
weakest precondition is monotone in this order (`ProgramLogic/WeakestPre/Simulation.lean`). In the
tower a domain is the cells under a bound, and a larger bound with an interpretation that agrees
under the smaller one gives an extension (`Model/InvTower/FUpdLe.lean`), by which a proof is
carried to a larger bound. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Registry Iris.Std.LawfulSet

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K]

/-- `(S', d')` extends `(S, d)`: the domain grows and every masked update over `S` at `d` is one
over `S'` at `d'`. The domain lets the decoder grow with it: `d'` is free on the labels admitted
only by the cells of `S'` outside `S` (`FUpdLe.of_subset_decAgree`), as at the cells of rank
below a higher rank (`fupdLe_below_dec`). -/
structure FUpdLe (S : NSet Ce) (d : K → PROP) (S' : NSet Ce) (d' : K → PROP) : Prop where
  /-- The domain grows. -/
  subset : S ⊆ S'
  /-- Every masked update over `S` at `d` is one over `S'` at `d'`. -/
  fupd_le : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P

namespace FUpdLe

variable {S S' S'' : NSet Ce} {d d' d'' : K → PROP}

omit [BIAffine PROP] in
theorem refl (S : NSet Ce) (d : K → PROP) : FUpdLe S d S d :=
  ⟨subset_refl, fun _ _ _ => .rfl⟩

omit [BIAffine PROP] in
theorem trans (h₁ : FUpdLe S d S' d') (h₂ : FUpdLe S' d' S'' d'') : FUpdLe S d S'' d'' :=
  ⟨subset_trans h₁.subset h₂.subset, fun E₁ E₂ P => (h₁.fupd_le E₁ E₂ P).trans (h₂.fupd_le E₁ E₂ P)⟩

theorem of_subset (h : S ⊆ S') : FUpdLe S d S' d :=
  ⟨h, fun _ _ _ => fupd_mono_domain h⟩

omit [BIAffine PROP] in
theorem of_decAgree (h : DecAgree S d d') : FUpdLe S d S d' :=
  ⟨subset_refl, fun _ _ _ => (fupd_congr_on h).1⟩

theorem of_subset_decAgree (hS : S ⊆ S') (h : DecAgree S d d') : FUpdLe S d S' d' :=
  (of_decAgree h).trans (of_subset hS)

omit [BIAffine PROP] in
theorem fupd_mask (h : FUpdLe S d S' d') {E E' : NSet Nm} {P : PROP} (hE : E ⊆ E') :
    fupd S d E E P ⊢ fupd S' d' E' E' P :=
  (h.fupd_le E E P).trans (fupd_mask_mono hE)

theorem inv_acc (h : FUpdLe S d S' d') {E N : NSet Nm} {c : K}
    (hS : ∀ k, admits (PROP := PROP) k c → k ∈ S) (hNE : N ⊆ E) :
    inv N c ⊢ fupd S' d' E (E \ N) iprop(d c ∗ (d c -∗ fupd S' d' (E \ N) E emp)) :=
  (NoStepIndex.inv_acc hS hNE).trans <|
    (fupd_mono (sep_mono_right (wand_mono_right (h.fupd_le _ _ _)))).trans (h.fupd_le _ _ _)

end FUpdLe

end NoStepIndex

end
