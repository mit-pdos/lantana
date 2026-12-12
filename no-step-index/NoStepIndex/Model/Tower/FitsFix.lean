module

public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Order.BIFix

/-! # Fixed points stay at their rank

The least and greatest fixed points of a monotone operator on families of propositions
(`NoStepIndex/Model/Order/BIFix.lean`) quantify over *all* candidate families, so the closure of
`Fits` under quantifiers (`Fits.forall`, `Fits.exists`) does not apply to them directly. They
still fit at a rank `r` whenever the operator preserves fitting at `r` (`fits_lfp`, `fits_gfp`).

They are the lattice fixed points of the families (`gfp_eq_lattice_gfp`), and the families that
fit at `r` are closed under the meets and joins of that lattice (`fits_sInf_apply`,
`fits_sSup_apply`, below), so this is the closure form of
Knaster–Tarski (`Lattice.gfp_mem_of_sInf_closed`, `Lattice.lfp_mem_of_sSup_closed`).

The operators of the program logic preserve fitting only on some indices (a weakest
precondition fits at `r` only for masks below `r` and postconditions that fit at `r`), so the
lemmas are stated relative to a set `G` of good indices (`fits_lfp_of`, `fits_gfp_of`): the
closed sets are the families that fit at the good indices. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

variable {r : I}

/-! ## A complete sublattice -/

/-- `Fits r` is closed under the meets of the lattice of propositions. -/
theorem fits_sInf {s : IProp I B GF → Prop} (h : ∀ P, s P → Fits r P) :
    Fits r (Lattice.sInf s) :=
  Fits.sForall h

/-- `Fits r` is closed under the joins of the lattice of propositions. -/
theorem fits_sSup {s : IProp I B GF → Prop} (h : ∀ P, s P → Fits r P) :
    Fits r (Lattice.sSup s) :=
  Fits.sExists h

/-- Families that fit at every good index are closed under the meets of the lattice of
families. -/
theorem fits_sInf_apply {A : Type _} {G : A → Prop} {s : (A → IProp I B GF) → Prop}
    (h : ∀ X, s X → ∀ a, G a → Fits r (X a)) (a : A) (ha : G a) :
    Fits r (Lattice.sInf s a) :=
  Fits.sForall fun _ ⟨X, hX, e⟩ => e ▸ h X hX a ha

/-- Families that fit at every good index are closed under the joins of the lattice of
families. -/
theorem fits_sSup_apply {A : Type _} {G : A → Prop} {s : (A → IProp I B GF) → Prop}
    (h : ∀ X, s X → ∀ a, G a → Fits r (X a)) (a : A) (ha : G a) :
    Fits r (Lattice.sSup s a) :=
  Fits.sExists fun _ ⟨X, hX, e⟩ => e ▸ h X hX a ha

/-- The lattice greatest fixed point of a monotone operator that preserves `Fits r` fits at `r`
(the closure form). -/
theorem fits_lattice_gfp {F : IProp I B GF → IProp I B GF} (hF : Lattice.Monotone F)
    (hFS : ∀ P, Fits r P → Fits r (F P)) : Fits r (Lattice.gfp F) :=
  Lattice.gfp_mem_of_sInf_closed hF (fun _ => fits_sInf) hFS

/-- The lattice least fixed point of a monotone operator that preserves `Fits r` fits at `r`
(the closure form). -/
theorem fits_lattice_lfp {F : IProp I B GF → IProp I B GF} (hF : Lattice.Monotone F)
    (hFS : ∀ P, Fits r P → Fits r (F P)) : Fits r (Lattice.lfp F) :=
  Lattice.lfp_mem_of_sSup_closed hF (fun _ => fits_sSup) hFS

/-! ## Fixed points -/

variable {A : Type _} {F : (A → IProp I B GF) → (A → IProp I B GF)}

/-- The greatest fixed point fits at `r` at every good index, if the operator preserves fitting
at `r` on the good indices. -/
theorem fits_gfp_of (G : A → Prop) (hmono : Mono F)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (F X a)) {a : A}
    (ha : G a) : Fits r (gfp F a) := by
  rw [gfp_eq_lattice_gfp]
  exact Lattice.gfp_mem_of_sInf_closed (S := fun X => ∀ a, G a → Fits r (X a)) hmono
    (fun _ h => fits_sInf_apply h) hF a ha

/-- The least fixed point fits at `r` at every good index, if the operator preserves fitting at
`r` on the good indices. -/
theorem fits_lfp_of (G : A → Prop) (hmono : Mono F)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (F X a)) {a : A}
    (ha : G a) : Fits r (lfp F a) := by
  rw [lfp_eq_lattice_lfp]
  exact Lattice.lfp_mem_of_sSup_closed (S := fun X => ∀ a, G a → Fits r (X a)) hmono
    (fun _ h => fits_sSup_apply h) hF a ha

/-- The greatest fixed point of an operator that preserves fitting at `r` fits at `r`. -/
theorem fits_gfp (hmono : Mono F) (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a))
    (a : A) : Fits r (gfp F a) :=
  fits_gfp_of (fun _ => True) hmono (fun X hX a _ => hF X (fun a => hX a trivial) a) trivial

/-- The least fixed point of an operator that preserves fitting at `r` fits at `r`. -/
theorem fits_lfp (hmono : Mono F) (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a))
    (a : A) : Fits r (lfp F a) :=
  fits_lfp_of (fun _ => True) hmono (fun X hX a _ => hF X (fun a => hX a trivial) a) trivial

end

end NoStepIndex

end

end
