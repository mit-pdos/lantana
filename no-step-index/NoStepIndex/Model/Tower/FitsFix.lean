module

public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Order.Lattice

/-! # Fixed points stay at their rank

The fixed points of a monotone operator on families of propositions fit at a rank `r` when the
operator preserves fitting at `r` (`fits_lfp`, `fits_gfp`): the families that fit at `r` are
closed under the meets and joins of the lattice of families, so this is the closure form of
Knaster–Tarski. The operators of the program logic preserve fitting only on some indices (masks
below `r`, postconditions that fit at `r`), so the lemmas are stated relative to a set `G` of
good indices (`fits_lfp_of`, `fits_gfp_of`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

variable {r : I}

/-! ## A complete sublattice -/

theorem fits_sInf_apply {A : Type _} {G : A → Prop} {s : (A → IProp I B GF) → Prop}
    (h : ∀ X, s X → ∀ a, G a → Fits r (X a)) (a : A) (ha : G a) :
    Fits r (Lattice.sInf s a) :=
  Fits.sForall fun _ ⟨X, hX, e⟩ => e ▸ h X hX a ha

theorem fits_sSup_apply {A : Type _} {G : A → Prop} {s : (A → IProp I B GF) → Prop}
    (h : ∀ X, s X → ∀ a, G a → Fits r (X a)) (a : A) (ha : G a) :
    Fits r (Lattice.sSup s a) :=
  Fits.sExists fun _ ⟨X, hX, e⟩ => e ▸ h X hX a ha

/-! ## Fixed points -/

variable {A : Type _} {F : (A → IProp I B GF) → (A → IProp I B GF)}

theorem fits_gfp_of (G : A → Prop) (hmono : Lattice.Monotone F)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (F X a)) {a : A}
    (ha : G a) : Fits r (Lattice.gfp F a) :=
  Lattice.gfp_mem_of_sInf_closed (S := fun X => ∀ a, G a → Fits r (X a)) hmono
    (fun _ h => fits_sInf_apply h) hF a ha

theorem fits_lfp_of (G : A → Prop) (hmono : Lattice.Monotone F)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (F X a)) {a : A}
    (ha : G a) : Fits r (Lattice.lfp F a) :=
  Lattice.lfp_mem_of_sSup_closed (S := fun X => ∀ a, G a → Fits r (X a)) hmono
    (fun _ h => fits_sSup_apply h) hF a ha

theorem fits_gfp (hmono : Lattice.Monotone F)
    (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a)) (a : A) : Fits r (Lattice.gfp F a) :=
  fits_gfp_of (fun _ => True) hmono (fun X hX a _ => hF X (fun a => hX a trivial) a) trivial

theorem fits_lfp (hmono : Lattice.Monotone F)
    (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a)) (a : A) : Fits r (Lattice.lfp F a) :=
  fits_lfp_of (fun _ => True) hmono (fun X hX a _ => hF X (fun a => hX a trivial) a) trivial

end NoStepIndex

end

end
