module

public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Order.Lattice

/-! # Fixed points stay at their rank

The fixed points of a monotone operator on families of propositions fit at a rank `r` when the
operator preserves fitting at `r` (`fits_lfp`, `fits_gfp`): the families that fit at `r` are
closed under the meets and joins of the lattice of families, so this is the closure form of
Knaster–Tarski. The operators of the program logic preserve fitting only on some indices (masks
below `r`, postconditions that fit at `r`), so the lemmas are stated relative to a set `T` of
good indices (`fits_lfp_on`, `fits_gfp_on`). They give the weakest preconditions their rank
(`ProgramLogic/Ranks/WeakestPre.lean`): the total one is a least fixed point, the partial one a
greatest. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

variable {r : I}

/-! ## A complete sublattice -/

theorem fits_sInf_apply {A : Type _} {T : A → Prop} {s : (A → IProp I B GF) → Prop}
    (h : ∀ W, s W → ∀ a, T a → Fits r (W a)) (a : A) (ha : T a) :
    Fits r (Lattice.sInf s a) :=
  Fits.sForall fun _ ⟨W, hW, e⟩ => e ▸ h W hW a ha

theorem fits_sSup_apply {A : Type _} {T : A → Prop} {s : (A → IProp I B GF) → Prop}
    (h : ∀ W, s W → ∀ a, T a → Fits r (W a)) (a : A) (ha : T a) :
    Fits r (Lattice.sSup s a) :=
  Fits.sExists fun _ ⟨W, hW, e⟩ => e ▸ h W hW a ha

/-! ## Fixed points -/

variable {A : Type _} {F : (A → IProp I B GF) → (A → IProp I B GF)}

theorem fits_gfp_on (T : A → Prop) (hF : Lattice.Monotone F)
    (hfits : ∀ W, (∀ a, T a → Fits r (W a)) → ∀ a, T a → Fits r (F W a)) {a : A}
    (ha : T a) : Fits r (Lattice.gfp F a) :=
  Lattice.gfp_mem_of_sInf_closed (S := fun W => ∀ a, T a → Fits r (W a)) hF
    (fun _ h => fits_sInf_apply h) hfits a ha

theorem fits_lfp_on (T : A → Prop) (hF : Lattice.Monotone F)
    (hfits : ∀ W, (∀ a, T a → Fits r (W a)) → ∀ a, T a → Fits r (F W a)) {a : A}
    (ha : T a) : Fits r (Lattice.lfp F a) :=
  Lattice.lfp_mem_of_sSup_closed (S := fun W => ∀ a, T a → Fits r (W a)) hF
    (fun _ h => fits_sSup_apply h) hfits a ha

theorem fits_gfp (hF : Lattice.Monotone F)
    (hfits : ∀ W, (∀ a, Fits r (W a)) → ∀ a, Fits r (F W a)) (a : A) : Fits r (Lattice.gfp F a) :=
  fits_gfp_on (fun _ => True) hF (fun W hW a _ => hfits W (fun a => hW a trivial) a) trivial

theorem fits_lfp (hF : Lattice.Monotone F)
    (hfits : ∀ W, (∀ a, Fits r (W a)) → ∀ a, Fits r (F W a)) (a : A) : Fits r (Lattice.lfp F a) :=
  fits_lfp_on (fun _ => True) hF (fun W hW a _ => hfits W (fun a => hW a trivial) a) trivial

end NoStepIndex

end
