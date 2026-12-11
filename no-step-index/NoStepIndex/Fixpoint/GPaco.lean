/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Lattice

/-! # Generalized parameterized coinduction

`gpaco F clo r g`, after `gpacoN.v` of the Coq library `paco`: a proof of membership in `gfp F`
with a hypothesis `r` usable now and `g` usable after a step of `F`, up to the closure
`rclo clo`. Rules: `gpaco_base`, `gpaco_step`, `clo_gpaco_le`, `gpaco_cofix`, `gfp_le_gpaco`;
under `WCompatible F clo`, `gpaco_bot : gpaco F clo ⊥ ⊥ = gfp F`, and with no hypothesis usable at
once `gpaco` is one step (`gpaco_bot_eq_step : gpaco F clo ⊥ g = F (gupaco F clo g)`). On
families of propositions, `gpaco_cofix_indexed` is `gpaco_cofix` for the arguments `a x` under
`I x`, with entailments as hypotheses. -/

@[expose] public section

namespace NoStepIndex
namespace Lattice

variable {L : Type _} [CompleteLattice L]

/-! ## The closure under an operator -/

section RClo
variable {clo clo' : L → L} {r x : L}

/-- The closure of `r` under `clo`: the least `x` with `r ≤ x` and `clo x ≤ x`. -/
def rclo (clo : L → L) (r : L) : L := lfp fun x => r ⊔ clo x

theorem le_rclo : r ≤ rclo clo r := le_sInf fun _ hx => le_trans le_sup_left hx

theorem rclo_ind (hr : r ≤ x) (hx : clo x ≤ x) : rclo clo r ≤ x := lfp_ind (sup_le hr hx)

theorem rclo_monotone : Monotone (rclo clo) :=
  fun _ _ h => le_sInf fun _ hx => sInf_le (le_trans (sup_le_sup_right h) hx)

theorem clo_rclo_le (hclo : Monotone clo) : clo (rclo clo r) ≤ rclo clo r :=
  le_sInf fun _ hx => le_trans (hclo (lfp_ind hx)) (le_trans le_sup_right hx)

theorem rclo_rclo (hclo : Monotone clo) : rclo clo (rclo clo r) ≤ rclo clo r :=
  rclo_ind (le_refl _) (clo_rclo_le hclo)

theorem clo_le_rclo (hclo : Monotone clo) : clo r ≤ rclo clo r :=
  le_trans (hclo le_rclo) (clo_rclo_le hclo)

/-- The closure is monotone in the operator. -/
theorem rclo_mono (hclo' : Monotone clo') (h : ∀ x, clo x ≤ clo' x) :
    rclo clo r ≤ rclo clo' r :=
  rclo_ind le_rclo (le_trans (h _) (clo_rclo_le hclo'))

end RClo

/-! ## The judgment -/

section GPaco
variable {F F' clo clo' : L → L} {r r' g g' l : L}

/-- `gpaco F clo r g`: `r` is available now, `g` after a step of `F`, up to `clo`. -/
def gpaco (F clo : L → L) (r g : L) : L :=
  rclo clo (pgfp (fun x => F (rclo clo x)) (g ⊔ r) ⊔ r)

/-- `gupaco F clo r`: `gpaco` with one hypothesis, available now and after a step. -/
def gupaco (F clo : L → L) (r : L) : L := gpaco F clo r r

theorem monotone_apply_rclo (hF : Monotone F) : Monotone fun x => F (rclo clo x) :=
  fun _ _ h => hF (rclo_monotone h)

theorem pgfp_le_gpaco : pgfp (fun x => F (rclo clo x)) (g ⊔ r) ≤ gpaco F clo r g :=
  le_trans le_sup_left le_rclo

theorem gupaco_eq_rclo :
    gupaco F clo r = rclo clo (pgfp (fun x => F (rclo clo x)) r ⊔ r) := by
  unfold gupaco gpaco
  rw [sup_idem r]

theorem gpaco_monotone (hF : Monotone F) (hr : r ≤ r') (hg : g ≤ g') :
    gpaco F clo r g ≤ gpaco F clo r' g' :=
  rclo_monotone (sup_le_sup (pgfp_monotone (monotone_apply_rclo hF) (sup_le_sup hg hr)) hr)

theorem gupaco_monotone (hF : Monotone F) : Monotone (gupaco F clo) :=
  fun _ _ h => gpaco_monotone hF h h

/-- Monotonicity in the generator. -/
theorem gpaco_mono_gen (h : ∀ x, F x ≤ F' x) : gpaco F clo r g ≤ gpaco F' clo r g :=
  rclo_monotone (sup_le_sup_right (pgfp_mono fun _ => h _))

/-- Monotonicity in the closure. -/
theorem gpaco_mono_clo (hF : Monotone F) (hclo' : Monotone clo') (h : ∀ x, clo x ≤ clo' x) :
    gpaco F clo r g ≤ gpaco F clo' r g :=
  le_trans (rclo_monotone (sup_le_sup_right (pgfp_mono fun _ => hF (rclo_mono hclo' h))))
    (rclo_mono hclo' h)

theorem gpaco_base : r ≤ gpaco F clo r g := le_trans le_sup_right le_rclo

theorem gpaco_rclo : rclo clo r ≤ gpaco F clo r g := rclo_monotone le_sup_right

theorem gpaco_clo (hclo : Monotone clo) : clo r ≤ gpaco F clo r g :=
  le_trans (clo_le_rclo hclo) gpaco_rclo

theorem gpaco_gen_guard : gpaco F clo r (g ⊔ r) ≤ gpaco F clo r g :=
  le_of_eq (by unfold gpaco; rw [sup_eq_left (le_sup_right : r ≤ g ⊔ r)])

theorem gpaco_step_gen (hF : Monotone F) :
    F (gpaco F clo (g ⊔ r) (g ⊔ r)) ≤ gpaco F clo r g := by
  refine le_trans (hF (rclo_monotone ?_))
    (le_trans (ge_of_eq (pgfp_unfold (monotone_apply_rclo hF) (g ⊔ r))) pgfp_le_gpaco)
  rw [sup_idem (g ⊔ r)]
  exact sup_le le_sup_right le_sup_left

theorem gpaco_step (hF : Monotone F) : F (gpaco F clo g g) ≤ gpaco F clo r g :=
  le_trans (hF (gpaco_monotone hF le_sup_left le_sup_left)) (gpaco_step_gen hF)

theorem gpaco_final (hF : Monotone F) : r ⊔ pgfp F g ≤ gpaco F clo r g := by
  refine sup_le gpaco_base (le_trans (pgfp_coind ?_) pgfp_le_gpaco)
  exact le_trans (le_of_eq (pgfp_unfold hF g))
    (hF (le_trans (sup_le_sup_right le_sup_left) le_rclo))

theorem gfp_le_gpaco (hF : Monotone F) : gfp F ≤ gpaco F clo r g :=
  le_trans (le_trans (ge_of_eq pgfp_bot) (pgfp_monotone hF (bot_le g)))
    (le_trans le_sup_right (gpaco_final hF))

theorem gpaco_unfold (hF : Monotone F) :
    gpaco F clo r g ≤ rclo clo (F (gupaco F clo (g ⊔ r)) ⊔ r) := by
  refine rclo_monotone (sup_le_sup_right ?_)
  refine le_trans (le_of_eq (pgfp_unfold (monotone_apply_rclo hF) (g ⊔ r))) (hF ?_)
  rw [gupaco_eq_rclo]
  exact rclo_monotone (sup_le le_sup_right le_sup_left)

/-- Accumulation: the candidate `l` becomes a hypothesis available after a step. -/
theorem gpaco_cofix (hF : Monotone F) (hclo : Monotone clo)
    (h : ∀ g', g ≤ g' → l ≤ g' → l ≤ gpaco F clo r g') : l ≤ gpaco F clo r g := by
  have hl := h (g ⊔ l) le_sup_left le_sup_right
  refine le_trans hl (rclo_monotone (sup_le_sup_right (pgfp_coind ?_)))
  refine le_trans (le_of_eq (pgfp_unfold (monotone_apply_rclo hF) _))
    (hF (le_trans (rclo_monotone ?_) (rclo_rclo hclo)))
  refine sup_le (sup_le (sup_le ?_ (le_trans hl (rclo_monotone ?_))) ?_) ?_
  · exact le_trans (le_trans le_sup_left le_sup_left) le_rclo
  · exact sup_le le_sup_right (le_trans le_sup_right le_sup_left)
  · exact le_trans (le_trans le_sup_right le_sup_left) le_rclo
  · exact le_trans le_sup_right le_rclo

theorem rclo_gpaco_le (hclo : Monotone clo) : rclo clo (gpaco F clo r g) ≤ gpaco F clo r g :=
  rclo_rclo hclo

theorem clo_gpaco_le (hclo : Monotone clo) : clo (gpaco F clo r g) ≤ gpaco F clo r g :=
  le_trans (clo_le_rclo hclo) (rclo_gpaco_le hclo)

theorem gpaco_gupaco (hF : Monotone F) (hclo : Monotone clo) :
    gupaco F clo (gpaco F clo r g) ≤ gpaco F clo r g := by
  have hG := monotone_apply_rclo (clo := clo) hF
  have hR : pgfp (fun x => F (rclo clo x)) (gpaco F clo r g) ≤
      pgfp (fun x => F (rclo clo x)) (g ⊔ r) := by
    refine le_trans le_sup_left (pgfp_coind (y := pgfp (fun x => F (rclo clo x))
      (gpaco F clo r g) ⊔ pgfp (fun x => F (rclo clo x)) (g ⊔ r)) (sup_le ?_ ?_))
    · refine le_trans (le_of_eq (pgfp_unfold hG _))
        (hF (le_trans (rclo_monotone (sup_le ?_ ?_)) (rclo_rclo hclo)))
      · exact rclo_monotone (sup_le (le_trans le_sup_right le_sup_right)
          (le_trans le_sup_right le_sup_left))
      · exact le_trans (le_trans le_sup_left le_sup_right) le_rclo
    · exact le_trans (le_of_eq (pgfp_unfold hG _)) (hG (sup_le_sup_left le_sup_right))
  rw [gupaco_eq_rclo]
  exact le_trans (rclo_monotone (sup_le (le_trans hR pgfp_le_gpaco) (le_refl _)))
    (rclo_gpaco_le hclo)

theorem gpaco_gpaco (hF : Monotone F) (hclo : Monotone clo) :
    gpaco F clo (gpaco F clo r g) (gupaco F clo (g ⊔ r)) ≤ gpaco F clo r g := by
  refine le_trans (gpaco_unfold hF)
    (le_trans (rclo_monotone (sup_le ?_ (le_refl _))) (rclo_gpaco_le hclo))
  refine le_trans (hF (le_trans (gupaco_monotone hF (sup_le (le_refl _) ?_))
    (gpaco_gupaco hF hclo))) (gpaco_step_gen hF)
  exact gpaco_monotone hF le_sup_right le_sup_left

/-- A monotone operator that preserves `gupaco` preserves `gpaco`. -/
theorem gpaco_uclo {uclo : L → L} (hF : Monotone F) (hclo : Monotone clo)
    (hu : Monotone uclo) (h : ∀ x, uclo (gupaco F clo x) ≤ gupaco F clo x) :
    uclo (gpaco F clo r g) ≤ gpaco F clo r g :=
  le_trans (hu gpaco_base) (le_trans (h _) (gpaco_gupaco hF hclo))

/-- `gupaco F clo` may serve as the closure. -/
theorem gpaco_weaken (hF : Monotone F) (hclo : Monotone clo) :
    gpaco F (gupaco F clo) r g ≤ gpaco F clo r g := by
  have hU : ∀ x, rclo (gupaco F clo) x ≤ gupaco F clo x :=
    fun _ => rclo_ind gpaco_base (gpaco_gupaco hF hclo)
  have hZ : pgfp (fun x => F (rclo (gupaco F clo) x)) (g ⊔ r) ≤ gpaco F clo r g := by
    refine gpaco_cofix hF hclo fun g' hg hZ => ?_
    refine le_trans (le_of_eq (pgfp_unfold (monotone_apply_rclo hF) _))
      (le_trans (hF (le_trans (hU _) (gupaco_monotone hF ?_))) (gpaco_step_gen hF))
    exact sup_le (sup_le_sup_right hg) (le_trans hZ le_sup_left)
  exact le_trans (hU _) (le_trans (gupaco_monotone hF (sup_le hZ gpaco_base))
    (gpaco_gupaco hF hclo))

end GPaco

/-! ## Soundness under weak compatibility -/

section Compatible
variable {F clo clo₁ clo₂ : L → L} {r : L}

/-- `clo` is weakly compatible with `F`: it commutes with a step up to `gupaco`. -/
structure WCompatible (F clo : L → L) : Prop where
  mono : Monotone clo
  wcompat : ∀ r, clo (F r) ≤ F (gupaco F clo r)

theorem rclo_compatible (hF : Monotone F) (hc : WCompatible F clo) :
    rclo clo (F r) ≤ F (gupaco F clo r) :=
  rclo_ind (hF gpaco_base) (le_trans (hc.wcompat _) (hF (gpaco_gupaco hF hc.mono)))

theorem gupaco_compatible (hF : Monotone F) (hc : WCompatible F clo) :
    gupaco F clo (F r) ≤ F (gupaco F clo r) := by
  have hr : F r ≤ gupaco F clo r := le_trans (hF gpaco_base) (gpaco_step hF)
  refine le_trans (gpaco_unfold hF) (le_trans (rclo_monotone (sup_le ?_ (hF gpaco_base)))
    (le_trans (rclo_compatible hF hc) (hF (gpaco_gupaco hF hc.mono))))
  exact hF (le_trans (gupaco_monotone hF (sup_le hr hr)) (gpaco_gupaco hF hc.mono))

theorem gpaco_init (hF : Monotone F) (hc : WCompatible F clo) : gpaco F clo ⊥ ⊥ ≤ gfp F :=
  gfp_coind (le_trans (gupaco_monotone hF (bot_le (F ⊥))) (gupaco_compatible hF hc))

theorem gpaco_bot (hF : Monotone F) (hc : WCompatible F clo) : gpaco F clo ⊥ ⊥ = gfp F :=
  le_antisymm (gpaco_init hF hc) (gfp_le_gpaco hF)

theorem gpaco_bot_unfold (hF : Monotone F) (hc : WCompatible F clo) :
    gpaco F clo ⊥ ⊥ = F (gpaco F clo ⊥ ⊥) := by
  rw [gpaco_bot hF hc]
  exact gfp_unfold hF

/-- Under weak compatibility, `gpaco` with no hypothesis usable at once is one step of `F` into
`gupaco` of the guarded hypothesis. -/
theorem gpaco_bot_eq_step (hF : Monotone F) (hc : WCompatible F clo) {g : L} :
    gpaco F clo ⊥ g = F (gupaco F clo g) := by
  refine le_antisymm ?_ (gpaco_step hF)
  have hP : pgfp (fun x => F (rclo clo x)) (g ⊔ ⊥) ≤ F (gupaco F clo g) := by
    refine le_trans (le_of_eq (pgfp_unfold (monotone_apply_rclo hF) _)) (hF ?_)
    refine rclo_ind (sup_le (sup_le gpaco_base (bot_le _)) ?_) (clo_gpaco_le hc.mono)
    exact le_trans pgfp_le_gpaco (gpaco_monotone hF (bot_le g) (le_refl g))
  refine le_trans (rclo_monotone (sup_le hP (bot_le _))) ?_
  exact le_trans (rclo_compatible hF hc) (hF (gpaco_gupaco hF hc.mono))

/-- A union of closures, each weakly compatible up to the union, is weakly compatible. -/
theorem wcompatible_sup (h₁ : Monotone clo₁) (h₂ : Monotone clo₂)
    (hc₁ : ∀ r, clo₁ (F r) ≤ F (gupaco F (fun x => clo₁ x ⊔ clo₂ x) r))
    (hc₂ : ∀ r, clo₂ (F r) ≤ F (gupaco F (fun x => clo₁ x ⊔ clo₂ x) r)) :
    WCompatible F fun x => clo₁ x ⊔ clo₂ x :=
  ⟨fun _ _ h => sup_le_sup (h₁ h) (h₂ h), fun r => sup_le (hc₁ r) (hc₂ r)⟩

end Compatible

/-! ## Coinduction on families of propositions -/

section Families
open Iris BI
variable {PROP Arg A : Type _} [BI PROP]

/-- `gpaco_cofix` for the candidate family that is `I x` at `a x`. -/
theorem gpaco_cofix_indexed {F clo : (Arg → PROP) → Arg → PROP} (hF : Monotone F)
    (hclo : Monotone clo) {r g : Arg → PROP} {I : A → PROP} {a : A → Arg}
    (h : ∀ g', g ≤ g' → (∀ x, I x ⊢ g' (a x)) → ∀ x, I x ⊢ gpaco F clo r g' (a x)) (x : A) :
    I x ⊢ gpaco F clo r g (a x) := by
  have hl : ∀ y, I y ⊢ iprop(∃ z, ⌜a y = a z⌝ ∧ I z) := fun y =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun z => iprop(⌜a y = a z⌝ ∧ I z)) y)
  refine (hl x).trans (pi_le_iff_entails.1 (gpaco_cofix (l := fun b => iprop(∃ z, ⌜b = a z⌝ ∧ I z))
    hF hclo fun g' hg hl' => pi_le_iff_entails.2 fun b => ?_) (a x))
  refine exists_elim fun y => pure_elim_left fun hb => ?_
  subst hb
  exact h g' hg (fun z => (hl z).trans (hl' _)) y

end Families

end Lattice
end NoStepIndex
