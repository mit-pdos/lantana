/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.GPaco

/-! # Simulation into generalized parameterized coinduction

The image of a fixed point under a map `ρ : L₁ → L₂` between complete lattices is below a
judgment `gpaco F₂ clo₂ r g` (`Fixpoint/GPaco.lean`): from a greatest fixed point, for any `ρ`
(`gfp_sim`, and the parametric form `gfp_sim_param`); from another `gpaco`, for a left adjoint `ρ`
that maps the closure and one step into the target (`gpaco_sim`); from `gpaco F₁ clo₁ ⊥ ⊥`, for a
left adjoint that maps the closure, with the step simulated from the fixed point only and no
compatibility of `clo₁` with `F₁` (`gpaco_bot_sim`, through `gpaco_bot_le_rclo_step`). -/

@[expose] public section

namespace NoStepIndex
namespace Lattice

variable {L₁ L₂ : Type _} [CompleteLattice L₁] [CompleteLattice L₂]

/-! ## From a greatest fixed point -/

section gfpSim

variable {F₁ : L₁ → L₁} {F₂ clo₂ : L₂ → L₂} {ρ : L₁ → L₂} {r g : L₂}

/-- The image of `gfp F₁` is below `gpaco F₂ clo₂ r g` if the image of one unfolding of `gfp F₁`
is below `gpaco F₂ clo₂ r g'` for every `g' ≥ g` that contains the image of `gfp F₁`. -/
theorem gfp_sim (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (h : ∀ g', g ≤ g' → ρ (gfp F₁) ≤ g' → ρ (F₁ (gfp F₁)) ≤ gpaco F₂ clo₂ r g') :
    ρ (gfp F₁) ≤ gpaco F₂ clo₂ r g :=
  gpaco_cofix hF₂ hclo₂ fun g' hg hl =>
    le_trans (le_of_eq (congrArg ρ (gfp_unfold hF₁))) (h g' hg hl)

/-- The parametric form of `gfp_sim`: one step of `F₁` from any `x` is simulated into
`gpaco F₂ clo₂ r (ρ x)`. -/
theorem gfp_sim_param (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (h : ∀ x, ρ (F₁ x) ≤ gpaco F₂ clo₂ r (ρ x)) : ρ (gfp F₁) ≤ gpaco F₂ clo₂ r g :=
  gfp_sim hF₁ hF₂ hclo₂ fun _ _ hl =>
    le_trans (h _) (gpaco_monotone hF₂ (le_refl r) hl)

end gfpSim

/-! ## From another `gpaco` -/

section gpacoSim

variable {F₁ clo₁ : L₁ → L₁} {F₂ clo₂ : L₂ → L₂} {ρ : L₁ → L₂} {ρ' : L₂ → L₁}
  {r₁ g₁ : L₁} {r₂ g₂ : L₂}

/-- A left adjoint is monotone. -/
theorem monotone_of_galois (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y) : Monotone ρ :=
  fun x y h => (hρ x (ρ y)).2 (le_trans h ((hρ y (ρ y)).1 (le_refl _)))

/-- A left adjoint preserves binary joins, as an upper bound. -/
theorem galois_sup_le (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y) {x y : L₁} {z : L₂}
    (hx : ρ x ≤ z) (hy : ρ y ≤ z) : ρ (x ⊔ y) ≤ z :=
  (hρ _ z).2 (sup_le ((hρ x z).1 hx) ((hρ y z).1 hy))

/-- The image of the closure `rclo clo₁ y` is below every `clo₂`-closed `Z` above the image of
`y`, if `ρ` maps `clo₁` into `clo₂`. -/
theorem galois_rclo_le (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y) (hclo₂ : Monotone clo₂)
    (hclo : ∀ x, ρ (clo₁ x) ≤ clo₂ (ρ x)) {y : L₁} {Z : L₂} (hZ : clo₂ Z ≤ Z) (hy : ρ y ≤ Z) :
    ρ (rclo clo₁ y) ≤ Z :=
  (hρ _ Z).2 <| rclo_ind ((hρ y Z).1 hy) <| (hρ _ Z).1 <|
    le_trans (hclo _) (le_trans (hclo₂ ((hρ _ _).2 (le_refl _))) hZ)

/-- Simulation between two `gpaco`s, for a Galois connection `ρ x ≤ y ↔ x ≤ ρ' y` whose left
adjoint maps the closure `clo₁` into `clo₂` and one step of `F₁` into `gpaco F₂ clo₂ r₂ (ρ x)`. -/
theorem gpaco_sim (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y)
    (hclo : ∀ x, ρ (clo₁ x) ≤ clo₂ (ρ x))
    (hstep : ∀ x, ρ (F₁ x) ≤ gpaco F₂ clo₂ r₂ (ρ x))
    (hr : ρ r₁ ≤ gpaco F₂ clo₂ r₂ g₂) (hg : ρ g₁ ≤ g₂) :
    ρ (gpaco F₁ clo₁ r₁ g₁) ≤ gpaco F₂ clo₂ r₂ g₂ := by
  have hP : ρ (pgfp (fun x => F₁ (rclo clo₁ x)) (g₁ ⊔ r₁)) ≤ gpaco F₂ clo₂ r₂ g₂ := by
    refine gpaco_cofix hF₂ hclo₂ fun g' hg' hl => ?_
    refine le_trans (le_of_eq (congrArg ρ (pgfp_unfold (monotone_apply_rclo hF₁) _)))
      (le_trans (hstep _) ?_)
    have hx : ρ (rclo clo₁ ((g₁ ⊔ r₁) ⊔ pgfp (fun x => F₁ (rclo clo₁ x)) (g₁ ⊔ r₁))) ≤
        gupaco F₂ clo₂ (g' ⊔ r₂) := by
      refine galois_rclo_le hρ hclo₂ hclo (clo_gpaco_le hclo₂) ?_
      refine galois_sup_le hρ (galois_sup_le hρ ?_ ?_) (le_trans hl ?_)
      · exact le_trans hg (le_trans hg' (le_trans le_sup_left gpaco_base))
      · exact le_trans hr (gpaco_monotone hF₂ le_sup_right
          (le_trans hg' le_sup_left))
      · exact le_trans le_sup_left gpaco_base
    refine le_trans (gpaco_monotone hF₂ (le_refl r₂) hx) ?_
    exact le_trans (gpaco_monotone hF₂ gpaco_base (le_refl _)) (gpaco_gpaco hF₂ hclo₂)
  exact galois_rclo_le hρ hclo₂ hclo (clo_gpaco_le hclo₂) (galois_sup_le hρ hP hr)

end gpacoSim

/-! ## From a `gpaco` at the empty hypotheses -/

section gpacoBotSim

variable {F₁ clo₁ : L₁ → L₁} {F₂ clo₂ : L₂ → L₂} {ρ : L₁ → L₂} {ρ' : L₂ → L₁} {r₂ g₂ : L₂}

/-- `gpaco F clo ⊥ ⊥` is below the closure of one step from itself, for any closure. (With
`rclo_gpaco_le` and `gpaco_step` it is equal to it.) -/
theorem gpaco_bot_le_rclo_step (hF₁ : Monotone F₁) :
    gpaco F₁ clo₁ ⊥ ⊥ ≤ rclo clo₁ (F₁ (gpaco F₁ clo₁ ⊥ ⊥)) :=
  le_trans (gpaco_unfold hF₁) <| rclo_monotone <|
    sup_le (hF₁ (gupaco_monotone hF₁ (sup_le (bot_le _) (bot_le _)))) (bot_le _)

/-- For a Galois connection `ρ x ≤ y ↔ x ≤ ρ' y` whose left adjoint maps the closure `clo₁` into
`clo₂`, the image of `P = gpaco F₁ clo₁ ⊥ ⊥` is below `gpaco F₂ clo₂ r₂ g₂` if the image of one
step from `P` is below `gpaco F₂ clo₂ r₂ g'` for every `g' ≥ g₂` that contains the image of `P`;
no compatibility of `clo₁` with `F₁` is asked. -/
theorem gpaco_bot_sim (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y)
    (hclo : ∀ x, ρ (clo₁ x) ≤ clo₂ (ρ x))
    (h : ∀ g', g₂ ≤ g' → ρ (gpaco F₁ clo₁ ⊥ ⊥) ≤ g' →
      ρ (F₁ (gpaco F₁ clo₁ ⊥ ⊥)) ≤ gpaco F₂ clo₂ r₂ g') :
    ρ (gpaco F₁ clo₁ ⊥ ⊥) ≤ gpaco F₂ clo₂ r₂ g₂ :=
  gpaco_cofix hF₂ hclo₂ fun g' hg hl =>
    le_trans (monotone_of_galois hρ (gpaco_bot_le_rclo_step hF₁))
      (galois_rclo_le hρ hclo₂ hclo (clo_gpaco_le hclo₂) (h g' hg hl))

end gpacoBotSim

end Lattice
end NoStepIndex
