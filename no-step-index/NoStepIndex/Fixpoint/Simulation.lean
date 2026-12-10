import NoStepIndex.Fixpoint.GPaco

/-! # Simulation into generalized parameterized coinduction

Two ways to show that the image of a fixed point under a map `ρ : L₁ → L₂` between complete
lattices is below a judgment `gpaco F₂ clo₂ r g` (`Fixpoint/GPaco.lean`):

* **From a greatest fixed point** (`gfp_sim`): it is enough that the image of one unfolding of
  `gfp F₁` is below the judgment at every guarded hypothesis `g'` that contains the image of
  `gfp F₁` (and `g`). No property of `ρ` is needed; `gfp_sim_param` is the parametric form,
  with one step of `F₁` simulated into `gpaco F₂ clo₂ r (ρ x)` for every `x`.
* **From another `gpaco`** (`gpaco_sim`): for a left adjoint `ρ` (a Galois connection
  `ρ x ≤ y ↔ x ≤ ρ' y`) that maps the closure `clo₁` into `clo₂` and one step of `F₁` into
  `gpaco F₂ clo₂ r₂ (ρ x)`, the image of `gpaco F₁ clo₁ r₁ g₁` is below `gpaco F₂ clo₂ r₂ g₂`
  as soon as the image of `r₁` is below the target and the image of `g₁` below `g₂`.

The first needs the source to be a plain greatest fixed point and nothing of `ρ`; the second
works for any hypotheses of the source, but `ρ` must commute with its closure. -/

namespace NoStepIndex
namespace Lattice

variable {L₁ L₂ : Type _} [CompleteLattice L₁] [CompleteLattice L₂]

/-! ## From a greatest fixed point -/

section gfpSim

variable {F₁ : L₁ → L₁} {F₂ clo₂ : L₂ → L₂} {ρ : L₁ → L₂} {r g : L₂}

/-- **Simulation from a greatest fixed point.** The image of `gfp F₁` is below
`gpaco F₂ clo₂ r g` if the image of one unfolding of `gfp F₁` is below `gpaco F₂ clo₂ r g'` for
every `g' ≥ g` that contains the image of `gfp F₁`. (`gpaco_cofix` with the image of `gfp F₁` as
the candidate, and `gfp F₁ = F₁ (gfp F₁)`.) -/
theorem gfp_sim (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (h : ∀ g', g ≤ g' → ρ (gfp F₁) ≤ g' → ρ (F₁ (gfp F₁)) ≤ gpaco F₂ clo₂ r g') :
    ρ (gfp F₁) ≤ gpaco F₂ clo₂ r g :=
  gpaco_cofix hF₂ hclo₂ fun g' hg hl =>
    le_trans (le_of_eq (congrArg ρ (gfp_unfold hF₁))) (h g' hg hl)

/-- **Simulation from a greatest fixed point, parametric form.** If one step of `F₁` from any
`x` is simulated into `gpaco F₂ clo₂ r (ρ x)`, the image of `gfp F₁` is below
`gpaco F₂ clo₂ r g`, for every `g`. -/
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

/-- **Simulation between two `gpaco`s.** For a Galois connection `ρ x ≤ y ↔ x ≤ ρ' y` whose
left adjoint maps the closure `clo₁` into `clo₂` (`hclo`) and one step of `F₁` into
`gpaco F₂ clo₂ r₂ (ρ x)` (`hstep`), the image of `gpaco F₁ clo₁ r₁ g₁` is below
`gpaco F₂ clo₂ r₂ g₂` when the image of `r₁` is (`hr`) and the image of `g₁` is below `g₂`
(`hg`). The target is `clo₂`-closed, so it is enough to bound the images of `r₁` and of the
parameterized fixed point inside `gpaco F₁ clo₁ r₁ g₁`; the latter by `gpaco_cofix` with that
image as the candidate, and `gpaco_gpaco`. -/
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

end Lattice
end NoStepIndex
