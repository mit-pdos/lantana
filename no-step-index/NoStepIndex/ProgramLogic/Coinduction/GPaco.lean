import NoStepIndex.Model.Order.Lattice

/-! # Generalized parameterized coinduction

`gpaco F clo r g`, after `gpacoN.v` of the Coq library `paco`: a proof of membership in `gfp F`
with a hypothesis `r` usable at once and `g` usable after a step of `F`, up to the closure
`rclo clo`. It is built on the parameterized greatest fixed point `pgfp F r = ν y. F (r ⊔ y)`
of *The Power of Parameterization in Coinductive Proof* (Def. 1, Thm. 4). Rules: `gpaco_base`,
`gpaco_step`, `clo_gpaco_le`, `gpaco_cofix`, `gfp_le_gpaco`; under `WCompatible F clo`,
`gpaco_bot : gpaco F clo ⊥ ⊥ = gfp F`, and with no hypothesis usable at once `gpaco` is one step
(`gpaco_bot_eq_step : gpaco F clo ⊥ g = F (gupaco F clo g)`).

Simulation along an adjunction: the image of a `gpaco` along a map with a right adjoint that
maps the closure into the closure of another lattice is below a `gpaco` there when the image of
one step is (`gpaco_sim`), and at the empty hypotheses it is enough that the image of one step
*from the first `gpaco` itself* is, with no compatibility of the closure with the step
(`gpaco_bot_sim`). At the identity they are `gpaco_le_gpaco` and
`gpaco_bot_le_gpaco_bot_of_apply_le`, the closing theorem of the program logic
(`docs/consistent-knowledge.md`, §1.6). -/

namespace NoStepIndex
namespace Lattice

variable {L : Type _} [CompleteLattice L]

/-! ## Parameterized coinduction -/

section Paco
variable {F : L → L}

/-- The parameterized greatest fixed point: `pgfp F r = gfp (fun y => F (r ⊔ y))`. -/
def pgfp (F : L → L) (r : L) : L := gfp fun y => F (r ⊔ y)

theorem monotone_apply_sup (hF : Monotone F) (r : L) : Monotone fun y => F (r ⊔ y) :=
  fun _ _ h => hF (sup_le_sup_left h)

/-- Coinduction into the parameterized fixed point. -/
theorem pgfp_coind {r y : L} (h : y ≤ F (r ⊔ y)) : y ≤ pgfp F r := gfp_coind h

/-- At the bottom parameter, the parameterized fixed point is the greatest fixed point. -/
theorem pgfp_bot : pgfp F ⊥ = gfp F := by
  unfold pgfp
  simp only [bot_sup_eq]

/-- Unfolding: `pgfp F r = F (r ⊔ pgfp F r)`. -/
theorem pgfp_unfold (hF : Monotone F) (r : L) : pgfp F r = F (r ⊔ pgfp F r) :=
  gfp_unfold (monotone_apply_sup hF r)

/-- The parameterized fixed point is monotone in the parameter. -/
theorem pgfp_monotone (hF : Monotone F) : Monotone (pgfp F) :=
  fun _ _ h => gfp_mono fun _ => hF (sup_le_sup_right h)

/-- The parameterized fixed point is monotone in the generator. -/
theorem pgfp_mono {G : L → L} {r : L} (h : ∀ x, F x ≤ G x) : pgfp F r ≤ pgfp G r :=
  sSup_le fun _ hx => le_sSup (le_trans hx (h _))

end Paco

/-! ## The closure under an operator -/

section RClo
variable {clo : L → L} {r x : L}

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

theorem rclo_mono {clo' : L → L} (hclo' : Monotone clo') (h : ∀ x, clo x ≤ clo' x) :
    rclo clo r ≤ rclo clo' r :=
  rclo_ind le_rclo (le_trans (h _) (clo_rclo_le hclo'))

end RClo

/-! ## The judgment -/

section GPaco
variable {F F' clo : L → L} {r r' g g' l : L}

/-- `gpaco F clo r g`: `r` is usable at once, `g` after a step of `F`, up to `clo`. -/
def gpaco (F clo : L → L) (r g : L) : L :=
  rclo clo (pgfp (fun x => F (rclo clo x)) (g ⊔ r) ⊔ r)

/-- `gupaco F clo r`: `gpaco` with one hypothesis, usable at once and after a step. -/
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
theorem gpaco_mono (h : ∀ x, F x ≤ F' x) : gpaco F clo r g ≤ gpaco F' clo r g :=
  rclo_monotone (sup_le_sup_right (pgfp_mono fun _ => h _))

theorem gpaco_mono_clo {clo' : L → L} (hF : Monotone F) (hclo' : Monotone clo')
    (h : ∀ x, clo x ≤ clo' x) : gpaco F clo r g ≤ gpaco F clo' r g :=
  le_trans (rclo_monotone (sup_le_sup_right (pgfp_mono fun _ => hF (rclo_mono hclo' h))))
    (rclo_mono hclo' h)

theorem gpaco_base : r ≤ gpaco F clo r g := le_trans le_sup_right le_rclo

theorem gpaco_rclo : rclo clo r ≤ gpaco F clo r g := rclo_monotone le_sup_right

theorem gpaco_clo (hclo : Monotone clo) : clo r ≤ gpaco F clo r g :=
  le_trans (clo_le_rclo hclo) gpaco_rclo

theorem gpaco_step_gen (hF : Monotone F) :
    F (gpaco F clo (g ⊔ r) (g ⊔ r)) ≤ gpaco F clo r g := by
  refine le_trans (hF (rclo_monotone ?_))
    (le_trans (ge_of_eq (pgfp_unfold (monotone_apply_rclo hF) (g ⊔ r))) pgfp_le_gpaco)
  rw [sup_idem (g ⊔ r)]
  exact sup_le le_sup_right le_sup_left

theorem gpaco_step (hF : Monotone F) : F (gpaco F clo g g) ≤ gpaco F clo r g :=
  le_trans (hF (gpaco_monotone hF le_sup_left le_sup_left)) (gpaco_step_gen hF)

/-- The hypothesis usable at once may be added to the guarded one. -/
theorem gpaco_gen_guard : gpaco F clo r (g ⊔ r) ≤ gpaco F clo r g :=
  le_of_eq (by unfold gpaco; rw [sup_eq_left (le_sup_right : r ≤ g ⊔ r)])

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

/-- Up-to technique: an operator that preserves every `gupaco` preserves every `gpaco`. -/
theorem gpaco_uclo {uclo : L → L} (hF : Monotone F) (hclo : Monotone clo)
    (hu : Monotone uclo) (h : ∀ x, uclo (gupaco F clo x) ≤ gupaco F clo x) :
    uclo (gpaco F clo r g) ≤ gpaco F clo r g :=
  le_trans (hu gpaco_base) (le_trans (h _) (gpaco_gupaco hF hclo))

theorem gpaco_gpaco (hF : Monotone F) (hclo : Monotone clo) :
    gpaco F clo (gpaco F clo r g) (gupaco F clo (g ⊔ r)) ≤ gpaco F clo r g := by
  refine le_trans (gpaco_unfold hF)
    (le_trans (rclo_monotone (sup_le ?_ (le_refl _))) (rclo_gpaco_le hclo))
  refine le_trans (hF (le_trans (gupaco_monotone hF (sup_le (le_refl _) ?_))
    (gpaco_gupaco hF hclo))) (gpaco_step_gen hF)
  exact gpaco_monotone hF le_sup_right le_sup_left

/-- Up to `gupaco` itself the closure is no stronger than up to `clo`. -/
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
variable {F clo : L → L} {r : L}

/-- `clo` is weakly compatible with `F`: it commutes with a step up to `gupaco`. -/
structure WCompatible (F clo : L → L) : Prop where
  mono : Monotone clo
  wcompat : ∀ r, clo (F r) ≤ F (gupaco F clo r)

/-- Two closures each weakly compatible up to their join make the join weakly compatible. -/
theorem wcompatible_sup {clo₁ clo₂ : L → L} (h₁ : Monotone clo₁) (h₂ : Monotone clo₂)
    (hc₁ : ∀ r, clo₁ (F r) ≤ F (gupaco F (fun x => clo₁ x ⊔ clo₂ x) r))
    (hc₂ : ∀ r, clo₂ (F r) ≤ F (gupaco F (fun x => clo₁ x ⊔ clo₂ x) r)) :
    WCompatible F fun x => clo₁ x ⊔ clo₂ x :=
  ⟨fun _ _ h => sup_le_sup (h₁ h) (h₂ h), fun r => sup_le (hc₁ r) (hc₂ r)⟩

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

end Compatible

/-! ## Simulation along an adjunction

A judgment carried to another complete lattice along a map `ρ : L₁ → L₂` with a right adjoint
`ρ'` (`ρ x ≤ y ↔ x ≤ ρ' y`) that maps the closure `clo₁` into the closure `clo₂`: into another
language (the image along a compiler, whose right adjoint is precomposition), another type of
propositions, or along a map of families that is not the identity. From another `gpaco`, one step
of `F₁` from every `x` is simulated (`gpaco_sim`); from a `gpaco` at the empty hypotheses, one
step from that `gpaco` itself, and the closure need not be compatible with the step
(`gpaco_bot_sim`). -/

section Simulation
variable {L₁ L₂ : Type _} [CompleteLattice L₁] [CompleteLattice L₂] {F₁ clo₁ : L₁ → L₁}
  {F₂ clo₂ : L₂ → L₂} {ρ : L₁ → L₂} {ρ' : L₂ → L₁} {r₁ g₁ : L₁} {r₂ g₂ : L₂}

/-- Along an adjunction `ρ x ≤ y ↔ x ≤ ρ' y` whose left adjoint maps `clo₁` into `clo₂`, the
closure `rclo clo₁ y` is below the right adjoint of every `clo₂`-closed `Z` that `y` is below. -/
theorem rclo_le_of_adjoint (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y) (hclo₂ : Monotone clo₂)
    (hclo : ∀ x, ρ (clo₁ x) ≤ clo₂ (ρ x)) {y : L₁} {Z : L₂} (hZ : clo₂ Z ≤ Z) (hy : y ≤ ρ' Z) :
    rclo clo₁ y ≤ ρ' Z :=
  rclo_ind hy <| (hρ _ Z).1 <|
    le_trans (hclo _) (le_trans (hclo₂ ((hρ _ _).2 (le_refl _))) hZ)

/-- **Simulation between two `gpaco`s.** Along an adjunction `ρ x ≤ y ↔ x ≤ ρ' y` whose left
adjoint maps the closure `clo₁` into `clo₂` (`hclo`) and one step of `F₁` from any `x` into
`gpaco F₂ clo₂ r₂ (ρ x)` (`hstep`), the image of `gpaco F₁ clo₁ r₁ g₁` is below
`gpaco F₂ clo₂ r₂ g₂` when the image of `r₁` is (`hr`) and the image of `g₁` is below `g₂`
(`hg`). The target is `clo₂`-closed, so it is enough to bound the images of `r₁` and of the
parameterized fixed point inside `gpaco F₁ clo₁ r₁ g₁`; the latter by `gpaco_cofix` with that
image as the candidate, and `gpaco_gpaco`. -/
theorem gpaco_sim (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y) (hclo : ∀ x, ρ (clo₁ x) ≤ clo₂ (ρ x))
    (hstep : ∀ x, ρ (F₁ x) ≤ gpaco F₂ clo₂ r₂ (ρ x))
    (hr : ρ r₁ ≤ gpaco F₂ clo₂ r₂ g₂) (hg : ρ g₁ ≤ g₂) :
    ρ (gpaco F₁ clo₁ r₁ g₁) ≤ gpaco F₂ clo₂ r₂ g₂ := by
  have hP : ρ (pgfp (fun x => F₁ (rclo clo₁ x)) (g₁ ⊔ r₁)) ≤ gpaco F₂ clo₂ r₂ g₂ := by
    refine gpaco_cofix hF₂ hclo₂ fun g' hg' hl => ?_
    refine le_trans (le_of_eq (congrArg ρ (pgfp_unfold (monotone_apply_rclo hF₁) _)))
      (le_trans (hstep _) ?_)
    have hx : rclo clo₁ ((g₁ ⊔ r₁) ⊔ pgfp (fun x => F₁ (rclo clo₁ x)) (g₁ ⊔ r₁)) ≤
        ρ' (gupaco F₂ clo₂ (g' ⊔ r₂)) := by
      refine rclo_le_of_adjoint hρ hclo₂ hclo (clo_gpaco_le hclo₂)
        (sup_le (sup_le ((hρ _ _).1 ?_) ((hρ _ _).1 ?_)) ((hρ _ _).1 (le_trans hl ?_)))
      · exact le_trans hg (le_trans hg' (le_trans le_sup_left gpaco_base))
      · exact le_trans hr (gpaco_monotone hF₂ le_sup_right (le_trans hg' le_sup_left))
      · exact le_trans le_sup_left gpaco_base
    refine le_trans (gpaco_monotone hF₂ (le_refl r₂) ((hρ _ _).2 hx)) ?_
    exact le_trans (gpaco_monotone hF₂ gpaco_base (le_refl _)) (gpaco_gpaco hF₂ hclo₂)
  exact (hρ _ _).2 <| rclo_le_of_adjoint hρ hclo₂ hclo (clo_gpaco_le hclo₂)
    (sup_le ((hρ _ _).1 hP) ((hρ _ _).1 hr))

/-- `gpaco F clo ⊥ ⊥` is below the closure of one step from itself, for any closure. (With
`rclo_gpaco_le` and `gpaco_step` it is equal to it.) -/
theorem gpaco_bot_le_rclo_step {F clo : L → L} (hF : Monotone F) :
    gpaco F clo ⊥ ⊥ ≤ rclo clo (F (gpaco F clo ⊥ ⊥)) :=
  le_trans (gpaco_unfold hF) <| rclo_monotone <|
    sup_le (hF (gupaco_monotone hF (sup_le (bot_le _) (bot_le _)))) (bot_le _)

/-- **Simulation from a `gpaco` at the empty hypotheses.** Along an adjunction
`ρ x ≤ y ↔ x ≤ ρ' y` whose left adjoint maps the closure `clo₁` into `clo₂` (`hclo`), the image
of `P = gpaco F₁ clo₁ ⊥ ⊥` is below `gpaco F₂ clo₂ r₂ g₂` if the image of one step from `P` is
below `gpaco F₂ clo₂ r₂ g'` for every `g' ≥ g₂` that contains the image of `P`. No compatibility
of `clo₁` with `F₁` is asked: `P` is below the closure of one step from itself
(`gpaco_bot_le_rclo_step`). -/
theorem gpaco_bot_sim (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y) (hclo : ∀ x, ρ (clo₁ x) ≤ clo₂ (ρ x))
    (h : ∀ g', g₂ ≤ g' → ρ (gpaco F₁ clo₁ ⊥ ⊥) ≤ g' →
      ρ (F₁ (gpaco F₁ clo₁ ⊥ ⊥)) ≤ gpaco F₂ clo₂ r₂ g') :
    ρ (gpaco F₁ clo₁ ⊥ ⊥) ≤ gpaco F₂ clo₂ r₂ g₂ :=
  gpaco_cofix hF₂ hclo₂ fun g' hg hl => (hρ _ _).2 <| le_trans (gpaco_bot_le_rclo_step hF₁)
    (rclo_le_of_adjoint hρ hclo₂ hclo (clo_gpaco_le hclo₂) ((hρ _ _).1 (h g' hg hl)))

end Simulation

/-! ## Simulation at the identity -/

section Identity
variable {F₁ F₂ clo₁ clo₂ : L → L} {r₁ g₁ r₂ g₂ : L}

/-- **Simulation between two `gpaco`s of one lattice** (`gpaco_sim` at the identity). If the
closure `clo₁` is below `clo₂` (`hclo`) and one step of `F₁` from any `x` is below
`gpaco F₂ clo₂ r₂ x` (`hstep`), then `gpaco F₁ clo₁ r₁ g₁` is below `gpaco F₂ clo₂ r₂ g₂` when
`r₁` is (`hr`) and `g₁` is below `g₂` (`hg`). -/
theorem gpaco_le_gpaco (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) (hclo₂ : Monotone clo₂)
    (hclo : ∀ x, clo₁ x ≤ clo₂ x) (hstep : ∀ x, F₁ x ≤ gpaco F₂ clo₂ r₂ x)
    (hr : r₁ ≤ gpaco F₂ clo₂ r₂ g₂) (hg : g₁ ≤ g₂) : gpaco F₁ clo₁ r₁ g₁ ≤ gpaco F₂ clo₂ r₂ g₂ :=
  gpaco_sim (ρ := fun x => x) (ρ' := fun x => x) hF₁ hF₂ hclo₂ (fun _ _ => .rfl) hclo hstep hr hg

/-- **Coinductive closing** (`gpaco_bot_sim` at the identity). `F` is the step of a judgment with
extra moves and `F₀` the plain step, and both judgments are taken up to a closure `clo`. If one
step of `F` from the judgment of `F` is a judgment of `F₀` under every guarded hypothesis that
contains the judgment of `F`, then the judgment of `F` is a judgment of `F₀`. The closure need
not be compatible with the step. It closes a call specification (`CallSpec.pwp_close`,
`ProgramLogic/Judgment/Call.lean`); the closing of the licence of a consistent knowledge is an
instance of that (`Claims.Consistent.pwp_close`). -/
theorem gpaco_bot_le_gpaco_bot_of_apply_le {F F₀ clo : L → L} (hF : Monotone F)
    (hF₀ : Monotone F₀) (hclo : Monotone clo)
    (h : ∀ g, gpaco F clo ⊥ ⊥ ≤ g → F (gpaco F clo ⊥ ⊥) ≤ gpaco F₀ clo ⊥ g) :
    gpaco F clo ⊥ ⊥ ≤ gpaco F₀ clo ⊥ ⊥ :=
  gpaco_bot_sim (ρ := fun x => x) (ρ' := fun x => x) hF hF₀ hclo (fun _ _ => .rfl)
    (fun _ => le_refl _) fun g _ => h g

end Identity

end Lattice
end NoStepIndex
