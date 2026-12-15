import NoStepIndex.ProgramLogic.Judgment.Judgment
import NoStepIndex.Model.Inv.WorldOrder

/-! # Simulation and monotonicity in the world

Simulation (`gwp_sim`, `Lattice.gpaco_sim`): the image of the weakest precondition along a map
into another complete lattice that has a right adjoint and maps the closure into a closure there
is below a `gpaco` there when the image of one step is. Joint monotonicity of the weakest
precondition in the domain, the decoder, the interface, the hypotheses and the mask
(`gwp_mono_world`, `pwp_mono_world`, `gwp_mono_domain`), by simulation at the identity
(`Lattice.gpaco_le_gpaco`), and its forms for the extensions of worlds (`SubWorld`,
`Model/Inv/WorldOrder.lean`): to every larger world, interface and mask, at every hypothesis
(`pwp_weaken`, `pwp_weaken_wand`). At the empty hypotheses the weakest precondition is `gpaco` at
the least hypotheses (`pwp_bot_eq_gpaco`), the form in which a call specification is closed
(`CallSpec.pwp_close`, `ProgramLogic/Judgment/Call.lean`); the closing of the licence of a
consistent knowledge is an instance of it (`Claims.Consistent.pwp_close`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

section

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val}

/-! ## At the empty hypotheses -/

omit [BIAffine PROP] in
/-- The weakest precondition at the empty hypotheses, as a family, is `gpaco` at the least
hypotheses. -/
theorem pwp_bot_eq_gpaco :
    (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) =
      Lattice.gpaco (wpStep S d J) (wpClo S d) Lattice.bot Lattice.bot := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp noHyp = _
  rw [noHyp_eq_bot]

/-! ## Simulation

The weakest precondition carried along a map `ρ` of families of configurations into another
complete lattice, for instance the judgment of another language along a compiler (whose right
adjoint is precomposition). -/

section simulation

variable {L₂ : Type _} [Lattice.CompleteLattice L₂] {F₂ clo₂ : L₂ → L₂}
  {ρ : (NSet Nm × Expr × (Val → PROP) → PROP) → L₂}
  {ρ' : L₂ → NSet Nm × Expr × (Val → PROP) → PROP}
  {r g : NSet Nm × Expr × (Val → PROP) → PROP} {r₂ g₂ : L₂}

omit [BIAffine PROP] in
/-- **Simulation** (`Lattice.gpaco_sim`). Along an adjunction `ρ x ≤ y ↔ x ≤ ρ' y` whose left
adjoint maps the closure of the weakest precondition into `clo₂` (`hclo`) and one step into
`gpaco F₂ clo₂ r₂ (ρ x)` (`hstep`), the image of `gwp S d J r g` is below `gpaco F₂ clo₂ r₂ g₂`
when the image of `r` is (`hr`) and the image of `g` is below `g₂` (`hg`). -/
theorem gwp_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ x y, ρ x ≤ y ↔ x ≤ ρ' y) (hclo : ∀ x, ρ (wpClo S d x) ≤ clo₂ (ρ x))
    (hstep : ∀ x, ρ (wpStep S d J x) ≤ Lattice.gpaco F₂ clo₂ r₂ (ρ x))
    (hr : ρ r ≤ Lattice.gpaco F₂ clo₂ r₂ g₂) (hg : ρ g ≤ g₂) :
    ρ (fun a => gwp S d J r g a.1 a.2.1 a.2.2) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ :=
  Lattice.gpaco_sim wpStep_monotone hF₂ hclo₂ hρ hclo hstep hr hg

end simulation

/-! ## Joint monotonicity

The weakest precondition is monotone in its whole world at once: the domain may grow, the
decoder may change as long as every masked update stays one, the interface and the hypotheses
may be weakened, and the mask may grow (`Lattice.gpaco_le_gpaco`). Forked threads run at the
mask of the domain, which grows with it. No condition on the interface. -/

section world

variable {S' : NSet Nm} {d' : K → PROP} {J' : CallSpec PROP Nm Expr Val}
  {r g r' g' X X' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Joint monotonicity: a weakest precondition over the domain `S` at the decoder `d`, against
the interface `J`, with the hypotheses `r` and `g`, at the mask `E`, is one over a larger domain
`S'` at a decoder `d'` whose masked updates include those of `d` (`hfupd`), against an interface
`J'` that includes `J` (`hJ`), with larger hypotheses (`hr`, `hg`), at a larger mask `E'`. -/
theorem gwp_mono_world (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : J ≤ J') (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a)
    (hE : NSet.Subset E E') :
    gwp S d J r g E e Φ ⊢ gwp S' d' J' r' g' E' e Φ := by
  refine Entails.trans ?_ (gwp_mask_mono hE)
  refine Lattice.gpaco_le_gpaco (F₂ := wpStep S' d' J') (clo₂ := wpClo S' d') (r₂ := r') (g₂ := g')
    wpStep_monotone wpStep_monotone wpClo_monotone (fun x => wpClo_mono_world (W := x) hfupd) ?_
    (fun a => (hr a).trans (Lattice.gpaco_base (r := r') a)) hg (E, e, Φ)
  rintro x ⟨E₀, e₀, Φ₀⟩
  have hfork : ∀ e₁ Φ₁, x (S, e₁, Φ₁) ⊢
      Lattice.gupaco (wpStep S' d' J') (wpClo S' d') x (S', e₁, Φ₁) := by
    intro e₁ Φ₁
    iintro H
    iapply wpClo_gupaco_apply
    iapply weakenClo_wpClo
    iapply weakenClo_intro hS (Ψ := Φ₁)
    isplitl [H]
    · iapply le_gupaco_apply
      iexact H
    · iintro %v Hv
      imodintro
      iexact Hv
  refine ((hfupd _ _ _).trans (fupd_mono (or_mono ?_ ?_))).trans
    (Lattice.gpaco_step wpStep_monotone (E₀, e₀, Φ₀))
  · exact wpPre_mono_world hfupd (NSet.Subset.refl E₀) (fun _ _ => le_gupaco_apply _) hfork
  · exact (CallSpec.call_le hJ _).trans (J'.call_monotone (fun a => le_gupaco_apply a) _)

/-- Joint monotonicity of `pwp`. -/
theorem pwp_mono_world (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : J ≤ J') (hX : ∀ a, X a ⊢ X' a) (hE : NSet.Subset E E') :
    pwp S d J X E e Φ ⊢ pwp S' d' J' X' E' e Φ :=
  gwp_mono_world hS hfupd hJ (fun _ => .rfl) hX hE

/-- A weakest precondition over a domain is one over any larger domain. -/
theorem gwp_mono_domain (h : NSet.Subset S S') : gwp S d J r g E e Φ ⊢ gwp S' d J r g E e Φ :=
  gwp_mono_world h (fun _ _ _ => fupd_mono_domain h) (CallSpec.le_refl J) (fun _ => .rfl)
    (fun _ => .rfl) (NSet.Subset.refl E)

end world

end

/-! ## Monotonicity along extensions of worlds -/

section extension

variable {S S' : NSet Nm} {d d' : K → PROP} {J J' : CallSpec PROP Nm Expr Val}
  {X : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP}

/-- A specification proved in a world is one in every larger world: a weakest precondition at
the empty hypothesis is one in every extension of the world, against every larger interface, at
every larger mask and at every hypothesis. -/
theorem pwp_weaken (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' X E' e Φ :=
  pwp_mono_world hw.subset hw.fupd_le hJ (fun _ => false_elim) hE

/-- `pwp_weaken` with the postcondition weakened by a wand. -/
theorem pwp_weaken_wand (hw : SubWorld S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S' d' J' X E' e Ψ :=
  pwp_wand.trans (pwp_weaken hw hJ hE)

end extension

end NoStepIndex
