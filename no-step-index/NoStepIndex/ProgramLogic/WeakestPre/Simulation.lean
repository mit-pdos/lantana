module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import NoStepIndex.Model.Inv.FUpdLe

/-! # Simulation and joint monotonicity

Simulation: the image of the weakest precondition along a map into another complete lattice, with a
right adjoint and mapping the closure into a closure there, is below a `gpaco` there when the image
of one step is (`Lattice.gpaco_sim`). At the identity it gives the monotonicity of the weakest
precondition in its domain, decoder, call specification, hypotheses and mask at once; and so its
transport from a domain and decoder `(S, d)` to every `(S', d')` that extends them (`FUpdLe`,
`Model/Inv/FUpdLe.lean`). Under a persistent proposition the call specification may change
(`gwp_mono_callSpec_persistent`), by simulation along `R ∗ ·`; linking frames the handles of a
library so (`ProgramLogic/WeakestPre/Link.lean`). See `docs/consistent-knowledge.md` §2.3. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

section gwp

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val}

/-! ## Simulation

The weakest precondition along a map `ρ` of families of configurations into another complete
lattice, for instance the weakest precondition of another language along a compiler. -/

section simulation

variable {L₂ : Type _} [Lattice.CompleteLattice L₂] {F₂ clo₂ : L₂ → L₂}
  {ρ : (NSet Nm × Expr × (Val → PROP) → PROP) → L₂}
  {ρ' : L₂ → NSet Nm × Expr × (Val → PROP) → PROP}
  {r g : NSet Nm × Expr × (Val → PROP) → PROP} {r₂ g₂ : L₂}

omit [BIAffine PROP] in
/-- Simulation: along an adjunction `ρ W ≤ y ↔ W ≤ ρ' y` whose left adjoint maps the closure into
`clo₂` (`hclo`) and one step into `gpaco F₂ clo₂ r₂ (ρ W)` (`hstep`), the image of `gwp S d J r g`
is below `gpaco F₂ clo₂ r₂ g₂` when the image of `r` is (`hr`) and that of `g` is below `g₂` (`hg`).
-/
theorem gwp_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ W y, ρ W ≤ y ↔ W ≤ ρ' y) (hclo : ∀ W, ρ (wpClo S d W) ≤ clo₂ (ρ W))
    (hstep : ∀ W, ρ (wpStep S d J W) ≤ Lattice.gpaco F₂ clo₂ r₂ (ρ W))
    (hr : ρ r ≤ Lattice.gpaco F₂ clo₂ r₂ g₂) (hg : ρ g ≤ g₂) :
    ρ (fun a => gwp S d J r g a.1 a.2.1 a.2.2) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ :=
  Lattice.gpaco_sim wpStep_monotone hF₂ hclo₂ hρ hclo hstep hr hg

end simulation

/-! ## Joint monotonicity

Forked threads run at the mask of the domain, which grows with it, so no condition on the call
specification is needed. -/

section joint

variable {S' : NSet Nm} {d' : K → PROP} {J' : CallSpec PROP Nm Expr Val}
  {r g r' g' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Joint monotonicity: to a larger domain, a decoder whose masked updates include those of `d`
(`hfupd`), a larger call specification (`hJ`), larger hypotheses (`hr`, `hg`) and a larger mask. -/
theorem gwp_mono_fupdLe (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : J ≤ J') (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a)
    (hE : NSet.Subset E E') :
    gwp S d J r g E e Φ ⊢ gwp S' d' J' r' g' E' e Φ := by
  refine Entails.trans ?_ (gwp_mask_mono hE)
  refine Lattice.gpaco_le_gpaco (F₂ := wpStep S' d' J') (clo₂ := wpClo S' d') (r₂ := r') (g₂ := g')
    wpStep_monotone wpStep_monotone wpClo_monotone (fun W => wpClo_mono_fupdLe (W := W) hfupd) ?_
    (fun a => (hr a).trans (Lattice.gpaco_base (r := r') a)) hg (E, e, Φ)
  rintro W ⟨E₀, e₀, Φ₀⟩
  have hfork : ∀ e₁ Φ₁, W (S, e₁, Φ₁) ⊢
      Lattice.gupaco (wpStep S' d' J') (wpClo S' d') W (S', e₁, Φ₁) := by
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
  · exact wpPre_mono_fupdLe hfupd (NSet.Subset.refl E₀) (fun _ _ => le_gupaco_apply _) hfork
  · exact (CallSpec.call_le hJ _).trans (J'.call_monotone (fun a => le_gupaco_apply a) _)

theorem pwp_hyp_mono_fupdLe (hS : NSet.Subset S S')
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hJ : J ≤ J') (hg : ∀ a, g a ⊢ g' a) (hE : NSet.Subset E E') :
    pwp S d J g E e Φ ⊢ pwp S' d' J' g' E' e Φ :=
  gwp_mono_fupdLe hS hfupd hJ (fun _ => .rfl) hg hE

theorem gwp_mono_domain (h : NSet.Subset S S') : gwp S d J r g E e Φ ⊢ gwp S' d J r g E e Φ :=
  gwp_mono_fupdLe h (fun _ _ _ => fupd_mono_domain h) (CallSpec.le_refl J) (fun _ => .rfl)
    (fun _ => .rfl) (NSet.Subset.refl E)

end joint

end gwp

/-! ## Extensions of the domain and the decoder -/

section extension

variable {S S' : NSet Nm} {d d' : K → PROP} {J J' : CallSpec PROP Nm Expr Val}
  {g : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP}

/-- A weakest precondition at the empty hypothesis over `S` and `d` holds over every `(S', d')` that
extends them, against every larger call specification, at every larger mask and at every
hypothesis. -/
theorem pwp_mono_fupdLe (hw : FUpdLe S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ⊢ pwp S' d' J' g E' e Φ :=
  pwp_hyp_mono_fupdLe hw.subset hw.fupd_le hJ (fun _ => false_elim) hE

theorem pwp_wand_fupdLe (hw : FUpdLe S d S' d') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S' d' J' g E' e Ψ :=
  pwp_wand.trans (pwp_mono_fupdLe hw hJ hE)

end extension

/-! ## A persistent frame

A persistent proposition is carried into the reduct, the forked threads, the closure and the
calls, so that under it the call specification may change (`gwp_sim` along `R ∗ ·`). -/

section frame

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val} {R : PROP} [Persistent R]
  {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- A persistent proposition enters the reduct and every forked thread of a step of the
program. -/
theorem wpPre_sep_persistent :
    R ∗ wpPre S d W (E, e, Φ) ⊢ wpPre S d (fun a => iprop(R ∗ W a)) (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact sep_elim_right
  | none =>
    have hfork : ∀ efs : List Expr, R ∗ ([∗list] ef ∈ efs, W (S, ef, forkPost)) ⊢
        [∗list] ef ∈ efs, iprop(R ∗ W (S, ef, forkPost)) := fun _ =>
      (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
        (bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans bigSepL_sep_eqv.2
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro ⟨#HR, H⟩ %σ HSI
    ihave H := H $$ HSI
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iapply hfork
      isplitr
      · iexact HR
      · iexact Hefs

omit [ProgramG PROP State Val] in
/-- A persistent proposition enters the closure of the weakest precondition. -/
theorem wpClo_sep_persistent (a : NSet Nm × Expr × (Val → PROP)) :
    R ∗ wpClo S d W a ⊢ wpClo S d (fun a => iprop(R ∗ W a)) a := by
  obtain ⟨E, e, Φ⟩ := a
  refine sep_or_left.1.trans (or_mono ?_ (sep_or_left.1.trans (or_mono ?_ fupd_frame_left)))
  · dsimp only [bindClo]
    iintro ⟨#HR, %ctx, %e₀, %Ψ, %h, H, HK⟩
    iexists ctx, e₀, Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      isplitr
      · iexact HR
      · iapply HK
        iexact HΨ
  · dsimp only [weakenClo]
    iintro ⟨#HR, %E', %Ψ, %h, H, HK⟩
    iexists E', Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · isplitr
      · iexact HR
      · iexact H
    · iexact HK

/-- Monotonicity in the call specification under a persistent proposition: if, with `R`, every
call that satisfies `J` satisfies `J'` with `R` added to the weakest preconditions it mentions
(`h`), then `R` and a weakest precondition against `J` give one against `J'`, at the same
hypotheses. -/
theorem gwp_mono_callSpec_persistent {J' : CallSpec PROP Nm Expr Val}
    {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ W E e Q, R ∗ J.spec W E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) E e Q) :
    R ∗ gwp S d J r g E e Φ ⊢ gwp S d J' r g E e Φ := by
  have hρ : ∀ W W' : NSet Nm × Expr × (Val → PROP) → PROP,
      (fun a => iprop(R ∗ W a)) ≤ W' ↔ W ≤ fun a => iprop(R -∗ W' a) := fun W W' => by
    rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
    exact ⟨fun h a => wand_intro (sep_comm.1.trans (h a)), fun h a => wand_elim_swap (h a)⟩
  refine Lattice.pi_le_iff_entails.1 (gwp_sim (ρ := fun W a => iprop(R ∗ W a))
    (ρ' := fun W' a => iprop(R -∗ W' a)) (F₂ := wpStep S d J') (clo₂ := wpClo S d) (r₂ := r)
    (g₂ := g) wpStep_monotone wpClo_monotone hρ ?_ ?_ ?_ ?_) (E, e, Φ)
  · exact fun W => Lattice.pi_le_iff_entails.2 (wpClo_sep_persistent (W := W))
  · intro W
    refine Lattice.pi_le_iff_entails.2 fun ⟨E₀, e₀, Φ₀⟩ => ?_
    have hW : ∀ a, iprop(R ∗ W a) ⊢ gwp S d J' (fun a => iprop(R ∗ W a))
        (fun a => iprop(R ∗ W a)) a.1 a.2.1 a.2.2 := fun ⟨_, _, _⟩ =>
      gwp_base (r := fun a => iprop(R ∗ W a))
    refine (sep_mono_right wpStep_elim).trans (Entails.trans ?_ gwp_step)
    refine fupd_frame_left.trans (fupd_mono (sep_or_left.1.trans (or_mono ?_ ?_)))
    · exact wpPre_sep_persistent.trans (wpPre_monotone hW _)
    · rw [CallSpec.call_eq, CallSpec.call_eq]
      iintro ⟨#HR, %ctx, %e', %hctx, H⟩
      iexists ctx, e'
      isplitr
      · ipureintro; exact hctx
      iapply J'.mono hW
      iapply J'.wand
      isplitl [H]
      · iapply h
        isplitr
        · iexact HR
        · iexact H
      · iintro %v Hv
        iapply hW
        isplitr
        · iexact HR
        · iexact Hv
  · exact Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ => sep_elim_right.trans gwp_base
  · exact Lattice.pi_le_iff_entails.2 fun _ => sep_elim_right

end frame

end NoStepIndex

end
