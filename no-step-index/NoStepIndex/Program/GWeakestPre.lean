/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Program.WeakestPre
public import NoStepIndex.Fixpoint.GPaco

/-! # The weakest precondition with coinduction hypotheses

`gwp S d r g E e Φ` is `gpaco` (`Fixpoint/GPaco.lean`) of the step functional `wpPre S d` up to
the closure `wpClo S d` (bind, weakening, updates; `wpClo_wcompatible`): the hypothesis `r` is
usable now, `g` after a step. At `⊥ ⊥` it is `wp` (`gwp_bot`). Every rule holds at arbitrary
hypotheses; a loop is proved by `gwp_coind`, its recursive call closed by `gwp_base`. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open scoped Lattice

section bridge

variable {PROP : Type _} [BI PROP] {A : Type _} {F : (A → PROP) → (A → PROP)}

/-- The greatest fixed point of `Fixpoint/BIFix.lean` is that of the lattice of families. -/
theorem gfp_bientails_lattice_gfp (hF : Mono F) (a : A) : gfp F a ⊣⊢ Lattice.gfp F a :=
  ⟨Lattice.pi_le_iff_entails.1 (Lattice.gfp_coind (x := gfp F) fun a => gfp_unfold_1 hF a) a,
    gfp_coind (X := Lattice.gfp F) (Lattice.pi_le_iff_entails.1 (Lattice.gfp_unfold_le hF)) a⟩

end bridge

variable {PROP : Type _} [BI PROP] {Nm K : Type _}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]

/-! ## The closure -/

/-- Bind, with weakening of the mask: `W (E', e, Ψ)` for `E' ⊆ E`, every value of `Ψ`
continuing in the evaluation context `ctx` at `E`, gives `(E, ctx e, Φ)`. -/
def bindClo (W : NSet Nm × Expr × (Val → PROP) → PROP) : NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e', Φ) => iprop(∃ (ctx : Expr → Expr) (_ : Context ctx) (E' : NSet Nm) (e : Expr)
      (Ψ : Val → PROP), ⌜e' = ctx e ∧ NSet.Subset E' E⌝ ∗ W (E', e, Ψ) ∗
        ∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ))

section bindClo

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

theorem bindClo_monotone :
    Lattice.Monotone (bindClo (PROP := PROP) (Nm := Nm) (Expr := Expr)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      exists_mono fun _ => sep_mono_right <| sep_mono (h _) <|
        forall_mono fun _ => wand_mono_right (h _)

theorem bindClo_intro (ctx : Expr → Expr) [Context ctx] (hE : NSet.Subset E' E) :
    W (E', e, Ψ) ∗ (∀ v, Ψ v -∗ W (E, ctx (ofVal v), Φ)) ⊢ bindClo W (E, ctx e, Φ) := by
  dsimp only [bindClo]
  iintro ⟨H, HK⟩
  iexists ctx, inferInstance, E', e, Ψ
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  isplitl [H]
  · iexact H
  · iexact HK

end bindClo

variable [BIUpdate PROP] [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP}

/-- Weakening of the postcondition under an update, and of the mask: `W (E', e, Ψ)` for
`E' ⊆ E`, every value of `Ψ` updating into `Φ` at `E`, gives `(E, e, Φ)`. -/
def weakenClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => iprop(∃ (E' : NSet Nm) (Ψ : Val → PROP), ⌜NSet.Subset E' E⌝ ∗ W (E', e, Ψ) ∗
      ∀ v, Ψ v -∗ fupd S d E E (Φ v))

/-- A masked update with an unchanged mask in front. -/
def fupdClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => fupd S d E E (W (E, e, Φ))

/-- The closure of the weakest precondition. -/
def wpClo (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP :=
  bindClo W ⊔ weakenClo S d W ⊔ fupdClo S d W

section closure

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

theorem weakenClo_monotone : Lattice.Monotone (weakenClo (Expr := Expr) (Val := Val) S d) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => sep_mono_right <| sep_mono_left (h _)

theorem fupdClo_monotone : Lattice.Monotone (fupdClo (Expr := Expr) (Val := Val) S d) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ => fupd_mono (h _)

theorem wpClo_monotone : Lattice.Monotone (wpClo (Expr := Expr) S d) :=
  fun _ _ h => Lattice.sup_le_sup (Lattice.sup_le_sup (bindClo_monotone h)
    (weakenClo_monotone h)) (fupdClo_monotone h)

theorem bindClo_le_wpClo : bindClo W ≤ wpClo S d W :=
  Lattice.le_trans Lattice.le_sup_left Lattice.le_sup_left

theorem weakenClo_le_wpClo : weakenClo S d W ≤ wpClo S d W :=
  Lattice.le_trans Lattice.le_sup_right Lattice.le_sup_left

theorem fupdClo_le_wpClo : fupdClo S d W ≤ wpClo S d W := Lattice.le_sup_right

theorem weakenClo_intro (hE : NSet.Subset E' E) :
    W (E', e, Ψ) ∗ (∀ v, Ψ v -∗ fupd S d E E (Φ v)) ⊢ weakenClo S d W (E, e, Φ) := by
  dsimp only [weakenClo]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro; exact hE
  isplitl [H]
  · iexact H
  · iexact HK

end closure

variable [ProgramG PROP State Val]

/-! ### Weak compatibility: one step of each part -/

section compatible

variable {W : NSet Nm × Expr × (Val → PROP) → PROP}

theorem wpPre_monotone : Lattice.Monotone (wpPre (Expr := Expr) S d) := wpPre_mono

theorem le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    W a ⊢ Lattice.gupaco (wpPre S d) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a

theorem wpPre_le_gupaco_apply (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d W a ⊢ Lattice.gupaco (wpPre S d) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1
    (Lattice.le_trans (wpPre_monotone Lattice.gpaco_base) (Lattice.gpaco_step wpPre_monotone)) a

theorem clo_gupaco_apply {clo : (NSet Nm × Expr × (Val → PROP) → PROP) →
    (NSet Nm × Expr × (Val → PROP) → PROP)} (hclo : ∀ X, clo X ≤ wpClo S d X)
    (a : NSet Nm × Expr × (Val → PROP)) :
    clo (Lattice.gupaco (wpPre S d) (wpClo S d) W) a ⊢
      Lattice.gupaco (wpPre S d) (wpClo S d) W a :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans (hclo _) (Lattice.clo_gpaco_le wpClo_monotone)) a

variable [BIAffine PROP]

theorem bindClo_wpPre (a : NSet Nm × Expr × (Val → PROP)) :
    bindClo (wpPre S d W) a ⊢ wpPre S d (Lattice.gupaco (wpPre S d) (wpClo S d) W) a := by
  obtain ⟨E, e', Φ⟩ := a
  dsimp only [bindClo]
  iintro ⟨%ctx, %hctx, %E', %e, %Ψ, %⟨he, hE⟩, H, HK⟩
  subst he
  cases h : toVal e with
  | some v =>
    obtain rfl := coe_of_toVal_eq_some h
    iapply fupd_wpPre
    icases (BIBase.BiEntails.of_eq (wpPre_of_toVal_some h)).1 $$ H with H
    imod fupd_mask_mono hE $$ H with H
    imodintro
    iapply wpPre_mono (fun a => le_gupaco_apply a)
    iapply HK
    iexact H
  | none =>
    rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill h)]
    icases (BIBase.BiEntails.of_eq (wpPre_of_toVal_none h)).1 $$ H with H
    iintro %σ HSI
    imod fupd_mask_subseteq (S := S) (d := d) hE with Hclose
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, H, Hefs⟩
    imod Hclose
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H HK]
    · iapply clo_gupaco_apply (fun _ => bindClo_le_wpClo)
      iapply bindClo_intro ctx hE
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v HΨ
        iapply wpPre_le_gupaco_apply
        iapply HK
        iexact HΨ
    · iapply bigSepL_mono fun _ => le_gupaco_apply _
      iexact Hefs

theorem weakenClo_wpPre (a : NSet Nm × Expr × (Val → PROP)) :
    weakenClo S d (wpPre S d W) a ⊢
      wpPre S d (Lattice.gupaco (wpPre S d) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  dsimp only [weakenClo]
  iintro ⟨%E', %Ψ, %hE, H, HK⟩
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    imod fupd_mask_mono hE $$ H with H
    iapply HK
    iexact H
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro %σ HSI
    imod fupd_mask_subseteq (S := S) (d := d) hE with Hclose
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
    imod Hclose
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H HK]
    · iapply clo_gupaco_apply (fun _ => weakenClo_le_wpClo)
      iapply weakenClo_intro hE
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iexact HK
    · iapply bigSepL_mono fun _ => le_gupaco_apply _
      iexact Hefs

theorem fupdClo_wpPre (a : NSet Nm × Expr × (Val → PROP)) :
    fupdClo S d (wpPre S d W) a ⊢ wpPre S d (Lattice.gupaco (wpPre S d) (wpClo S d) W) a := by
  obtain ⟨E, e, Φ⟩ := a
  exact fupd_wpPre.trans (wpPre_mono (fun a => le_gupaco_apply a) _)

/-- The closure is weakly compatible with the step functional. -/
theorem wpClo_wcompatible : Lattice.WCompatible (wpPre S d) (wpClo (Expr := Expr) S d) :=
  Lattice.wcompatible_sup (clo₁ := fun W => bindClo W ⊔ weakenClo S d W) (clo₂ := fupdClo S d)
    (fun _ _ h => Lattice.sup_le_sup (bindClo_monotone h) (weakenClo_monotone h))
    fupdClo_monotone
    (fun _ => Lattice.sup_le (fun a => bindClo_wpPre a) (fun a => weakenClo_wpPre a))
    (fun _ a => fupdClo_wpPre a)

end compatible

/-! ## The judgment -/

/-- The weakest precondition with the coinduction hypotheses `r`, usable now, and `g`, usable
after a step. -/
def gwp (S : NSet Nm) (d : K → PROP) (r g : NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  Lattice.gpaco (wpPre S d) (wpClo S d) r g (E, e, Φ)

section gwp

variable {r g r' g' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' E₁ E₂ : NSet Nm}
  {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → PROP} {R : PROP}

/-- A step of the step functional, after which the guarded hypothesis is current. -/
theorem gwp_step :
    wpPre S d (fun a => gwp S d g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d r g E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step wpPre_monotone) (E, e, Φ)

/-- The hypothesis usable now. -/
theorem gwp_base : r (E, e, Φ) ⊢ gwp S d r g E e Φ :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base (E, e, Φ)

/-- The plain weakest precondition holds at any hypotheses. -/
theorem wp_gwp : wp S d E e Φ ⊢ gwp S d r g E e Φ :=
  (gfp_bientails_lattice_gfp wpPre_mono _).1.trans
    (Lattice.pi_le_iff_entails.1 (Lattice.gfp_le_gpaco wpPre_monotone) _)

/-- Monotonicity in the hypotheses. -/
theorem gwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    gwp S d r g E e Φ ⊢ gwp S d r' g' E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone wpPre_monotone hr hg) (E, e, Φ)

/-- A masked update with an unchanged mask is absorbed. -/
theorem fupd_gwp : fupd S d E E (gwp S d r g E e Φ) ⊢ gwp S d r g E e Φ :=
  Lattice.pi_le_iff_entails.1
    (Lattice.le_trans fupdClo_le_wpClo (Lattice.clo_gpaco_le wpClo_monotone)) (E, e, Φ)

/-- Strong monotonicity: the mask may grow, and the postcondition is weakened through a masked
update at the larger mask. -/
theorem gwp_strong_mono (hE : NSet.Subset E₁ E₂) :
    gwp S d r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) ⊢ gwp S d r g E₂ e Ψ :=
  (weakenClo_intro hE).trans <| Lattice.pi_le_iff_entails.1
    (Lattice.le_trans weakenClo_le_wpClo (Lattice.clo_gpaco_le wpClo_monotone)) (E₂, e, Ψ)

/-- Bind, with a smaller mask for the inner expression. -/
theorem gwp_bind_strong (ctx : Expr → Expr) [Context ctx] (hE : NSet.Subset E' E) :
    gwp S d r g E' e Ψ ∗ (∀ v, Ψ v -∗ gwp S d r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d r g E (ctx e) Φ :=
  (bindClo_intro ctx hE).trans <| Lattice.pi_le_iff_entails.1
    (Lattice.le_trans bindClo_le_wpClo (Lattice.clo_gpaco_le wpClo_monotone)) (E, ctx e, Φ)

/-- Bind: the inner expression and the continuation at the same hypotheses. -/
theorem gwp_bind (ctx : Expr → Expr) [Context ctx] :
    gwp S d r g E e (fun v => gwp S d r g E (ctx (ofVal v)) Φ) ⊢ gwp S d r g E (ctx e) Φ := by
  iintro H
  iapply gwp_bind_strong ctx (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

/-- A value, from a masked update into the postcondition. -/
theorem gwp_value_fupd : fupd S d E E (Φ v) ⊢ gwp S d r g E (ofVal v : Expr) Φ :=
  (BIBase.Entails.of_eq (wpPre_of_toVal_some (toVal_coe v)).symm).trans gwp_step

/-- A value satisfies `gwp` of a postcondition that holds of it. -/
theorem gwp_value : Φ v ⊢ gwp S d r g E (ofVal v : Expr) Φ := fupd_intro.trans gwp_value_fupd

/-- Monotonicity in the postcondition. -/
theorem gwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : gwp S d r g E e Φ ⊢ gwp S d r g E e Ψ := by
  iintro Hwp
  iapply gwp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iapply h
  iexact HΦ

/-- Monotonicity in the mask. -/
theorem gwp_mask_mono (hE : NSet.Subset E₁ E₂) : gwp S d r g E₁ e Φ ⊢ gwp S d r g E₂ e Φ := by
  iintro Hwp
  iapply gwp_strong_mono hE
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iexact HΦ

/-- A masked update in the postcondition is absorbed. -/
theorem gwp_fupd : gwp S d r g E e (fun v => fupd S d E E (Φ v)) ⊢ gwp S d r g E e Φ := by
  iintro Hwp
  iapply gwp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  iexact HΦ

/-- Weakening the postcondition by a wand. -/
theorem gwp_wand : gwp S d r g E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ gwp S d r g E e Ψ := by
  iintro ⟨Hwp, H⟩
  iapply gwp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iapply H
  iexact HΦ

/-- Framing a resource into the postcondition (on the left). -/
theorem gwp_frame_left : R ∗ gwp S d r g E e Φ ⊢ gwp S d r g E e fun v => iprop(R ∗ Φ v) := by
  iintro ⟨HR, Hwp⟩
  iapply gwp_wand
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  isplitl [HR]
  · iexact HR
  · iexact HΦ

/-- Framing a resource into the postcondition (on the right). -/
theorem gwp_frame_right : gwp S d r g E e Φ ∗ R ⊢ gwp S d r g E e fun v => iprop(Φ v ∗ R) := by
  iintro ⟨Hwp, HR⟩
  iapply gwp_wand
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  isplitl [HΦ]
  · iexact HΦ
  · iexact HR

/-- The non-value case of the step functional as an introduction rule: the reduct and the
forked threads continue at the guarded hypothesis. -/
theorem gwp_lift_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ gwp S d g g E e₂ Φ ∗
          [∗list] ef ∈ efs, gwp S d g g S ef forkPost))) ⊢ gwp S d r g E e Φ := by
  refine Entails.trans ?_ gwp_step
  rw [wpPre_of_toVal_none h]

end gwp

/-! ### Rules that need an affine logic -/

variable [BIAffine PROP]

section gwpAffine

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr}
  {Φ : Val → PROP}

/-- With no hypotheses, `gwp` is `wp`. -/
theorem gwp_bot : gwp S d ⊥ ⊥ E e Φ ⊣⊢ wp S d E e Φ :=
  ⟨(Lattice.pi_le_iff_entails.1 (Lattice.gpaco_init wpPre_monotone wpClo_wcompatible) _).trans
    (gfp_bientails_lattice_gfp wpPre_mono _).2, wp_gwp⟩

/-- One pure, deterministic step that forks no thread, for any family. -/
theorem wpPre_lift_pure_det_step [Inhabited State] {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (X (E, e₂, Φ)) ⊢ wpPre S d X (E, e₁, Φ) := by
  rw [wpPre_of_toVal_none (toVal_none_of_reducible (hsafe default))]
  iintro H %σ HSI
  imod H
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E) with Hclose
  imodintro
  isplitr
  · ipureintro; exact hsafe σ
  iintro %obs %e₂' %σ₂ %efs %hstep
  obtain ⟨rfl, rfl, rfl⟩ := hdet hstep
  imod Hclose
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [H]
  · iexact H
  · iempintro

/-- A pure, deterministic step that forks no thread. -/
theorem gwp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (gwp S d g g E e₂ Φ) ⊢ gwp S d r g E e₁ Φ :=
  (wpPre_lift_pure_det_step hsafe hdet).trans gwp_step

/-- A pure step. -/
theorem gwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    gwp S d g g E e₂ Φ ⊢ gwp S d r g E e₁ Φ :=
  fupd_intro.trans <| gwp_lift_pure_det_step
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

/-- A nonempty sequence of pure steps. -/
theorem gwp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n + 1] e₂) :
    gwp S d g g E e₂ Φ ⊢ gwp S d r g E e₁ Φ := by
  induction n generalizing e₂ with
  | zero =>
    cases hpure with
    | tail y first last =>
      cases first
      exact gwp_pure_step last
  | succ n ih =>
    cases hpure with
    | tail y first last => exact (gwp_pure_step (r := g) last).trans (ih first)

/-- A nonempty sequence of pure steps, as given by an instance of `PureExec`. -/
theorem gwp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ (n + 1) e₁ e₂]
    (hφ : φ) : gwp S d g g E e₂ Φ ⊢ gwp S d r g E e₁ Φ :=
  gwp_pure_steps (h.pureExec hφ)

/-- For an atomic expression, the masks may change around it; the premise is plain. -/
theorem gwp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (wp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) ⊢ gwp S d r g E₁ e Φ :=
  wp_atomic.trans wp_gwp

/-- Coinduction: the configurations `(E, e x, Φ x)` for `I x` satisfy `gwp` if they do with
themselves as a hypothesis usable after a step, at every `g' ≥ g`. -/
theorem gwp_coind {A : Type _} {I : A → PROP} {e : A → Expr} {Φ : A → Val → PROP} :
    □ (∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (E, e x, Φ x)) -∗ ∀ x, I x -∗ gwp S d r g' E (e x) (Φ x)) ⊢
      ∀ x, I x -∗ gwp S d r g E (e x) (Φ x) := by
  suffices h : ∀ P : PROP, (P ⊢ ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP,
      □ (∀ a, g a -∗ g' a) -∗ □ (∀ x, I x -∗ g' (E, e x, Φ x)) -∗
        ∀ x, I x -∗ gwp S d r g' E (e x) (Φ x)) →
      □ P ⊢ ∀ x, I x -∗ gwp S d r g E (e x) (Φ x) from h _ .rfl
  intro P hP
  have key := Lattice.gpaco_cofix (F := wpPre S d) (clo := wpClo S d) (r := r) (g := g)
    (l := fun a => iprop(∃ y, ⌜a = (E, e y, Φ y)⌝ ∗ □ P ∗ I y)) wpPre_monotone wpClo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2 fun a => by
      change _ ⊢ gwp S d r g' a.1 a.2.1 a.2.2
      iintro ⟨%y, %ha, #HP, HI⟩
      subst ha
      iapply hP $$ HP %g' [] [] %y HI
      · iintro !> %a Ha
        iapply (Lattice.pi_le_iff_entails.1 hg a)
        iexact Ha
      · iintro !> %z HI
        iapply (Lattice.pi_le_iff_entails.1 hl (E, e z, Φ z))
        iexists z
        isplitr
        · ipureintro; rfl
        isplitl []
        · iexact HP
        · iexact HI
  have key' : ∀ x, _ ⊢ gwp S d r g E (e x) (Φ x) := fun x =>
    Lattice.pi_le_iff_entails.1 key (E, e x, Φ x)
  iintro #HP %x HI
  iapply key'
  iexists x
  isplitr
  · ipureintro; rfl
  isplitl []
  · iexact HP
  · iexact HI

end gwpAffine

/-! ### Proof-mode instances -/

section gwpProofMode

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `gwp` goal at that mask. -/
instance (priority := high) elimModal_fupd_gwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (gwp S d r g E e Φ) (gwp S d r g E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `imod` on a basic update in a `gwp` goal. -/
instance elimModal_bupd_gwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (gwp S d r g E e Φ) (gwp S d r g E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `imod` on a mask-changing masked update in a `gwp` goal of an atomic expression: the goal
becomes a plain `wp` at the update's final mask. -/
instance elimModal_fupd_gwp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (gwp S d r g E₁ e Φ) (wp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (by haveI := h; exact gwp_atomic)

/-- `ihave`/`ispecialize` with a `>` pattern in a `gwp` goal. -/
instance addModal_fupd_gwp (P : PROP) : AddModal (fupd S d E E P) P (gwp S d r g E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `iexact`/`iapply` of a plain `wp` hypothesis in a `gwp` goal. -/
instance fromAssumption_wp_gwp (p : Bool) :
    FromAssumption p .in (wp S d E e Φ) (gwp S d r g E e Φ) where
  from_assumption := intuitionisticallyIf_elim.trans wp_gwp

set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a plain specification (a wand into `wp`) in a `gwp` goal. -/
instance (priority := low) intoWand_wp_gwp (p q : Bool) (P P' : PROP)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ wp S d E e Φ) (.matching .result) P (gwp S d r g E e Φ) where
  into_wand := (intuitionisticallyIf_mono <| wand_mono h.1 wp_gwp).trans intuitionisticallyIf_elim

end gwpProofMode

end NoStepIndex
