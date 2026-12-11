import NoStepIndex.Core.Program.Closure
import NoStepIndex.Core.Program.Total.Judgment

/-! # The weakest precondition

`gwp S d J r g E e Φ`, generalized parameterized coinduction (`Lattice.gpaco`) of one step
`wpStep S d J` up to the closure `wpClo S d` (`NoStepIndex/Core/Program/Closure.lean`), with the
hypotheses `r`, usable at once, and `g`, usable after a step; `pwp S d J X = gwp S d J ⊥ X`, and
a plain specification is at the empty hypothesis `⊥` (`noHyp`). This file gives:

* the rules at all hypotheses: the hypotheses and the steps (`gwp_base`, `gwp_step`, `wpPre_gwp`,
  `iface_gwp`, `gwp_lift_step`, `gwp_lift_atomic_step`, `gwp_pure_step`), the closure (bind
  `gwp_bind`, consequence and framing `gwp_strong_mono`, `gwp_wand`, `gwp_frame_left`, masked
  updates `fupd_gwp`, the mask `gwp_mask_mono`), the growth of the interface (`gwp_mono_iface`),
  and proof-mode instances;
* coinduction (`gwp_cofix`, `gwp_cofix_indexed`, `gwp_coind`, `gwp_coind_step`, `gwp_acc`; for
  `pwp`, `pwp_coind`, `pwp_coind_bot`, `pwp_acc`, `pwp_pcoind`) and the rules of `pwp`;
* against a composable interface, the greatest fixed point (`pwp_eq_gfp`), the unfolding
  (`pwp_unfold`, `pwp_unfold_bot`), the inversion at a value (`pwp_value_inv`, which also needs
  `Iface.NotValue`) and bind with a guarded continuation (`gwp_bind_guarded`);
* against the empty interface at the empty hypothesis, a fixed point of the step functional of
  the program alone (`pwp_empty_fp`), so the laws of `NoStepIndex/Core/Program/Core.lean` hold of it
  (adequacy, and the rule of atomic expressions `gwp_atomic`); and a total weakest precondition
  is one against every interface at all hypotheses (`twp_gwp`).

Simulation and monotonicity in the world are in `NoStepIndex/Core/Program/World.lean`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

/-! ## The empty hypothesis -/

section noHyp

variable {PROP : Type _} [BI PROP] {Nm Expr Val : Type _}

/-- The empty coinduction hypothesis: no configuration is assumed. -/
abbrev noHyp : NSet Nm × Expr × (Val → PROP) → PROP := fun _ => iprop(False)

end noHyp

/-- `⊥`, the empty coinduction hypothesis (`noHyp`). A plain specification is
`pwp S d J ⊥ E e Φ`. -/
scoped notation "⊥" => noHyp

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

/-! ## The weakest precondition -/

/-- The weakest precondition over the domain `S` at the decoder `d`, against the interface `J`,
with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step: generalized
parameterized coinduction (`Lattice.gpaco`) of the step `wpStep S d J` up to the closure
`wpClo S d`. -/
def gwp (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (r g : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  Lattice.gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)

/-- The weakest precondition with the coinduction hypothesis `X`, usable after a step: `gwp` with
no hypothesis usable at once. At the empty hypothesis `⊥` it is the plain weakest
precondition. -/
abbrev pwp (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val)
    (X : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gwp S d J ⊥ X E e Φ

section gupaco

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] in
/-- `gwp`, as a family, is `gpaco`. -/
theorem gwp_eq_gpaco :
    (fun a => gwp S d J r g a.1 a.2.1 a.2.2) = Lattice.gpaco (wpStep S d J) (wpClo S d) r g :=
  rfl

end gupaco

/-! ## Rules at all hypotheses

These hold against every interface and at all hypotheses. -/

section gwp

variable {r g r' g' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' E₁ E₂ : NSet Nm}
  {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → PROP} {R : PROP}

omit [BIAffine PROP] in
/-- The hypothesis usable at once. -/
theorem gwp_base : r (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base (E, e, Φ)

omit [BIAffine PROP] in
/-- One step, after which the guarded hypothesis is usable at once. -/
theorem gwp_step :
    wpStep S d J (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step wpStep_monotone) (E, e, Φ)

omit [BIAffine PROP] in
/-- A step of the program, after which the guarded hypothesis is usable at once. -/
theorem wpPre_gwp :
    wpPre S d (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  wpPre_wpStep.trans gwp_step

omit [BIAffine PROP] in
/-- An operation of the interface, whose continuations may use the guarded hypothesis at
once. -/
theorem iface_gwp :
    J (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  iface_wpStep.trans gwp_step

omit [BIAffine PROP] in
/-- Monotonicity in the hypotheses. -/
theorem gwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    gwp S d J r g E e Φ ⊢ gwp S d J r' g' E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone wpStep_monotone hr hg) (E, e, Φ)

omit [BIAffine PROP] in
/-- The weakest precondition at the guarded hypothesis usable at once is weaker. -/
theorem gwp_of_guard (h : ∀ a, r a ⊢ g a) : gwp S d J r g E e Φ ⊢ gwp S d J g g E e Φ :=
  gwp_hyp_mono h fun _ => .rfl

omit [BIAffine PROP] in
/-- `gwp` is a pre-fixed point of the step: the hypothesis of the laws `wpPre_fp_*` of
`NoStepIndex/Core/Program/Core.lean`. -/
theorem wpStep_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans
    (wpStep_monotone (Lattice.gpaco_monotone wpStep_monotone Lattice.le_sup_right
      Lattice.le_sup_left)) (Lattice.gpaco_step_gen wpStep_monotone)) a

omit [BIAffine PROP] in
/-- `gwp` is a pre-fixed point of the step functional of the program. -/
theorem wpPre_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  exact wpPre_wpStep.trans (wpStep_gwp_fold _)

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed. -/
theorem fupd_gwp : fupd S d E E (gwp S d J r g E e Φ) ⊢ gwp S d J r g E e Φ :=
  (fupdClo_wpClo (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) (E, e, Φ)).trans <|
    Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) (E, e, Φ)

omit [BIAffine PROP] in
/-- Weakening at a smaller mask: the mask grows, and the postcondition is weakened through a
masked update at the smaller mask. -/
theorem gwp_weaken (hE : NSet.Subset E₁ E₂) :
    gwp S d J r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₁ E₁ (Ψ v)) ⊢ gwp S d J r g E₂ e Ψ :=
  (weakenClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) hE).trans <|
    (weakenClo_wpClo _).trans <|
      Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) (E₂, e, Ψ)

omit [BIAffine PROP] in
/-- Bind, with the continuation as a frame: an expression in an evaluation context, from the
expression with a postcondition from which the context continues. -/
theorem gwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ :=
  (bindClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) ctx).trans <|
    (bindClo_wpClo (S := S) (d := d) _).trans <|
      Lattice.pi_le_iff_entails.1 (Lattice.clo_gpaco_le wpClo_monotone) (E, ctx e, Φ)

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression with the context's weakest precondition as its postcondition. -/
theorem gwp_bind (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e (fun v => gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  iintro H
  iapply gwp_bind_wand ctx
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update. -/
theorem gwp_value_fupd : fupd S d E E (Φ v) ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans wpPre_gwp

omit [BIAffine PROP] in
/-- A value whose postcondition holds. -/
theorem gwp_value : Φ v ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  fupd_intro.trans gwp_value_fupd

/-- Strong monotonicity: the mask may grow, and the postcondition is weakened through a masked
update at the larger mask. -/
theorem gwp_strong_mono (hE : NSet.Subset E₁ E₂) :
    gwp S d J r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) ⊢ gwp S d J r g E₂ e Ψ := by
  iintro ⟨H, HK⟩
  iapply gwp_weaken (NSet.Subset.refl E₂)
  isplitl [H]
  · iapply gwp_weaken hE (Ψ := Φ)
    isplitl [H]
    · iexact H
    · iintro %v Hv
      imodintro
      iexact Hv
  · iexact HK

/-- Bind, with a smaller mask for the inner expression. -/
theorem gwp_bind_strong (ctx : Expr → Expr) [Context ctx] (hE : NSet.Subset E' E) :
    gwp S d J r g E' e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  iintro ⟨H, HK⟩
  iapply gwp_bind_wand ctx
  isplitl [H]
  · iapply gwp_weaken hE (Ψ := Ψ)
    isplitl [H]
    · iexact H
    · iintro %v Hv
      imodintro
      iexact Hv
  · iexact HK

/-- Monotonicity in the postcondition. -/
theorem gwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : gwp S d J r g E e Φ ⊢ gwp S d J r g E e Ψ := by
  iintro H
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply h
    iexact Hv

/-- The mask may grow. -/
theorem gwp_mask_mono (hE : NSet.Subset E₁ E₂) : gwp S d J r g E₁ e Φ ⊢ gwp S d J r g E₂ e Φ := by
  iintro H
  iapply gwp_weaken hE
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iexact Hv

/-- A masked update in the postcondition is absorbed. -/
theorem gwp_fupd : gwp S d J r g E e (fun v => fupd S d E E (Φ v)) ⊢ gwp S d J r g E e Φ := by
  iintro H
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iexact Hv

/-- The wand rule. -/
theorem gwp_wand : gwp S d J r g E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ gwp S d J r g E e Ψ := by
  iintro ⟨H, HK⟩
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply HK
    iexact Hv

/-- Framing on the left. -/
theorem gwp_frame_left : R ∗ gwp S d J r g E e Φ ⊢ gwp S d J r g E e fun v => iprop(R ∗ Φ v) := by
  iintro ⟨HR, H⟩
  iapply gwp_wand
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [HR]
    · iexact HR
    · iexact Hv

/-- Framing on the right. -/
theorem gwp_frame_right : gwp S d J r g E e Φ ∗ R ⊢ gwp S d J r g E e fun v => iprop(Φ v ∗ R) := by
  iintro ⟨H, HR⟩
  iapply gwp_wand
  isplitl [H]
  · iexact H
  · iintro %v Hv
    isplitl [Hv]
    · iexact Hv
    · iexact HR

omit [BIAffine PROP] in
/-- The non-value case of a step of the program, as an introduction rule: the reduct and the
forked threads may use the guarded hypothesis at once. -/
theorem gwp_lift_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ gwp S d J g g E e₂ Φ ∗
          [∗list] ef ∈ efs, gwp S d J g g S ef forkPost))) ⊢ gwp S d J r g E e Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_none h)).2.trans wpPre_gwp

/-- A step into a value, with the masks unchanged; the forked threads may use the guarded
hypothesis at once. -/
theorem gwp_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, gwp S d J g g S ef forkPost))) ⊢ gwp S d J r g E e Φ := by
  refine Entails.trans ?_ (gwp_lift_step h)
  iintro H %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imod fupd_mask_subset (S := S) (d := d) (NSet.empty_subset E) with Hclose
  imodintro
  isplitr
  · ipureintro; exact hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  imod Hclose
  imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, ⟨%v, %hv, HΦ⟩, Hefs⟩
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [HΦ]
  · obtain rfl := coe_of_toVal_eq_some hv
    iapply gwp_value
    iexact HΦ
  · iexact Hefs

/-- A pure, deterministic step that forks no thread; the reduct may use the guarded hypothesis
at once. -/
theorem gwp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (gwp S d J g g E e₂ Φ) ⊢ gwp S d J r g E e₁ Φ :=
  (wpPre_lift_pure_det_step hsafe hdet).trans wpPre_gwp

/-- A pure step; the reduct may use the guarded hypothesis at once. -/
theorem gwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ :=
  fupd_intro.trans <| gwp_lift_pure_det_step
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

/-- A nonempty sequence of pure steps; the reduct may use the guarded hypothesis at once. -/
theorem gwp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n + 1] e₂) :
    gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ := by
  induction n generalizing e₂ with
  | zero =>
    cases hpure with
    | tail y first last =>
      cases first
      exact gwp_pure_step last
  | succ n ih =>
    cases hpure with
    | tail y first last => exact (gwp_pure_step (r := g) last).trans (ih first)

/-- A nonempty sequence of pure steps, as given by an instance of `PureExec`; the reduct may use
the guarded hypothesis at once. -/
theorem gwp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ (n + 1) e₁ e₂]
    (hφ : φ) : gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ :=
  gwp_pure_steps (h.pureExec hφ)

omit [BIAffine PROP] in
/-- Monotonicity in the interface: a larger interface (one that includes the operations of the
other, pointwise) gives a weaker weakest precondition. -/
theorem gwp_mono_iface {J' : Iface PROP Nm Expr Val} (h : J ≤ J') :
    gwp S d J r g E e Φ ⊢ gwp S d J' r g E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_mono_gen fun _ =>
    Lattice.pi_le_iff_entails.2 fun ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (h _ _))) (E, e, Φ)

omit [BIAffine PROP] in
/-- A weakest precondition against the empty interface is one against any interface. -/
theorem gwp_of_empty : gwp S d ∅ r g E e Φ ⊢ gwp S d J r g E e Φ :=
  gwp_mono_iface fun _ _ => false_elim

end gwp

/-! ### Proof-mode instances -/

section gwpProofMode

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `gwp` goal at that mask. -/
instance (priority := high) elimModal_fupd_gwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (gwp S d J r g E e Φ)
      (gwp S d J r g E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `imod` on a basic update in a `gwp` goal. -/
instance elimModal_bupd_gwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (gwp S d J r g E e Φ) (gwp S d J r g E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `ihave`/`ispecialize` with a `>` pattern in a `gwp` goal. -/
instance addModal_fupd_gwp (P : PROP) : AddModal (fupd S d E E P) P (gwp S d J r g E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

end gwpProofMode

/-! ## Coinduction

`gwp_cofix` is `Lattice.gpaco_cofix`: a candidate family `l` is added to the guarded hypothesis
while it is proved. Its hypotheses on the new guarded hypothesis `g'` are Lean-level
entailments, which survive any modality (for instance one whose introduction rule asks every
hypothesis of the context to have a rank); `gwp_coind` is its form in the proof mode. -/

section coind

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- **Coinduction**: a family `l` satisfies `gwp` with the guarded hypothesis `g` if it satisfies
`gwp` with every guarded hypothesis `g'` that contains `g` and `l`. -/
theorem gwp_cofix {l : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) →
      ∀ a, l a ⊢ gwp S d J r g' a.1 a.2.1 a.2.2) :
    l (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_cofix wpStep_monotone wpClo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2
      (h g' (Lattice.pi_le_iff_entails.1 hg) (Lattice.pi_le_iff_entails.1 hl))) (E, e, Φ)

omit [BIAffine PROP] in
/-- **Coinduction** for an indexed family of configurations `(E x, e x, Φ x)` under `I x`. -/
theorem gwp_cofix_indexed {A : Type _} {I : A → PROP} {E : A → NSet Nm} {e : A → Expr}
    {Φ : A → Val → PROP}
    (h : ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, (∀ a, g a ⊢ g' a) →
      (∀ x, I x ⊢ g' (E x, e x, Φ x)) → ∀ x, I x ⊢ gwp S d J r g' (E x) (e x) (Φ x))
    (x : A) : I x ⊢ gwp S d J r g (E x) (e x) (Φ x) := by
  have hl : ∀ y, I y ⊢ iprop(∃ z, ⌜((E y, e y, Φ y) : NSet Nm × Expr × (Val → PROP)) =
      (E z, e z, Φ z)⌝ ∧ I z) := fun y =>
    (and_intro (pure_intro rfl) .rfl).trans (exists_intro (Ψ := fun z =>
      iprop(⌜((E y, e y, Φ y) : NSet Nm × Expr × (Val → PROP)) = (E z, e z, Φ z)⌝ ∧ I z)) y)
  refine (hl x).trans (gwp_cofix (l := fun a => iprop(∃ z, ⌜a = (E z, e z, Φ z)⌝ ∧ I z))
    fun g' hg hl' a => ?_)
  refine exists_elim fun y => pure_elim_left fun ha => ?_
  subst ha
  exact h g' hg (fun z => (hl z).trans (hl' _)) y

/-- **Coinduction in the proof mode**: the configurations `(E x, e x, Φ x)` under `I x` satisfy
`gwp` with the guarded hypothesis `g` if they do with every guarded hypothesis `g'` that
contains `g` and themselves (`gwp_cofix_indexed`). -/
theorem gwp_coind {A : Type _} {I : A → PROP} {E : A → NSet Nm} {e : A → Expr}
    {Φ : A → Val → PROP} :
    □ (∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (E x, e x, Φ x)) -∗ ∀ x, I x -∗ gwp S d J r g' (E x) (e x) (Φ x)) ⊢
      ∀ x, I x -∗ gwp S d J r g (E x) (e x) (Φ x) := by
  suffices h : ∀ P : PROP, (P ⊢ ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP,
      □ (∀ a, g a -∗ g' a) -∗ □ (∀ x, I x -∗ g' (E x, e x, Φ x)) -∗
        ∀ x, I x -∗ gwp S d J r g' (E x) (e x) (Φ x)) →
      □ P ⊢ ∀ x, I x -∗ gwp S d J r g (E x) (e x) (Φ x) from h _ .rfl
  intro P hP
  have key := gwp_cofix_indexed (S := S) (d := d) (J := J) (r := r) (g := g)
    (I := fun x => iprop(□ P ∗ I x)) (E := E) (e := e) (Φ := Φ) fun g' hg hl x => by
      iintro ⟨#HP, HI⟩
      iapply hP $$ HP %g' [] [] %x HI
      · iintro !> %a Ha
        iapply hg a
        iexact Ha
      · iintro !> %z HI
        iapply hl z
        isplitl []
        · iexact HP
        · iexact HI
  iintro #HP %x HI
  iapply key x
  isplitl []
  · iexact HP
  · iexact HI

omit [BIAffine PROP] in
/-- Coinduction on the step, in the strong form: a family `Y` whose configurations take one step
into the guarded hypothesis `g`, into `Y`, or into `gwp` with the guarded hypothesis usable at
once is below `gwp` at the hypotheses `r` and `g`. -/
theorem gwp_coind_step {Y : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, Y a ⊢
      wpStep S d J (fun a => iprop(g a ∨ (Y a ∨ gwp S d J g g a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  gwp_cofix (l := Y) fun _ hg hl ⟨_, _, _⟩ => (h _).trans <|
    (wpStep_mono (fun ⟨_, _, _⟩ => or_elim ((hg _).trans gwp_base)
      (or_elim ((hl _).trans gwp_base) (gwp_hyp_mono hg hg))) _).trans gwp_step

omit [BIAffine PROP] in
/-- Accumulation into the guarded hypothesis: a family `Y` each of whose configurations satisfies
`gwp` with the guarded hypothesis `g` joined with `Y` satisfies `gwp` with the guarded
hypothesis `g`. A loop inside a proof by `gwp` with guarded hypothesis `g` is proved by taking
its loop head as `Y`. -/
theorem gwp_acc {Y : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, Y a ⊢ gwp S d J r (fun a => iprop(g a ∨ Y a)) a.1 a.2.1 a.2.2) :
    Y (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  gwp_cofix (l := Y) fun _ hg hl a =>
    (h a).trans (gwp_hyp_mono (fun _ => .rfl) fun a => or_elim (hg a) (hl a))

/-- A configuration whose expression takes a pure step to itself (a program that runs for ever)
satisfies `gwp` at all hypotheses, against every interface, at every mask and with every
postcondition: by accumulation (`gwp_acc`) of the configuration, which its pure step reaches in
the guarded hypothesis (`gwp_pure_step`, `gwp_base`). -/
theorem gwp_of_pure_step_self [Inhabited State] (hpure : e -ᵖ-> e) : ⊢ gwp S d J r g E e Φ := by
  have h : ∀ a, iprop(⌜a = (E, e, Φ)⌝) ⊢
      gwp S d J r (fun a => iprop(g a ∨ ⌜a = (E, e, Φ)⌝)) a.1 a.2.1 a.2.2 := by
    intro a
    iintro %ha
    subst ha
    iapply gwp_pure_step hpure
    iapply gwp_base
    iright
    ipureintro
    rfl
  exact (pure_intro rfl).trans (gwp_acc (Y := fun a => iprop(⌜a = (E, e, Φ)⌝)) h)

variable {X Y : NSet Nm × Expr × (Val → PROP) → PROP}

omit [BIAffine PROP] in
/-- A weakest precondition with a coinduction hypothesis is one at which that hypothesis is
usable at once. -/
theorem gwp_of_pwp : pwp S d J X E e Φ ⊢ gwp S d J X X E e Φ :=
  gwp_of_guard fun _ => false_elim

omit [BIAffine PROP] in
/-- Coinduction on the step, in the strong form, for `pwp` (`gwp_coind_step` at `r = ⊥`): a
family `Y` whose configurations take one step into `X`, `Y` or `pwp` is below `pwp`. -/
theorem pwp_coind
    (h : ∀ a, Y a ⊢
      wpStep S d J (fun a => iprop(X a ∨ (Y a ∨ pwp S d J X a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  gwp_coind_step fun a =>
    (h a).trans (wpStep_mono (fun _ => or_mono .rfl (or_mono .rfl gwp_of_pwp)) a)

omit [BIAffine PROP] in
/-- Coinduction at the empty hypothesis: a family that is closed under one step is below
`pwp`. -/
theorem pwp_coind_bot (h : ∀ a, X a ⊢ wpStep S d J X a) : X (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  pwp_coind fun a => (h a).trans (wpStep_mono (fun _ => or_intro_l.trans or_intro_r) a)

omit [BIAffine PROP] in
/-- Strong coinduction at the empty hypothesis: the candidate may fall back on `pwp` itself. -/
theorem pwp_coind_bot_strong
    (h : ∀ a, X a ⊢ wpStep S d J (fun a => iprop(X a ∨ pwp S d J ⊥ a.1 a.2.1 a.2.2)) a) :
    X (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  pwp_coind fun a => (h a).trans (wpStep_mono (fun _ => or_intro_r) a)

omit [BIAffine PROP] in
/-- `pwp` is monotone in its coinduction hypothesis. -/
theorem pwp_mono_hyp (h : ∀ a, X a ⊢ Y a) : pwp S d J X E e Φ ⊢ pwp S d J Y E e Φ :=
  gwp_hyp_mono (fun _ => .rfl) h

omit [BIAffine PROP] in
/-- Accumulation into the hypothesis for `pwp` (`gwp_acc` at `r = ⊥`): a family `Y` each of whose
configurations satisfies `pwp` with the hypothesis `X` joined with `Y` satisfies `pwp` with the
hypothesis `X`. -/
theorem pwp_acc
    (h : ∀ a, Y a ⊢ pwp S d J (fun a => iprop(X a ∨ Y a)) a.1 a.2.1 a.2.2) :
    Y (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  gwp_acc h

omit [BIAffine PROP] in
/-- Parameterized coinduction: if every configuration of `X` satisfies `pwp` with the
hypothesis `X`, every configuration of `X` satisfies `pwp` at the empty hypothesis. -/
theorem pwp_pcoind (h : ∀ a, X a ⊢ pwp S d J X a.1 a.2.1 a.2.2) :
    X (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  pwp_acc (Y := X) fun a => (h a).trans (pwp_mono_hyp fun _ => or_intro_r)

omit [BIAffine PROP] in
/-- The weakest precondition at the empty hypothesis is one at every hypothesis. -/
theorem pwp_of_bot : pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e Φ :=
  pwp_mono_hyp fun _ => false_elim

omit [BIAffine PROP] in
/-- `pwp` with the weakest precondition at the empty hypothesis as its hypothesis is the weakest
precondition at the empty hypothesis. -/
theorem pwp_idem :
    pwp S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_acc (Y := fun a => pwp S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) a.1 a.2.1 a.2.2)
    fun _ => pwp_mono_hyp fun _ => pwp_of_bot.trans or_intro_r

end coind

section closed

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- Total correctness gives the weakest precondition against any interface, at any hypotheses:
the total weakest precondition is closed under one step of the program (`twp_unfold`), so it is
below `pwp` at the empty hypothesis (`pwp_coind_bot`). -/
theorem twp_gwp : twp S d E e Φ ⊢ gwp S d J r g E e Φ :=
  (pwp_coind_bot (X := fun a => twp S d a.1 a.2.1 a.2.2) fun ⟨_, _, _⟩ =>
    twp_unfold.1.trans wpPre_wpStep).trans
    (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim)

end closed

/-! ## The weakest precondition with a coinduction hypothesis

`pwp S d J X` is `gwp S d J ⊥ X`, so every rule of `gwp` applies to it at `r = ⊥`. The rules
here are the forms that differ from those: a step of the program or an operation of the interface
into `X` or `pwp` (`wpPre_pwp`, `iface_pwp`, `iface_pwp_coind`); a pure step into `pwp` at the
same hypothesis or into `X` (`pwp_pure_step`, `pwp_pure_step_coind`: `gwp_pure_step` from
`gwp_of_pwp` or `gwp_base`); and bind, consequence and the wand rule from an inner weakest
precondition at the empty hypothesis to one at any hypothesis (`pwp_bind`, `pwp_mono`,
`pwp_fupd`, `pwp_wand`), for an inner expression proved by a specification at `⊥` (a plain
specification). Inside the expression the coinduction hypothesis is lost; to keep it, use the
`gwp` rule (`gwp_bind`, `gwp_mono`, `gwp_fupd`, `gwp_wand`). -/

section pwp

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e e₁ e₂ : Expr}
  {Φ Ψ : Val → PROP}

omit [BIAffine PROP] in
/-- A step of the program into `X` or `pwp` is in `pwp`. -/
theorem wpPre_pwp :
    wpPre S d (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢
      pwp S d J X E e Φ :=
  (wpPre_mono (fun ⟨_, _, _⟩ =>
    or_elim gwp_base (gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl)) _).trans wpPre_gwp

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in `X` or `pwp` is in `pwp`. -/
theorem iface_pwp :
    J (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (J.mono (fun ⟨_, _, _⟩ =>
    or_elim gwp_base (gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl)) _).trans iface_gwp

omit [BIAffine PROP] in
/-- An operation of the interface whose continuations are in the coinduction hypothesis `X` is
in `pwp`. -/
theorem iface_pwp_coind : J X (E, e, Φ) ⊢ pwp S d J X E e Φ :=
  (J.mono (fun ⟨_, _, _⟩ => gwp_base) _).trans iface_gwp

/-- A pure step into `pwp` at the same hypothesis: `gwp_pure_step`, whose reduct may use `X` at
once, from the reduct in `pwp` (`gwp_of_pwp`). -/
theorem pwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    pwp S d J X E e₂ Φ ⊢ pwp S d J X E e₁ Φ :=
  gwp_of_pwp.trans (gwp_pure_step hpure)

/-- A pure step into the coinduction hypothesis: `gwp_pure_step`, whose reduct may use `X` at
once (`gwp_base`). -/
theorem pwp_pure_step_coind [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    X (E, e₂, Φ) ⊢ pwp S d J X E e₁ Φ :=
  gwp_base.trans (gwp_pure_step hpure)

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression at the empty hypothesis with the context's weakest precondition as its postcondition
(`gwp_bind` after `pwp_of_bot`): for an expression proved by a specification at `⊥`. To keep the
hypotheses inside the expression (a recursive call closed by the coinduction hypothesis),
`gwp_bind`. -/
theorem pwp_bind (ctx : Expr → Expr) [Context ctx] :
    pwp S d J ⊥ E e (fun v => pwp S d J X E (ctx (ofVal v)) Φ) ⊢ pwp S d J X E (ctx e) Φ :=
  pwp_of_bot.trans (gwp_bind ctx)

/-- Monotonicity in the postcondition. -/
theorem pwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e Ψ :=
  pwp_of_bot.trans (gwp_mono h)

/-- A masked update in the postcondition is absorbed. -/
theorem pwp_fupd : pwp S d J ⊥ E e (fun v => fupd S d E E (Φ v)) ⊢ pwp S d J X E e Φ :=
  pwp_of_bot.trans gwp_fupd

/-- The wand rule. -/
theorem pwp_wand : pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S d J X E e Ψ :=
  (sep_mono_left pwp_of_bot).trans gwp_wand

end pwp

/-! ## Composable interfaces: the greatest fixed point

Against a composable interface the closure is weakly compatible with the step
(`wpClo_wcompatible`), so the weakest precondition at the empty hypotheses is the greatest
fixed point of the step (`pwp_eq_gfp`), and with no hypothesis usable at once it is one step
into `gwp` at the guarded hypothesis (`pwp_unfold`). -/

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty hypothesis is the least family. -/
theorem noHyp_eq_bot : (noHyp : NSet Nm × Expr × (Val → PROP) → PROP) = Lattice.bot :=
  Lattice.pi_bot_eq.symm

section composableGfp

variable [J.Composable] {X g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {v : Val} {Φ Ψ : Val → PROP}

/-- At the empty hypotheses, against a composable interface, the weakest precondition is the
greatest fixed point of the step, in the lattice of families. -/
theorem pwp_eq_lattice_gfp :
    (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) = Lattice.gfp (wpStep S d J) := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp noHyp = _
  rw [noHyp_eq_bot]
  exact Lattice.gpaco_bot wpStep_monotone wpClo_wcompatible

/-- At the empty hypotheses, against a composable interface, the weakest precondition is the
greatest fixed point of the step. -/
theorem pwp_eq_gfp : (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) = gfp (wpStep S d J) :=
  pwp_eq_lattice_gfp.trans (gfp_eq_lattice_gfp _).symm

/-- With no hypothesis usable at once, against a composable interface, the weakest
precondition is one step into `gwp` at the guarded hypothesis. -/
theorem pwp_eq_step :
    (fun a => pwp S d J X a.1 a.2.1 a.2.2) =
      wpStep S d J (fun a => gwp S d J X X a.1 a.2.1 a.2.2) := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp X = _
  rw [noHyp_eq_bot]
  exact Lattice.gpaco_bot_eq_step wpStep_monotone wpClo_wcompatible

/-- `pwp` unfolds to one step: a masked update, then a step of the program or an operation of
the interface, continuing in `gwp` with the hypothesis usable at once. -/
theorem pwp_unfold :
    pwp S d J X E e Φ ⊣⊢ wpStep S d J (fun a => gwp S d J X X a.1 a.2.1 a.2.2) (E, e, Φ) :=
  BiEntails.of_eq (congrFun pwp_eq_step (E, e, Φ))

/-- At the empty hypothesis, `pwp` unfolds to one step into itself. -/
theorem pwp_unfold_bot :
    pwp S d J ⊥ E e Φ ⊣⊢ wpStep S d J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) :=
  pwp_unfold

/-- A value satisfies `pwp` against a composable interface with no operation at a value only if
its postcondition holds after a masked update. -/
theorem pwp_value_inv [J.NotValue] : pwp S d J X E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) := by
  refine (pwp_unfold.1.trans wpStep_elim).trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_trans)
  · exact (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1
  · exact (Iface.NotValue.not_value _ _ _ _).trans false_elim

omit [BIAffine PROP] [J.Composable] in
/-- One step of the weakest precondition, folded. -/
theorem wpStep_intro {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    fupd S d E E iprop(wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ)) ⊢ wpStep S d J W (E, e, Φ) :=
  .rfl

/-- Bind with a continuation that uses the guarded hypothesis at once, for a composable
interface: the expression `e`, which is not a value, satisfies `gwp` with no hypothesis usable
at once, and every value it returns continues under the context with the guarded hypothesis
usable at once (the return is reached by a step). This is how the implementation of a call is
linked under the evaluation context of its caller (`CallSpec.pwp_link_call`). -/
theorem gwp_bind_guarded {r : NSet Nm × Expr × (Val → PROP) → PROP} (ctx : Expr → Expr)
    [hctx : Context ctx] (he : toVal e = none) :
    gwp S d J ⊥ g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  refine Entails.trans ?_ gwp_step
  iintro ⟨H, HK⟩
  icases (pwp_unfold (X := g)).1 $$ H with H
  icases wpStep_elim $$ H with H
  iapply wpStep_intro
  imod H
  imodintro
  icases H with (H | HJ)
  · ileft
    rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill he), wpPre_of_toVal_none he]
    iintro %σ HSI
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv he hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H HK]
    · iapply gwp_bind_wand ctx
      isplitl [H]
      · iexact H
      · iexact HK
    · iexact Hefs
  · iright
    have hV : ∀ a : NSet Nm × Expr × (Val → PROP),
        iprop((∃ e', ⌜a = (E, ctx e', Φ)⌝ ∗ gwp S d J g g E e' Ψ ∗
          ∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ∨ gwp S d J g g a.1 a.2.1 a.2.2) ⊢
        gwp S d J g g a.1 a.2.1 a.2.2 := by
      intro a
      refine or_elim ?_ .rfl
      iintro ⟨%e', %ha, H, HK⟩
      subst ha
      iapply gwp_bind_wand ctx
      isplitl [H]
      · iexact H
      · iexact HK
    iapply J.mono hV
    iapply iface_ctx_frame (J := J) ctx (W := fun a => gwp S d J g g a.1 a.2.1 a.2.2) (Ψ := Ψ)
      (F := iprop(∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ))
    isplitl [HJ]
    · iexact HJ
    · iexact HK

end composableGfp

section closedIface

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Against the empty interface and at the empty hypothesis, the weakest precondition is a fixed
point of the step functional of the program: it unfolds to one step (`pwp_unfold_bot`), and the
empty interface has no operation. So the laws `wpPre_fp_*` of `NoStepIndex/Core/Program/Core.lean`
hold of it; adequacy is proved from them (`NoStepIndex/Core/Program/Adequacy.lean`). -/
theorem pwp_empty_fp (a : NSet Nm × Expr × (Val → PROP)) :
    pwp S d ∅ ⊥ a.1 a.2.1 a.2.2 ⊣⊢ wpPre S d (fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) a := by
  obtain ⟨E, e, Φ⟩ := a
  exact ⟨(pwp_unfold_bot.1.trans wpStep_elim).trans
    ((fupd_mono (or_elim .rfl false_elim)).trans fupd_wpPre), wpPre_gwp_fold _⟩

/-- For an atomic expression the masks may change around it: the invariants are opened before
its step and closed after it. The step is a step of the program, so inside the weakest
precondition is against the empty interface, at the empty hypothesis, where it is a law of a
fixed point (`wpPre_fp_atomic`, `pwp_empty_fp`). (The inner weakest precondition cannot be at the
guarded hypothesis `g`: a configuration of `g` at the inner mask is not one at the outer mask.) -/
theorem gwp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (pwp S d ∅ ⊥ E₂ e (fun v => fupd S d E₂ E₁ (Φ v))) ⊢
      gwp S d J r g E₁ e Φ :=
  (wpPre_fp_atomic (W := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) pwp_empty_fp).trans <|
    (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim).trans gwp_of_empty

/-- `imod` on a mask-changing update in a `gwp` goal at an atomic expression: the goal becomes
the weakest precondition against the empty interface, at the empty hypothesis, at the inner
mask. -/
instance elimModal_fupd_gwp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (gwp S d J r g E₁ e Φ) (pwp S d ∅ ⊥ E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans
      (by haveI := h; exact gwp_atomic)

end closedIface

end NoStepIndex
