module

public import NoStepIndex.ProgramLogic.WeakestPre.Step
public import NoStepIndex.Model.Inv.Invariants

/-! # The weakest precondition

`gwp β d J r g E e Φ` is the weakest precondition under the bound `β` at the decoder `d` against
the call specification `J`, with no step index and no later: the generalized parameterized
coinduction (`Lattice.gpaco`) of one step `wpStep β d J` up to the closure `wpClo β d`. Five laws of
`gpaco` give every rule, against every call specification at all hypotheses. Coinduction
(`gwp_cofix`) plays the part of Löb induction: its hypotheses are entailments of Lean, which survive
any modality, and since `g` is usable after a step and bind is a closure, a recursive call under an
evaluation context is closed by the hypothesis once the body has taken a step. At the empty
hypotheses the weakest precondition is the greatest fixed point of the step (`pwp_eq_gfp`). See
`docs/consistent-knowledge.md` §2.4.

## Main statements
`gwp_cofix`, `gwp_bind`, `gwp_bind_guarded`, `pwp_eq_gfp`, `pwp_empty_fp`, `gwp_atomic`,
`elimAcc_gwp_atomic` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]

/-! ## The empty hypothesis -/

/-- The empty coinduction hypothesis. An `abbrev` rather than `Lattice.bot`, so that the proof mode
sees `False`. -/
abbrev noHyp : Conf B GF Expr Val → iProp B GF := fun _ => iprop(False)

theorem noHyp_eq_bot : (noHyp : Conf B GF Expr Val → iProp B GF) = Lattice.bot :=
  Lattice.pi_bot_eq.symm

/-- `⊥`, the empty coinduction hypothesis (`noHyp`). -/
scoped notation "⊥" => noHyp

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val}

/-! ## The weakest precondition -/

/-- The weakest precondition under the bound `β` at the decoder `d`, against `J`, with the
coinduction hypotheses `r`, usable at once, and `g`, usable after a step. Its `g` is that of
`Lattice.gpaco`: generalized parameterized coinduction. -/
def gwp (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (J : CallSpec B GF Expr Val)
    (r g : Conf B GF Expr Val → iProp B GF) (E : NSet Name) (e : Expr)
    (Φ : Val → iProp B GF) : iProp B GF :=
  Lattice.gpaco (wpStep β d J) (wpClo β d) r g (E, e, Φ)

/-- The weakest precondition with the coinduction hypothesis `g`, usable after a step, and none
usable at once. Its `p` is that of `Lattice.pgfp`: parameterized coinduction. -/
abbrev pwp (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (J : CallSpec B GF Expr Val)
    (g : Conf B GF Expr Val → iProp B GF) (E : NSet Name) (e : Expr)
    (Φ : Val → iProp B GF) : iProp B GF :=
  gwp β d J ⊥ g E e Φ

/-- `gwp` as a family of configurations. -/
abbrev gwpConf (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (J : CallSpec B GF Expr Val) (r g : Conf B GF Expr Val → iProp B GF) :
    Conf B GF Expr Val → iProp B GF :=
  fun a => gwp β d J r g a.1 a.2.1 a.2.2

/-- `pwp` as a family of configurations. -/
abbrev pwpConf (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (J : CallSpec B GF Expr Val) (g : Conf B GF Expr Val → iProp B GF) :
    Conf B GF Expr Val → iProp B GF :=
  gwpConf β d J ⊥ g

section gwp

variable {r g r' g' : Conf B GF Expr Val → iProp B GF} {E E₁ E₂ : NSet Name}
  {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → iProp B GF}

/-! ## The hypothesis and a step -/

theorem gwp_base : r (E, e, Φ) ⊢ gwp β d J r g E e Φ :=
  Lattice.gpaco_base (r := r) (E, e, Φ)

theorem gwp_step :
    wpStep β d J (gwpConf β d J g g) (E, e, Φ) ⊢ gwp β d J r g E e Φ :=
  Lattice.gpaco_step wpStep_monotone (E, e, Φ)

theorem wpPre_gwp :
    wpPre β d (gwpConf β d J g g) (E, e, Φ) ⊢ gwp β d J r g E e Φ :=
  wpPre_wpStep.trans gwp_step

theorem call_gwp :
    J.call (gwpConf β d J g g) (E, e, Φ) ⊢ gwp β d J r g E e Φ :=
  call_wpStep.trans gwp_step

theorem wpStep_gwp_fold (a : Conf B GF Expr Val) :
    wpStep β d J (gwpConf β d J r g) a ⊢ gwpConf β d J r g a :=
  Std.le_trans (wpStep_monotone (Lattice.gpaco_monotone wpStep_monotone Lattice.le_sup_right
    Lattice.le_sup_left)) (Lattice.gpaco_step_gen wpStep_monotone) a

theorem wpPre_gwp_fold (a : Conf B GF Expr Val) :
    wpPre β d (gwpConf β d J r g) a ⊢ gwpConf β d J r g a := by
  obtain ⟨E, e, Φ⟩ := a
  exact wpPre_wpStep.trans (wpStep_gwp_fold _)

theorem gwp_value_fupd : fupd β d E E (Φ v) ⊢ gwp β d J r g E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans wpPre_gwp

theorem gwp_value : Φ v ⊢ gwp β d J r g E (ofVal v : Expr) Φ :=
  fupd_intro.trans gwp_value_fupd

/-! ## The closure -/

theorem fupd_gwp : fupd β d E E (gwp β d J r g E e Φ) ⊢ gwp β d J r g E e Φ :=
  (fupdClo_wpClo (W := gwpConf β d J r g) (E, e, Φ)).trans <|
    Lattice.clo_gpaco_le wpClo_monotone (E, e, Φ)

theorem gwp_weaken (hE : E₁ ⊆ E₂) :
    gwp β d J r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd β d E₁ E₁ (Ψ v)) ⊢ gwp β d J r g E₂ e Ψ :=
  (weakenClo_intro (W := gwpConf β d J r g) hE).trans <|
    (weakenClo_wpClo _).trans <| Lattice.clo_gpaco_le wpClo_monotone (E₂, e, Ψ)

theorem gwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    gwp β d J r g E e Ψ ∗ (∀ v, Ψ v -∗ gwp β d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ :=
  (bindClo_intro (W := gwpConf β d J r g) ctx).trans <|
    (bindClo_wpClo (β := β) (d := d) _).trans <| Lattice.clo_gpaco_le wpClo_monotone (E, ctx e, Φ)

theorem gwp_bind (ctx : Expr → Expr) [Context ctx] :
    gwp β d J r g E e (fun v => gwp β d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ := by
  iintro H
  iapply gwp_bind_wand ctx
  iframe H
  iintro %v H
  iexact H

theorem gwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : gwp β d J r g E e Φ ⊢ gwp β d J r g E e Ψ := by
  iintro H
  iapply gwp_weaken subset_refl
  iframe H
  iintro %v Hv
  imodintro
  iapply h $$ Hv

theorem gwp_mask_mono (hE : E₁ ⊆ E₂) : gwp β d J r g E₁ e Φ ⊢ gwp β d J r g E₂ e Φ := by
  iintro H
  iapply gwp_weaken hE
  iframe H
  iintro %v Hv
  imodintro
  iexact Hv

theorem gwp_fupd : gwp β d J r g E e (fun v => fupd β d E E (Φ v)) ⊢ gwp β d J r g E e Φ := by
  iintro H
  iapply gwp_weaken subset_refl
  iframe H
  iintro %v Hv
  iexact Hv

theorem gwp_wand : gwp β d J r g E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ gwp β d J r g E e Ψ := by
  iintro ⟨H, HK⟩
  iapply gwp_weaken subset_refl
  iframe H
  iintro %v Hv
  imodintro
  iapply HK $$ Hv

/-- `imod` on a masked update with an unchanged mask in a `gwp` goal at that mask. -/
instance (priority := high) elimModal_fupd_gwp (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false (fupd β d E E P) P (gwp β d J r g E e Φ)
      (gwp β d J r g E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `imod` on a basic update in a `gwp` goal. -/
instance elimModal_bupd_gwp (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false iprop(|==> P) P (gwp β d J r g E e Φ) (gwp β d J r g E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-- `ihave` and `ispecialize` with a `>` pattern in a `gwp` goal. -/
instance addModal_fupd_gwp (P : iProp B GF) :
    AddModal (fupd β d E E P) P (gwp β d J r g E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-! ## Monotonicity -/

theorem gwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    gwp β d J r g E e Φ ⊢ gwp β d J r' g' E e Φ :=
  Lattice.gpaco_monotone wpStep_monotone hr hg (E, e, Φ)

theorem gwp_mono_callSpec {J' : CallSpec B GF Expr Val} (h : J ≤ J') :
    gwp β d J r g E e Φ ⊢ gwp β d J' r g E e Φ :=
  Lattice.gpaco_mono (F := wpStep β d J)
    (fun _ ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (CallSpec.call_le h _))) (E, e, Φ)

theorem gwp_of_empty : gwp β d ∅ r g E e Φ ⊢ gwp β d J r g E e Φ :=
  gwp_mono_callSpec (CallSpec.empty_le J)

/-! ## Coinduction -/

theorem gwp_cofix {l : Conf B GF Expr Val → iProp B GF}
    (h : ∀ g' : Conf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) →
      ∀ a, l a ⊢ gwpConf β d J r g' a) :
    l (E, e, Φ) ⊢ gwp β d J r g E e Φ :=
  Lattice.gpaco_cofix wpStep_monotone wpClo_monotone h (E, e, Φ)

theorem gwp_cofix_map {α : Type _} {P : α → iProp B GF} {E : α → NSet Name} {e : α → Expr}
    {Φ : α → Val → iProp B GF}
    (h : ∀ g' : Conf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) →
      (∀ i, P i ⊢ g' (E i, e i, Φ i)) → ∀ i, P i ⊢ gwp β d J r g' (E i) (e i) (Φ i))
    (i : α) : P i ⊢ gwp β d J r g (E i) (e i) (Φ i) :=
  Lattice.gpaco_cofix_map wpStep_monotone wpClo_monotone (fun i => (E i, e i, Φ i)) h i

theorem gwp_acc {l : Conf B GF Expr Val → iProp B GF}
    (h : ∀ a, l a ⊢ gwpConf β d J r (fun a => iprop(g a ∨ l a)) a) :
    l (E, e, Φ) ⊢ gwp β d J r g E e Φ :=
  gwp_cofix (l := l) fun _ hg hl a =>
    (h a).trans (gwp_hyp_mono (fun _ => .rfl) fun a => or_elim (hg a) (hl a))

/-! ## Pure steps -/

theorem gwp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd β d E E (gwp β d J g g E e₂ Φ) ⊢ gwp β d J r g E e₁ Φ :=
  (wpPre_lift_pure_det_step hsafe hdet).trans wpPre_gwp

theorem gwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    gwp β d J g g E e₂ Φ ⊢ gwp β d J r g E e₁ Φ :=
  fupd_intro.trans <| gwp_lift_pure_det_step
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

theorem gwp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n + 1] e₂) :
    gwp β d J g g E e₂ Φ ⊢ gwp β d J r g E e₁ Φ := by
  induction n generalizing e₂ with
  | zero =>
    cases hpure with
    | tail e' first last =>
      cases first
      exact gwp_pure_step last
  | succ n ih =>
    cases hpure with
    | tail e' first last => exact (gwp_pure_step (r := g) last).trans (ih first)

theorem gwp_of_pure_step_self [Inhabited State] (hpure : e -ᵖ-> e) : ⊢ gwp β d J r g E e Φ := by
  have h : ∀ a, iprop(⌜a = (E, e, Φ)⌝) ⊢
      gwpConf β d J r (fun a => iprop(g a ∨ ⌜a = (E, e, Φ)⌝)) a := by
    intro a
    iintro %ha
    subst ha
    iapply gwp_pure_step hpure
    iapply gwp_base
    iright
    ipureintro
    rfl
  exact (pure_intro rfl).trans (gwp_acc (l := fun a => iprop(⌜a = (E, e, Φ)⌝)) h)

end gwp

/-! ## The weakest precondition with a coinduction hypothesis

Every rule of `gwp` applies to `pwp`, at `r = ⊥`. -/

section pwp

variable {l r g : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr}
  {Φ Ψ : Val → iProp B GF}

theorem gwp_of_pwp : pwp β d J g E e Φ ⊢ gwp β d J r g E e Φ :=
  gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl

theorem gwp_of_pwp_bot : pwp β d J ⊥ E e Φ ⊢ gwp β d J r g E e Φ :=
  gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim

theorem pwp_pcoind (h : ∀ a, l a ⊢ pwpConf β d J l a) :
    l (E, e, Φ) ⊢ pwp β d J ⊥ E e Φ :=
  gwp_acc (l := l) fun a => (h a).trans (gwp_hyp_mono (fun _ => .rfl) fun _ => or_intro_r)

theorem pwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : pwp β d J ⊥ E e Φ ⊢ pwp β d J g E e Ψ :=
  gwp_of_pwp_bot.trans (gwp_mono h)

theorem pwp_wand : pwp β d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp β d J g E e Ψ :=
  (sep_mono_left gwp_of_pwp_bot).trans gwp_wand

end pwp

/-! ## The greatest fixed point -/

section gfp

variable {r g : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr} {v : Val}
  {Φ Ψ : Val → iProp B GF}

theorem pwp_bot_eq_gpaco :
    pwpConf β d J ⊥ =
      Lattice.gpaco (wpStep β d J) (wpClo β d) Lattice.bot Lattice.bot := by
  change Lattice.gpaco (wpStep β d J) (wpClo β d) noHyp noHyp = _
  rw [noHyp_eq_bot]

theorem pwp_eq_gfp : pwpConf β d J ⊥ = Lattice.gfp (wpStep β d J) :=
  pwp_bot_eq_gpaco.trans (Lattice.gpaco_bot wpStep_monotone wpClo_wcompatible)

theorem pwp_unfold :
    pwp β d J g E e Φ ⊣⊢ wpStep β d J (gwpConf β d J g g) (E, e, Φ) := by
  have h := Lattice.gpaco_bot_eq_step (g := g) wpStep_monotone
    (wpClo_wcompatible (β := β) (d := d) (J := J))
  rw [← noHyp_eq_bot] at h
  exact BiEntails.of_eq (congrFun h (E, e, Φ))

theorem pwp_value_inv : pwp β d J g E (ofVal v : Expr) Φ ⊢ fupd β d E E (Φ v) := by
  refine (pwp_unfold.1.trans wpStep_elim).trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_trans)
  · exact (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1
  · exact CallSpec.call_not_value.trans false_elim

/-- Bind with a guarded continuation: `e` is not a value, so it takes a step first and its
continuation may use the guarded hypothesis `g` at once. -/
theorem gwp_bind_guarded (ctx : Expr → Expr) [Context ctx] (he : toVal e = none) :
    gwp β d J ⊥ g E e Ψ ∗ (∀ v, Ψ v -∗ gwp β d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ := by
  -- The step of `e` continues in `gwp` at `(g, g)`, where bind (`gwp_bind_wand`) holds.
  have hW : ∀ e₂, iprop(gwp β d J g g E e₂ Ψ ∗ ∀ v, Ψ v -∗ gwp β d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J g g E (ctx e₂) Φ := fun _ => gwp_bind_wand ctx
  refine Entails.trans ?_ gwp_step
  iintro ⟨H, HK⟩
  icases (pwp_unfold (g := g)).1 $$ H with H
  icases wpStep_elim $$ H with H
  rw [wpStep_eq]
  imod H
  imodintro
  icases H with (H | H)
  · ileft
    iapply wpPre_bind ctx (W := gwpConf β d J g g)
      (W' := gwpConf β d J g g) (fun _ _ _ => .rfl) he
      subset_refl hW fun _ _ => .rfl
    iframe H HK
  · iright
    iapply J.call_bind ctx (W := gwpConf β d J g g)
      (W' := gwpConf β d J g g) subset_refl hW fun _ => .rfl
    iframe H HK

end gfp

section emptyCallSpec

variable {r g : Conf B GF Expr Val → iProp B GF} {E E₁ E₂ : NSet Name} {e : Expr}
  {Φ : Val → iProp B GF}

theorem pwp_empty_fp (a : Conf B GF Expr Val) :
    pwpConf β d ∅ ⊥ a ⊣⊢ wpPre β d (pwpConf β d ∅ ⊥) a := by
  obtain ⟨E, e, Φ⟩ := a
  exact ⟨(pwp_unfold.1.trans wpStep_elim).trans
    ((fupd_mono (or_elim .rfl ((CallSpec.call_empty _).trans false_elim))).trans fupd_wpPre),
    wpPre_gwp_fold _⟩

/-- The inner weakest precondition is against `∅` at the empty hypothesis, not at `g`: a
configuration of `g` at the inner mask is not one at the outer mask. -/
theorem gwp_atomic [hatomic : Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ (pwp β d ∅ ⊥ E₂ e (fun v => fupd β d E₂ E₁ (Φ v))) ⊢
      gwp β d J r g E₁ e Φ :=
  (wpPre_fp_atomic (W := pwpConf β d ∅ ⊥) pwp_empty_fp).trans <|
    gwp_of_pwp_bot.trans gwp_of_empty

/-- `imod` on a mask-changing update in a `gwp` goal at an atomic expression. -/
instance elimModal_fupd_gwp_atomic (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd β d E₁ E₂ P) P
      (gwp β d J r g E₁ e Φ) (pwp β d ∅ ⊥ E₂ e fun v => fupd β d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans
      (gwp_atomic (hatomic := h))

/-- `iinv` in a `gwp` goal at an atomic expression, as Iris-Lean's atomic instance of `ElimAcc`.
Of low priority, so that at an accessor with one mask `elimAcc_gwp_nonatomic` is tried first. -/
instance (priority := low) elimAcc_gwp_atomic {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc (Atomic (State := State) .WeaklyAtomic e) (fupd β d E₁ E₂) (fupd β d E₂ E₁) α β' mγ
      (gwp β d J r g E₁ e Φ)
      (fun x => pwp β d ∅ ⊥ E₂ e fun v => fupd β d E₂ E₂ iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc h := elimAcc_of_wp (pwp β d ∅ ⊥ E₂ e) (gwp_atomic (hatomic := h)) fun _ _ => pwp_wand

/-- `iinv` in a `gwp` goal at any expression, with an accessor whose two masks are the goal's
(Iris-Lean's `elimAcc_wp_nonatomic`): the goal keeps its call specification and hypotheses. -/
instance elimAcc_gwp_nonatomic {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc True (fupd β d E E) (fupd β d E E) α β' mγ (gwp β d J r g E e Φ)
      (fun x => gwp β d J r g E e fun v => fupd β d E E iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc _ := elimAcc_of_wp (gwp β d J r g E e) ((fupd_mono gwp_fupd).trans fupd_gwp)
    fun _ _ => gwp_wand

end emptyCallSpec

end NoStepIndex

end
