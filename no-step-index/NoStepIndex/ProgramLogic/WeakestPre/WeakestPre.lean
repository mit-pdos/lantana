import NoStepIndex.ProgramLogic.WeakestPre.Step

/-! # The weakest precondition

`gwp S d J r g E e Φ` is the weakest precondition over the invariant domain `S` at the decoder `d`,
against the call specification `J`, with the coinduction hypotheses `r`, usable at once, and `g`,
usable after a step: generalized parameterized coinduction (`Lattice.gpaco`,
`ProgramLogic/Coinduction/GPaco.lean`) of one step `wpStep S d J` up to the closure `wpClo S d`
(`ProgramLogic/WeakestPre/Step.lean`), with no step index and no later. `pwp S d J g` is
`gwp S d J ⊥ g`, with the empty hypothesis `⊥` usable at once. A step is a step of the program or a
call of `J`; the empty call specification `∅` has no call, and a program verified against it is
closed.

Five laws of `gpaco` give every rule against every call specification at all hypotheses: the
hypothesis usable at once, a step, the closure (bind, consequence, masked updates), monotonicity in
the hypotheses, and coinduction. Coinduction plays the role of Löb induction: its hypotheses are
Lean-level entailments, which survive any modality, and since after a step `g` is usable at once and
bind is a closure, a recursive call under an evaluation context is closed by the hypothesis once the
body has taken a step. At the empty hypotheses the weakest precondition is the greatest fixed point
of the step, and against `∅` a fixed point of the step functional of the program, from which
adequacy and the rule of atomic expressions follow. See `docs/consistent-knowledge.md` §2.4.

## Main statements

`gwp_cofix`, `gwp_bind`, `pwp_eq_gfp`, `gwp_bind_guarded`, `pwp_empty_fp`, `gwp_atomic` -/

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

/-- `⊥`, the empty coinduction hypothesis (`noHyp`). -/
scoped notation "⊥" => noHyp

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val}

/-! ## The weakest precondition -/

/-- The weakest precondition over the domain `S` at the decoder `d`, against `J`, with the
coinduction hypotheses `r`, usable at once, and `g`, usable after a step. Its `g` is that of
`Lattice.gpaco`: generalized parameterized coinduction. -/
def gwp (S : NSet Nm) (d : K → PROP) (J : CallSpec PROP Nm Expr Val)
    (r g : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  Lattice.gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)

/-- The weakest precondition with the coinduction hypothesis `g`, usable after a step, and none
usable at once. Its `p` is that of `Lattice.pgfp`: parameterized coinduction. -/
abbrev pwp (S : NSet Nm) (d : K → PROP) (J : CallSpec PROP Nm Expr Val)
    (g : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gwp S d J ⊥ g E e Φ

section gwp

variable {r g r' g' : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm}
  {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → PROP}

/-! ## The hypothesis and a step -/

theorem gwp_base : r (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.gpaco_base (r := r) (E, e, Φ)

theorem gwp_step :
    wpStep S d J (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.gpaco_step wpStep_monotone (E, e, Φ)

theorem wpPre_gwp :
    wpPre S d (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  wpPre_wpStep.trans gwp_step

theorem call_gwp :
    J.call (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  call_wpStep.trans gwp_step

/-- `gwp` is a pre-fixed point of the step: the hypothesis of the rules `wpPre_fold_*`
(`ProgramLogic/WeakestPre/Core.lean`). -/
theorem wpStep_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 :=
  Lattice.le_trans (wpStep_monotone (Lattice.gpaco_monotone wpStep_monotone Lattice.le_sup_right
    Lattice.le_sup_left)) (Lattice.gpaco_step_gen wpStep_monotone) a

theorem wpPre_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  exact wpPre_wpStep.trans (wpStep_gwp_fold _)

theorem gwp_value_fupd : fupd S d E E (Φ v) ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans wpPre_gwp

theorem gwp_value : Φ v ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  fupd_intro.trans gwp_value_fupd

/-! ## The closure -/

theorem fupd_gwp : fupd S d E E (gwp S d J r g E e Φ) ⊢ gwp S d J r g E e Φ :=
  (fupdClo_wpClo (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) (E, e, Φ)).trans <|
    Lattice.clo_gpaco_le wpClo_monotone (E, e, Φ)

/-- Weakening at a smaller mask: the mask grows, and the postcondition is weakened through a masked
update at the smaller mask. -/
theorem gwp_weaken (hE : NSet.Subset E₁ E₂) :
    gwp S d J r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₁ E₁ (Ψ v)) ⊢ gwp S d J r g E₂ e Ψ :=
  (weakenClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) hE).trans <|
    (weakenClo_wpClo _).trans <| Lattice.clo_gpaco_le wpClo_monotone (E₂, e, Ψ)

theorem gwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ :=
  (bindClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) ctx).trans <|
    (bindClo_wpClo (S := S) (d := d) _).trans <| Lattice.clo_gpaco_le wpClo_monotone (E, ctx e, Φ)

/-- Bind. The continuation is at the hypotheses of the conclusion; to use the guarded hypothesis
there, `gwp_bind_guarded`. -/
theorem gwp_bind (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e (fun v => gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  iintro H
  iapply gwp_bind_wand ctx
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

theorem gwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : gwp S d J r g E e Φ ⊢ gwp S d J r g E e Ψ := by
  iintro H
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply h
    iexact Hv

theorem gwp_mask_mono (hE : NSet.Subset E₁ E₂) : gwp S d J r g E₁ e Φ ⊢ gwp S d J r g E₂ e Φ := by
  iintro H
  iapply gwp_weaken hE
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iexact Hv

theorem gwp_fupd : gwp S d J r g E e (fun v => fupd S d E E (Φ v)) ⊢ gwp S d J r g E e Φ := by
  iintro H
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iexact Hv

theorem gwp_wand : gwp S d J r g E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ gwp S d J r g E e Ψ := by
  iintro ⟨H, HK⟩
  iapply gwp_weaken (NSet.Subset.refl E)
  isplitl [H]
  · iexact H
  · iintro %v Hv
    imodintro
    iapply HK
    iexact Hv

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

/-- `ihave` and `ispecialize` with a `>` pattern in a `gwp` goal. -/
instance addModal_fupd_gwp (P : PROP) : AddModal (fupd S d E E P) P (gwp S d J r g E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_gwp

/-! ## Monotonicity -/

theorem gwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    gwp S d J r g E e Φ ⊢ gwp S d J r' g' E e Φ :=
  Lattice.gpaco_monotone wpStep_monotone hr hg (E, e, Φ)

/-- A larger call specification, one whose calls include those of `J`, gives a weaker
precondition. -/
theorem gwp_mono_callSpec {J' : CallSpec PROP Nm Expr Val} (h : J ≤ J') :
    gwp S d J r g E e Φ ⊢ gwp S d J' r g E e Φ :=
  Lattice.gpaco_mono (F := wpStep S d J)
    (fun _ ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (CallSpec.call_le h _))) (E, e, Φ)

theorem gwp_of_empty : gwp S d ∅ r g E e Φ ⊢ gwp S d J r g E e Φ :=
  gwp_mono_callSpec (CallSpec.empty_le J)

/-! ## Coinduction -/

/-- Coinduction: a family `l` satisfies `gwp` at the guarded hypothesis `g` if it does at every
guarded hypothesis that contains `g` and `l`. -/
theorem gwp_cofix {l : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) →
      ∀ a, l a ⊢ gwp S d J r g' a.1 a.2.1 a.2.2) :
    l (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.gpaco_cofix wpStep_monotone wpClo_monotone h (E, e, Φ)

theorem gwp_cofix_indexed {α : Type _} {P : α → PROP} {E : α → NSet Nm} {e : α → Expr}
    {Φ : α → Val → PROP}
    (h : ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, (∀ a, g a ⊢ g' a) →
      (∀ i, P i ⊢ g' (E i, e i, Φ i)) → ∀ i, P i ⊢ gwp S d J r g' (E i) (e i) (Φ i))
    (i : α) : P i ⊢ gwp S d J r g (E i) (e i) (Φ i) := by
  have hl : ∀ i, P i ⊢ iprop(∃ j, ⌜((E i, e i, Φ i) : NSet Nm × Expr × (Val → PROP)) =
      (E j, e j, Φ j)⌝ ∧ P j) := fun i =>
    (and_intro (pure_intro rfl) .rfl).trans (exists_intro (Ψ := fun j =>
      iprop(⌜((E i, e i, Φ i) : NSet Nm × Expr × (Val → PROP)) = (E j, e j, Φ j)⌝ ∧ P j)) i)
  refine (hl i).trans (gwp_cofix (l := fun a => iprop(∃ j, ⌜a = (E j, e j, Φ j)⌝ ∧ P j))
    fun g' hg hl' a => ?_)
  refine exists_elim fun j => pure_elim_left fun ha => ?_
  subst ha
  exact h g' hg (fun i => (hl i).trans (hl' _)) j

/-- Accumulation into the guarded hypothesis; a loop inside a proof takes its loop head as `l`. -/
theorem gwp_acc {l : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, l a ⊢ gwp S d J r (fun a => iprop(g a ∨ l a)) a.1 a.2.1 a.2.2) :
    l (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  gwp_cofix (l := l) fun _ hg hl a =>
    (h a).trans (gwp_hyp_mono (fun _ => .rfl) fun a => or_elim (hg a) (hl a))

/-! ## Pure steps -/

variable [BIAffine PROP]

theorem gwp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (gwp S d J g g E e₂ Φ) ⊢ gwp S d J r g E e₁ Φ :=
  (wpPre_lift_pure_det_step hsafe hdet).trans wpPre_gwp

theorem gwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ :=
  fupd_intro.trans <| gwp_lift_pure_det_step
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

theorem gwp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n + 1] e₂) :
    gwp S d J g g E e₂ Φ ⊢ gwp S d J r g E e₁ Φ := by
  induction n generalizing e₂ with
  | zero =>
    cases hpure with
    | tail e' first last =>
      cases first
      exact gwp_pure_step last
  | succ n ih =>
    cases hpure with
    | tail e' first last => exact (gwp_pure_step (r := g) last).trans (ih first)

/-- A configuration whose expression takes a pure step to itself, a program that runs for ever,
satisfies `gwp` at all hypotheses, against every call specification, mask and postcondition. -/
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
  exact (pure_intro rfl).trans (gwp_acc (l := fun a => iprop(⌜a = (E, e, Φ)⌝)) h)

end gwp

/-! ## The weakest precondition with a coinduction hypothesis

Every rule of `gwp` applies to `pwp` at `r = ⊥`. `pwp_mono` and `pwp_wand` start at the empty
hypothesis and end at any; `gwp_mono` and `gwp_wand` keep the hypotheses. -/

section pwp

variable {l r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr}
  {Φ Ψ : Val → PROP}

theorem gwp_of_pwp : pwp S d J g E e Φ ⊢ gwp S d J r g E e Φ :=
  gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl

theorem gwp_of_pwp_bot : pwp S d J ⊥ E e Φ ⊢ gwp S d J r g E e Φ :=
  gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim

/-- Parameterized coinduction: if every configuration of `l` satisfies `pwp` with the hypothesis
`l`, it satisfies `pwp` at the empty hypothesis. -/
theorem pwp_pcoind (h : ∀ a, l a ⊢ pwp S d J l a.1 a.2.1 a.2.2) :
    l (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  gwp_acc (l := l) fun a => (h a).trans (gwp_hyp_mono (fun _ => .rfl) fun _ => or_intro_r)

theorem pwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : pwp S d J ⊥ E e Φ ⊢ pwp S d J g E e Ψ :=
  gwp_of_pwp_bot.trans (gwp_mono h)

theorem pwp_wand : pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S d J g E e Ψ :=
  (sep_mono_left gwp_of_pwp_bot).trans gwp_wand

end pwp

/-! ## The greatest fixed point -/

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
theorem noHyp_eq_bot : (noHyp : NSet Nm × Expr × (Val → PROP) → PROP) = Lattice.bot :=
  Lattice.pi_bot_eq.symm

section gfp

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ Ψ : Val → PROP}

theorem pwp_bot_eq_gpaco :
    (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) =
      Lattice.gpaco (wpStep S d J) (wpClo S d) Lattice.bot Lattice.bot := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp noHyp = _
  rw [noHyp_eq_bot]

variable [BIAffine PROP]

/-- At the empty hypotheses the weakest precondition is the greatest fixed point of the step. -/
theorem pwp_eq_gfp : (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) = Lattice.gfp (wpStep S d J) :=
  pwp_bot_eq_gpaco.trans (Lattice.gpaco_bot wpStep_monotone wpClo_wcompatible)

/-- With no hypothesis usable at once, `pwp` is one step into `gwp` with the hypothesis usable at
once. -/
theorem pwp_unfold :
    pwp S d J g E e Φ ⊣⊢ wpStep S d J (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) := by
  have h := Lattice.gpaco_bot_eq_step (g := g) wpStep_monotone
    (wpClo_wcompatible (S := S) (d := d) (J := J))
  rw [← noHyp_eq_bot] at h
  exact BiEntails.of_eq (congrFun h (E, e, Φ))

theorem pwp_value_inv : pwp S d J g E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) := by
  refine (pwp_unfold.1.trans wpStep_elim).trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_trans)
  · exact (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1
  · exact CallSpec.call_not_value.trans false_elim

/-- Bind with a guarded continuation: an expression that is not a value takes a step first
(`pwp_unfold`), so its continuation may use the guarded hypothesis `g` at once. For a coinduction
that reaches its back edge right after the expression returns. -/
theorem gwp_bind_guarded (ctx : Expr → Expr) [Context ctx] (he : toVal e = none) :
    gwp S d J ⊥ g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  -- The step of `e` continues in `gwp` at `(g, g)`, where bind (`gwp_bind_wand`) holds.
  have hW : ∀ e₂, iprop(gwp S d J g g E e₂ Ψ ∗ ∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J g g E (ctx e₂) Φ := fun _ => gwp_bind_wand ctx
  refine Entails.trans ?_ gwp_step
  iintro ⟨H, HK⟩
  icases (pwp_unfold (g := g)).1 $$ H with H
  icases wpStep_elim $$ H with H
  rw [wpStep_eq]
  imod H
  imodintro
  icases H with (H | H)
  · ileft
    iapply wpPre_bind ctx (W := fun a => gwp S d J g g a.1 a.2.1 a.2.2)
      (W' := fun a => gwp S d J g g a.1 a.2.1 a.2.2) (fun _ _ _ => .rfl) he
      (NSet.Subset.refl E) hW fun _ _ => .rfl
    isplitl [H]
    · iexact H
    · iexact HK
  · iright
    iapply J.call_bind ctx (W := fun a => gwp S d J g g a.1 a.2.1 a.2.2)
      (W' := fun a => gwp S d J g g a.1 a.2.1 a.2.2) (NSet.Subset.refl E) hW fun _ => .rfl
    isplitl [H]
    · iexact H
    · iexact HK

end gfp

section emptyCallSpec

variable [BIAffine PROP] {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E₁ E₂ : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Against the empty call specification at the empty hypothesis, the weakest precondition is a
fixed point of the step functional of the program, so the rules `wpPre_fp_*` hold of it. -/
theorem pwp_empty_fp (a : NSet Nm × Expr × (Val → PROP)) :
    pwp S d ∅ ⊥ a.1 a.2.1 a.2.2 ⊣⊢ wpPre S d (fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) a := by
  obtain ⟨E, e, Φ⟩ := a
  exact ⟨(pwp_unfold.1.trans wpStep_elim).trans
    ((fupd_mono (or_elim .rfl ((CallSpec.call_empty _).trans false_elim))).trans fupd_wpPre),
    wpPre_gwp_fold _⟩

/-- For an atomic expression the masks may change around it. The inner weakest precondition is
against the empty call specification at the empty hypothesis, not at `g`: a configuration of `g` at
the inner mask is not one at the outer mask. -/
theorem gwp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (pwp S d ∅ ⊥ E₂ e (fun v => fupd S d E₂ E₁ (Φ v))) ⊢
      gwp S d J r g E₁ e Φ :=
  (wpPre_fp_atomic (W := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) pwp_empty_fp).trans <|
    gwp_of_pwp_bot.trans gwp_of_empty

/-- `imod` on a mask-changing update in a `gwp` goal at an atomic expression; the goal becomes the
weakest precondition against `∅` at the empty hypothesis at the inner mask. -/
instance elimModal_fupd_gwp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (gwp S d J r g E₁ e Φ) (pwp S d ∅ ⊥ E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans
      (by haveI := h; exact gwp_atomic)

end emptyCallSpec

end NoStepIndex
