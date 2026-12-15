import NoStepIndex.ProgramLogic.Judgment.Closure

/-! # The weakest precondition

`gwp S d J r g E e Φ` is the weakest precondition over the invariant domain `S` at the decoder
`d`, against the interface `J`, with the coinduction hypotheses `r`, usable at once, and `g`,
usable after a step, at the mask `E`, of the expression `e` with the postcondition `Φ`. It is
generalized parameterized coinduction (`Lattice.gpaco`, `ProgramLogic/Coinduction/GPaco.lean`)
of one step `wpStep S d J` up to the closure `wpClo S d` (`ProgramLogic/Judgment/Closure.lean`),
with no step index and no later. `pwp S d J X = gwp S d J ⊥ X`, and a plain specification is at
the empty hypothesis `⊥` (`noHyp`): `pwp S d J ⊥ E e Φ`.

**Interfaces.** The interface `J` is a call specification (`CallSpec`,
`ProgramLogic/Judgment/CallSpec.lean`): it specifies the operations that a program uses without
implementing them (for the clients of a task queue, `put`). The empty call specification `∅` has
no call: a program verified against it is closed. A step `wpStep S d J` is, after a masked update,
a step of the program (`wpPre S d`, `ProgramLogic/Judgment/Core.lean`) or a call of `J`
(`CallSpec.call`): a call in an evaluation context whose precondition holds, which continues at
the returned value in that context. Since the specification may mention the weakest precondition
itself, it may hand a weakest precondition over to the component (a task for a queue), which may
use the same operation again; over the names below `b` it still fits at `b` (`fits_pwp_of`,
`ProgramLogic/Ranks/WeakestPre.lean`), so it can be stored in an invariant that the
implementation of the operation opens.

**The rules.** Five laws of `gpaco` give every rule that holds against every interface and at
all hypotheses:
* the hypothesis usable at once (`Lattice.gpaco_base`): `gwp_base`;
* a step, after which the guarded hypothesis is usable at once (`Lattice.gpaco_step`):
  `gwp_step`, a step of the program (`wpPre_gwp`, `gwp_lift_pure_det_step`, `gwp_pure_step`,
  `gwp_pure_steps`), a call of the interface (`call_gwp`) and a value (`gwp_value`,
  `gwp_value_fupd`); so `gwp` is a pre-fixed point of the step functional of the program
  (`wpPre_gwp_fold`), and the laws `wpPre_fp_fold_*` of `ProgramLogic/Judgment/Core.lean` hold
  of it;
* the closure (`Lattice.clo_gpaco_le`): masked updates (`fupd_gwp`), bind (`gwp_bind`,
  `gwp_bind_wand`) and consequence (`gwp_weaken`, `gwp_mono`, `gwp_mask_mono`, `gwp_fupd`,
  `gwp_wand`);
* monotonicity in the hypotheses and in the interface (`gwp_hyp_mono`, `gwp_mono_iface`,
  `gwp_of_empty`);
* coinduction (`Lattice.gpaco_cofix`): a candidate is added to the guarded hypothesis while it is
  proved (`gwp_cofix`, `gwp_cofix_indexed`), with a Lean-level hypothesis that survives any
  modality, and inside a proof a loop head (`gwp_acc`). This is the role of Löb induction: after
  a step `g` is usable at once and bind is a closure at all hypotheses, so a recursive call is
  closed by the hypothesis under an evaluation context too, once the body has taken its first
  step (`gwp_bind`; in HeapLang, `gwp_rec_reshape`, `gwp_bind_reshape`).

**The greatest fixed point.** The closure is weakly compatible with the step
(`wpClo_wcompatible`), so at the empty hypotheses the weakest precondition is the greatest fixed
point of the step (`pwp_eq_gfp`), with no hypothesis usable at once it unfolds to one step
(`pwp_unfold`), so the continuation of an expression that is not a value may use the guarded
hypothesis at once (`gwp_bind_guarded`), and a value has its postcondition (`pwp_value_inv`).
Against the empty interface at the empty hypothesis it is a fixed point of the step functional of
the program alone (`pwp_empty_fp`), so the laws `wpPre_fp_*` hold of it: adequacy is proved from
them (`ProgramLogic/Judgment/Adequacy.lean`), and so is the rule of atomic expressions
(`gwp_atomic`). The rule of a call is `CallSpec.gwp_call_le` (`ProgramLogic/Judgment/Call.lean`).

**`pwp`.** Its own rules: a coinduction hypothesis becomes usable at once (`gwp_of_pwp`), a
weakest precondition at the empty hypothesis is one at every hypothesis (`pwp_of_bot`, with
consequence `pwp_mono`, `pwp_wand`), and parameterized coinduction (`pwp_pcoind`).

Joint monotonicity in the domain, the decoder, the interface and the hypotheses, and the move to
every larger world, are in `ProgramLogic/Judgment/World.lean` (`gwp_mono_world`, `pwp_weaken`).
A total weakest precondition is one against every interface at all hypotheses (`twp_gwp`,
`ProgramLogic/Judgment/TotalJudgment.lean`). -/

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

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val}

/-! ## The weakest precondition -/

/-- The weakest precondition over the domain `S` at the decoder `d`, against the interface `J`,
with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step: generalized
parameterized coinduction (`Lattice.gpaco`) of the step `wpStep S d J` up to the closure
`wpClo S d`. -/
def gwp (S : NSet Nm) (d : K → PROP) (J : CallSpec PROP Nm Expr Val)
    (r g : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  Lattice.gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)

/-- The weakest precondition with the coinduction hypothesis `X`, usable after a step: `gwp` with
no hypothesis usable at once. At the empty hypothesis `⊥` it is the plain weakest
precondition. -/
abbrev pwp (S : NSet Nm) (d : K → PROP) (J : CallSpec PROP Nm Expr Val)
    (X : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) :
    PROP :=
  gwp S d J ⊥ X E e Φ

section gwp

variable {r g r' g' : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm}
  {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → PROP}

/-! ## The hypothesis and a step -/

omit [BIAffine PROP] in
/-- The hypothesis usable at once. -/
theorem gwp_base : r (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.gpaco_base (r := r) (E, e, Φ)

omit [BIAffine PROP] in
/-- One step, after which the guarded hypothesis is usable at once. -/
theorem gwp_step :
    wpStep S d J (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.gpaco_step wpStep_monotone (E, e, Φ)

omit [BIAffine PROP] in
/-- A step of the program, after which the guarded hypothesis is usable at once. -/
theorem wpPre_gwp :
    wpPre S d (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  wpPre_wpStep.trans gwp_step

omit [BIAffine PROP] in
/-- A call of the interface, whose continuation may use the guarded hypothesis at once. -/
theorem call_gwp :
    J.call (fun a => gwp S d J g g a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  call_wpStep.trans gwp_step

omit [BIAffine PROP] in
/-- `gwp` is a pre-fixed point of the step: the hypothesis of the laws `wpPre_fp_*` of
`ProgramLogic/Judgment/Core.lean`. -/
theorem wpStep_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 :=
  Lattice.le_trans (wpStep_monotone (Lattice.gpaco_monotone wpStep_monotone Lattice.le_sup_right
    Lattice.le_sup_left)) (Lattice.gpaco_step_gen wpStep_monotone) a

omit [BIAffine PROP] in
/-- `gwp` is a pre-fixed point of the step functional of the program. -/
theorem wpPre_gwp_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d (fun a => gwp S d J r g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  exact wpPre_wpStep.trans (wpStep_gwp_fold _)

omit [BIAffine PROP] in
/-- A value whose postcondition holds after a masked update. -/
theorem gwp_value_fupd : fupd S d E E (Φ v) ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).2.trans wpPre_gwp

omit [BIAffine PROP] in
/-- A value whose postcondition holds. -/
theorem gwp_value : Φ v ⊢ gwp S d J r g E (ofVal v : Expr) Φ :=
  fupd_intro.trans gwp_value_fupd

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

/-! ## The closure -/

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is absorbed. -/
theorem fupd_gwp : fupd S d E E (gwp S d J r g E e Φ) ⊢ gwp S d J r g E e Φ :=
  (fupdClo_wpClo (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) (E, e, Φ)).trans <|
    Lattice.clo_gpaco_le wpClo_monotone (E, e, Φ)

omit [BIAffine PROP] in
/-- Weakening at a smaller mask: the mask grows, and the postcondition is weakened through a
masked update at the smaller mask. -/
theorem gwp_weaken (hE : NSet.Subset E₁ E₂) :
    gwp S d J r g E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₁ E₁ (Ψ v)) ⊢ gwp S d J r g E₂ e Ψ :=
  (weakenClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) hE).trans <|
    (weakenClo_wpClo _).trans <| Lattice.clo_gpaco_le wpClo_monotone (E₂, e, Ψ)

omit [BIAffine PROP] in
/-- Bind, with the continuation as a frame: an expression in an evaluation context, from the
expression with a postcondition from which the context continues. -/
theorem gwp_bind_wand (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ :=
  (bindClo_intro (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) ctx).trans <|
    (bindClo_wpClo (S := S) (d := d) _).trans <| Lattice.clo_gpaco_le wpClo_monotone (E, ctx e, Φ)

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression with the context's weakest precondition as its postcondition. The continuation is at
the hypotheses of the conclusion; at the guarded hypothesis, `gwp_bind_guarded`. -/
theorem gwp_bind (ctx : Expr → Expr) [Context ctx] :
    gwp S d J r g E e (fun v => gwp S d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  iintro H
  iapply gwp_bind_wand ctx
  isplitl [H]
  · iexact H
  · iintro %v H
    iexact H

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

/-! ## Monotonicity -/

omit [BIAffine PROP] in
/-- Monotonicity in the hypotheses. -/
theorem gwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    gwp S d J r g E e Φ ⊢ gwp S d J r' g' E e Φ :=
  Lattice.gpaco_monotone wpStep_monotone hr hg (E, e, Φ)

omit [BIAffine PROP] in
/-- Monotonicity in the interface: a larger interface (one whose calls include those of the
other) gives a weaker weakest precondition. -/
theorem gwp_mono_iface {J' : CallSpec PROP Nm Expr Val} (h : J ≤ J') :
    gwp S d J r g E e Φ ⊢ gwp S d J' r g E e Φ :=
  Lattice.gpaco_mono_gen (F := wpStep S d J)
    (fun _ ⟨_, _, _⟩ => fupd_mono (or_mono .rfl (CallSpec.call_le h _))) (E, e, Φ)

omit [BIAffine PROP] in
/-- A weakest precondition against the empty interface is one against any interface. -/
theorem gwp_of_empty : gwp S d ∅ r g E e Φ ⊢ gwp S d J r g E e Φ :=
  gwp_mono_iface (CallSpec.empty_le J)

/-! ## Coinduction

`gwp_cofix` is `Lattice.gpaco_cofix`: a candidate family `l` is added to the guarded hypothesis
while it is proved. Its hypotheses on the larger guarded hypothesis `g'` are Lean-level
entailments, which survive any modality (for instance one whose introduction rule asks every
hypothesis of the context to have a rank). -/

omit [BIAffine PROP] in
/-- **Coinduction**: a family `l` satisfies `gwp` with the guarded hypothesis `g` if it satisfies
`gwp` with every guarded hypothesis `g'` that contains `g` and `l`. -/
theorem gwp_cofix {l : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ g' : NSet Nm × Expr × (Val → PROP) → PROP, (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) →
      ∀ a, l a ⊢ gwp S d J r g' a.1 a.2.1 a.2.2) :
    l (E, e, Φ) ⊢ gwp S d J r g E e Φ :=
  Lattice.gpaco_cofix wpStep_monotone wpClo_monotone h (E, e, Φ)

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

end gwp

/-! ## The greatest fixed point

The closure is weakly compatible with the step (`wpClo_wcompatible`), so the weakest
precondition at the empty hypotheses is the greatest fixed point of the step (`pwp_eq_gfp`), and
with no hypothesis usable at once it is one step into `gwp` at the guarded hypothesis
(`pwp_unfold`): so bind may continue at the guarded hypothesis (`gwp_bind_guarded`). -/

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The empty hypothesis is the least family. -/
theorem noHyp_eq_bot : (noHyp : NSet Nm × Expr × (Val → PROP) → PROP) = Lattice.bot :=
  Lattice.pi_bot_eq.symm

section gfp

variable {X r g : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e : Expr} {v : Val}
  {Φ Ψ : Val → PROP}

omit [BIAffine PROP] in
/-- The weakest precondition at the empty hypotheses, as a family, is `gpaco` at the least
hypotheses. -/
theorem pwp_bot_eq_gpaco :
    (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) =
      Lattice.gpaco (wpStep S d J) (wpClo S d) Lattice.bot Lattice.bot := by
  show Lattice.gpaco (wpStep S d J) (wpClo S d) noHyp noHyp = _
  rw [noHyp_eq_bot]

/-- At the empty hypotheses the weakest precondition is the greatest fixed point of the step. -/
theorem pwp_eq_gfp : (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) = Lattice.gfp (wpStep S d J) :=
  pwp_bot_eq_gpaco.trans (Lattice.gpaco_bot wpStep_monotone wpClo_wcompatible)

/-- With no hypothesis usable at once, `pwp` unfolds to one step: a masked update, then a step of
the program or a call of the interface, continuing in `gwp` with the hypothesis usable at
once. -/
theorem pwp_unfold :
    pwp S d J X E e Φ ⊣⊢ wpStep S d J (fun a => gwp S d J X X a.1 a.2.1 a.2.2) (E, e, Φ) := by
  have h := Lattice.gpaco_bot_eq_step (g := X) wpStep_monotone
    (wpClo_wcompatible (S := S) (d := d) (J := J))
  rw [← noHyp_eq_bot] at h
  exact BiEntails.of_eq (congrFun h (E, e, Φ))

/-- A value satisfies `pwp` only if its postcondition holds after a masked update: there is no
call at a value. -/
theorem pwp_value_inv : pwp S d J X E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) := by
  refine (pwp_unfold.1.trans wpStep_elim).trans ((fupd_mono (or_elim ?_ ?_)).trans fupd_trans)
  · exact (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1
  · exact CallSpec.call_not_value.trans false_elim

/-- **Bind with a guarded continuation.** An expression `e` that is not a value, in an evaluation
context: its weakest precondition with no hypothesis usable at once unfolds to a step (of the
program or a call, `pwp_unfold`), which is a step of `ctx e`, so the continuation may use the
guarded hypothesis `g` at once. `gwp_bind` leaves the continuation at the hypotheses of the
conclusion; this rule is needed when a coinduction reaches its back edge right after `e` returns,
with no step of the context between (in HeapLang a pure step always follows the return). -/
theorem gwp_bind_guarded (ctx : Expr → Expr) [Context ctx] (he : toVal e = none) :
    gwp S d J ⊥ g E e Ψ ∗ (∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J r g E (ctx e) Φ := by
  -- The step of `e` continues in `gwp` at `(g, g)`, where bind (`gwp_bind_wand`) holds.
  have hW : ∀ e₂, iprop(gwp S d J g g E e₂ Ψ ∗ ∀ v, Ψ v -∗ gwp S d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp S d J g g E (ctx e₂) Φ := fun _ => gwp_bind_wand ctx
  refine Entails.trans ?_ gwp_step
  iintro ⟨H, HK⟩
  icases (pwp_unfold (X := g)).1 $$ H with H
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

section closedIface

variable {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E E₁ E₂ : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

/-- Against the empty interface and at the empty hypothesis, the weakest precondition is a fixed
point of the step functional of the program: it unfolds to one step (`pwp_unfold`), and the
empty interface has no call (`CallSpec.empty_call`). So the laws `wpPre_fp_*` of
`ProgramLogic/Judgment/Core.lean` hold of it; adequacy is proved from them
(`ProgramLogic/Judgment/Adequacy.lean`). -/
theorem pwp_empty_fp (a : NSet Nm × Expr × (Val → PROP)) :
    pwp S d ∅ ⊥ a.1 a.2.1 a.2.2 ⊣⊢ wpPre S d (fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) a := by
  obtain ⟨E, e, Φ⟩ := a
  exact ⟨(pwp_unfold.1.trans wpStep_elim).trans
    ((fupd_mono (or_elim .rfl ((CallSpec.empty_call _).trans false_elim))).trans fupd_wpPre),
    wpPre_gwp_fold _⟩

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

/-! ## The weakest precondition with a coinduction hypothesis

`pwp S d J X` is `gwp S d J ⊥ X`, so every rule of `gwp` applies to it at `r = ⊥`. Its own
rules: the hypothesis `X` becomes usable at once (`gwp_of_pwp`), a weakest precondition at the
empty hypothesis is one at any hypothesis (`pwp_of_bot`), for consequence and the wand rule from
a plain specification (`pwp_mono`, `pwp_wand`; the coinduction hypothesis is lost there, and to
keep it one uses `gwp_mono`, `gwp_wand`), and parameterized coinduction (`pwp_pcoind`). -/

section pwp

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP}

omit [BIAffine PROP] in
/-- A weakest precondition with a coinduction hypothesis is one at which that hypothesis is
usable at once. -/
theorem gwp_of_pwp : pwp S d J X E e Φ ⊢ gwp S d J X X E e Φ :=
  gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl

omit [BIAffine PROP] in
/-- The weakest precondition at the empty hypothesis is one at every hypothesis. -/
theorem pwp_of_bot : pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e Φ :=
  gwp_hyp_mono (fun _ => .rfl) fun _ => false_elim

omit [BIAffine PROP] in
/-- Parameterized coinduction: if every configuration of `X` satisfies `pwp` with the
hypothesis `X`, every configuration of `X` satisfies `pwp` at the empty hypothesis
(`gwp_acc`). -/
theorem pwp_pcoind (h : ∀ a, X a ⊢ pwp S d J X a.1 a.2.1 a.2.2) :
    X (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ :=
  gwp_acc (Y := X) fun a => (h a).trans (gwp_hyp_mono (fun _ => .rfl) fun _ => or_intro_r)

/-- Monotonicity in the postcondition. -/
theorem pwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : pwp S d J ⊥ E e Φ ⊢ pwp S d J X E e Ψ :=
  pwp_of_bot.trans (gwp_mono h)

/-- The wand rule. -/
theorem pwp_wand : pwp S d J ⊥ E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ pwp S d J X E e Ψ :=
  (sep_mono_left pwp_of_bot).trans gwp_wand

end pwp

end NoStepIndex
