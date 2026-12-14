import NoStepIndex.ProgramLogic.Judgment.Judgment

/-! # Total correctness

`twp S d E e Φ`, the *least* fixed point of the step functional `wpPre S d`
(`NoStepIndex/ProgramLogic/Judgment/Core.lean`): the weakest precondition for total correctness, proved by
Knaster–Tarski induction (`twp_ind`, `twp_ind_strong`) where Iris uses Löb induction. Its rules:
the laws of a fixed point at a value and at a step (`twp_unfold`, `twp_lift_step`,
`twp_lift_atomic_step`, `twp_lift_pure_det_step`, `twp_pure_step`), masked updates and atomic
expressions (`fupd_twp`, `twp_atomic`, with proof-mode instances), bind (`twp_bind`), consequence
and framing (`twp_strong_mono`, `twp_mono`, `twp_wand`, `twp_frame_left`, `twp_frame_right`),
the growth of the mask (`twp_mask_mono`) and reuse over any larger domain (`twp_mono_domain`,
`twp_lift_domain`; the "theorem of reuse under extension" that note 1, §5 asks of a program
logic: no disjointness is needed, since a masked update over a domain is one over any larger
domain, `fupd_mono_domain`). A total weakest precondition is one against every interface at all
hypotheses (`twp_gwp`); its adequacy is in
`NoStepIndex/ProgramLogic/Judgment/Total/Adequacy.lean` and `NoStepIndex/ProgramLogic/Level/Adequacy.lean`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

variable {S : NSet Nm} {d : K → PROP}

/-! ## Total correctness: the least fixed point -/

/-- The weakest precondition for total correctness over the domain `S` at the decoder `d`: the
least fixed point of the step functional. -/
def twp (S : NSet Nm) (d : K → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  lfp (wpPre S d) (E, e, Φ)

section twp

variable {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → PROP} {P R : PROP}

omit [BIAffine PROP] in
/-- `twp` is a fixed point of the step functional. -/
theorem twp_unfold :
    twp S d E e Φ ⊣⊢ wpPre S d (fun a => twp S d a.1 a.2.1 a.2.2) (E, e, Φ) :=
  lfp_unfold wpPre_mono _

omit [BIAffine PROP] in
/-- Induction: `twp` is below every pre-fixed point of the step functional. -/
theorem twp_ind {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, wpPre S d X a ⊢ X a) : twp S d E e Φ ⊢ X (E, e, Φ) :=
  lfp_ind h _

omit [BIAffine PROP] in
/-- Strong induction: the induction hypothesis comes together with `twp` itself. -/
theorem twp_ind_strong {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, wpPre S d (fun a => iprop(X a ∧ twp S d a.1 a.2.1 a.2.2)) a ⊢ X a) :
    twp S d E e Φ ⊢ X (E, e, Φ) :=
  lfp_ind_strong wpPre_mono h _

omit [BIAffine PROP] in
/-- Unfolding `twp` at a value. -/
theorem twp_of_toVal_some (h : toVal e = some v) : twp S d E e Φ ⊣⊢ fupd S d E E (Φ v) :=
  wpPre_fp_of_toVal_some (fun _ => lfp_unfold wpPre_mono _) h

omit [BIAffine PROP] in
/-- Unfolding `twp` at a non-value. -/
theorem twp_of_toVal_none (h : toVal e = none) :
    twp S d E e Φ ⊣⊢ iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ twp S d E e₂ Φ ∗
          [∗list] ef ∈ efs, twp S d S ef forkPost))) :=
  wpPre_fp_of_toVal_none (fun _ => lfp_unfold wpPre_mono _) h

omit [BIAffine PROP] in
/-- A value: `twp` is the masked update into the postcondition. -/
theorem twp_value_fupd : twp S d E (ofVal v : Expr) Φ ⊣⊢ fupd S d E E (Φ v) :=
  wpPre_fp_value (fun _ => lfp_unfold wpPre_mono _)

omit [BIAffine PROP] in
/-- A value satisfies `twp` of a postcondition that holds of it. -/
theorem twp_value : Φ v ⊢ twp S d E (ofVal v : Expr) Φ :=
  fupd_intro.trans twp_value_fupd.2

omit [BIAffine PROP] in
/-- The converse of `twp_value`. -/
theorem twp_value_inv : twp S d E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) :=
  twp_value_fupd.1

/-- A masked update with an unchanged mask is absorbed by `twp`. -/
theorem fupd_twp : fupd S d E E (twp S d E e Φ) ⊢ twp S d E e Φ :=
  wpPre_fp_fupd (fun _ => lfp_unfold wpPre_mono _)

/-- For an atomic expression, the masks may change around it. -/
theorem twp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (twp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) ⊢ twp S d E₁ e Φ :=
  wpPre_fp_atomic (fun _ => lfp_unfold wpPre_mono _)

/-- One-step preservation for `twp`. -/
theorem twp_step_inv {σ σ₂ : State} {obs : List Obs} {efs : List Expr}
    (hstep : (e, σ) -<obs>-> (e₂, σ₂, efs)) :
    stateInterp σ ∗ twp S d E e Φ ⊢ fupd S d E E iprop(stateInterp σ₂ ∗ twp S d E e₂ Φ ∗
      [∗list] ef ∈ efs, twp S d S ef forkPost) :=
  wpPre_fp_step_inv (fun _ => lfp_unfold wpPre_mono _) hstep

omit [BIAffine PROP] in
/-- The non-value case of the total weakest precondition as an introduction rule. -/
theorem twp_lift_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ twp S d E e₂ Φ ∗
          [∗list] ef ∈ efs, twp S d S ef forkPost))) ⊢ twp S d E e Φ :=
  (twp_of_toVal_none h).2

/-- A step into a value, with the masks unchanged. -/
theorem twp_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, twp S d S ef forkPost))) ⊢ twp S d E e Φ :=
  wpPre_fp_lift_atomic_step (fun _ => (lfp_unfold wpPre_mono _).2) h

/-- A pure, deterministic step that forks no thread. -/
theorem twp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (twp S d E e₂ Φ) ⊢ twp S d E e₁ Φ :=
  (wpPre_lift_pure_det_step hsafe hdet).trans (lfp_unfold wpPre_mono _).2

/-- A pure step. -/
theorem twp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    twp S d E e₂ Φ ⊢ twp S d E e₁ Φ :=
  wpPre_fp_pure_step (fun _ => (lfp_unfold wpPre_mono _).2) hpure

/-- A sequence of pure steps, as given by an instance of `PureExec`. -/
theorem twp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ n e₁ e₂]
    (hφ : φ) : twp S d E e₂ Φ ⊢ twp S d E e₁ Φ :=
  wpPre_fp_pure_steps (fun _ => (lfp_unfold wpPre_mono _).2) (h.pureExec hφ)

end twp

/-! ### Proof-mode instances for `twp` -/

section twpProofMode

variable {E E₁ E₂ : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `twp` goal at that mask. -/
instance (priority := high) elimModal_fupd_twp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (twp S d E e Φ) (twp S d E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

/-- `imod` on a basic update in a `twp` goal. -/
instance elimModal_bupd_twp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (twp S d E e Φ) (twp S d E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

/-- `imod` on a mask-changing masked update in a `twp` goal of an atomic expression. -/
instance elimModal_fupd_twp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (twp S d E₁ e Φ) (twp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (by haveI := h; exact twp_atomic)

/-- `ihave`/`ispecialize` with a `>` pattern in a `twp` goal. -/
instance addModal_fupd_twp (P : PROP) : AddModal (fupd S d E E P) P (twp S d E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twp

end twpProofMode

/-! ### Rules of `twp` by induction -/

section twpInd

variable {E E₁ E₂ : NSet Nm} {e : Expr} {Φ Ψ : Val → PROP} {R : PROP}

/-- Strong monotonicity of `twp`. -/
theorem twp_strong_mono (hE : NSet.Subset E₁ E₂) :
    twp S d E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) ⊢ twp S d E₂ e Ψ := by
  have key : twp S d E₁ e Φ ⊢ iprop(∀ E₂ Ψ, ⌜NSet.Subset E₁ E₂⌝ -∗
      (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) -∗ twp S d E₂ e Ψ) := by
    refine twp_ind_strong (X := fun (a : NSet Nm × Expr × (Val → PROP)) =>
      iprop(∀ E₂ (Ψ : Val → PROP), ⌜NSet.Subset a.1 E₂⌝ -∗
        (∀ v, a.2.2 v -∗ fupd S d E₂ E₂ (Ψ v)) -∗ twp S d E₂ a.2.1 Ψ)) ?_
    rintro ⟨E₁, e, Φ⟩
    cases h : toVal e with
    | some v =>
      rw [wpPre_of_toVal_some h]
      iintro H %E₂ %Ψ %hE HΦ
      iapply (twp_of_toVal_some h).2
      imod fupd_mask_mono hE $$ H with H
      iapply HΦ
      iexact H
    | none =>
      rw [wpPre_of_toVal_none h]
      iintro H %E₂ %Ψ %hE HΦ
      iapply (twp_of_toVal_none h).2
      iintro %σ HSI
      imod fupd_mask_subset (S := S) (d := d) hE with Hclose
      imod H $$ HSI with ⟨%hred, H⟩
      imodintro
      isplitr
      · ipureintro; exact hred
      iintro %obs %e₂ %σ₂ %efs %hstep
      imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, ⟨H, -⟩, Hefs⟩
      imod Hclose
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H HΦ]
      · iapply H $$ %E₂ %Ψ %hE HΦ
      · iapply bigSepL_and_elim_right
        iexact Hefs
  iintro ⟨H, HΦ⟩
  ihave H := key $$ H
  iapply H $$ %E₂ %Ψ %hE HΦ

/-- Monotonicity of `twp` in the postcondition. -/
theorem twp_mono (h : ∀ v, Φ v ⊢ Ψ v) : twp S d E e Φ ⊢ twp S d E e Ψ := by
  iintro Hwp
  iapply twp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iapply h
  iexact HΦ

/-- Monotonicity of `twp` in the mask. -/
theorem twp_mask_mono (hE : NSet.Subset E₁ E₂) : twp S d E₁ e Φ ⊢ twp S d E₂ e Φ := by
  iintro Hwp
  iapply twp_strong_mono hE
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iexact HΦ

/-- A masked update in the postcondition of `twp` is absorbed. -/
theorem twp_fupd : twp S d E e (fun v => fupd S d E E (Φ v)) ⊢ twp S d E e Φ := by
  iintro Hwp
  iapply twp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  iexact HΦ

/-- Weakening the postcondition of `twp` by a wand. -/
theorem twp_wand : twp S d E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ twp S d E e Ψ := by
  iintro ⟨Hwp, H⟩
  iapply twp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iapply H
  iexact HΦ

/-- Framing a resource into the postcondition of `twp` (on the left). -/
theorem twp_frame_left : R ∗ twp S d E e Φ ⊢ twp S d E e fun v => iprop(R ∗ Φ v) := by
  iintro ⟨HR, Hwp⟩
  iapply twp_wand
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  isplitl [HR]
  · iexact HR
  · iexact HΦ

/-- Framing a resource into the postcondition of `twp` (on the right). -/
theorem twp_frame_right : twp S d E e Φ ∗ R ⊢ twp S d E e fun v => iprop(Φ v ∗ R) := by
  iintro ⟨Hwp, HR⟩
  iapply twp_wand
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  isplitl [HΦ]
  · iexact HΦ
  · iexact HR

/-- Bind for `twp`. -/
theorem twp_bind (ctx : Expr → Expr) [Context ctx] :
    twp S d E e (fun v => twp S d E (ctx (ofVal v)) Φ) ⊢ twp S d E (ctx e) Φ := by
  have key : ∀ {Ψ : Val → PROP}, twp S d E e Ψ ⊢ iprop(∀ Φ,
      (∀ v, Ψ v -∗ twp S d E (ctx (ofVal v)) Φ) -∗ twp S d E (ctx e) Φ) := by
    intro Ψ
    refine twp_ind_strong (X := fun (a : NSet Nm × Expr × (Val → PROP)) =>
      iprop(∀ (Φ : Val → PROP),
        (∀ v, a.2.2 v -∗ twp S d a.1 (ctx (ofVal v)) Φ) -∗ twp S d a.1 (ctx a.2.1) Φ)) ?_
    rintro ⟨E, e, Ψ⟩
    cases h : toVal e with
    | some v =>
      rw [wpPre_of_toVal_some h]
      obtain rfl := coe_of_toVal_eq_some h
      iintro H %Φ HK
      imod H
      iapply HK
      iexact H
    | none =>
      rw [wpPre_of_toVal_none h]
      iintro H %Φ HK
      iapply (twp_of_toVal_none (Context.toVal_eq_none_fill h)).2
      iintro %σ HSI
      imod H $$ HSI with ⟨%hred, H⟩
      imodintro
      isplitr
      · ipureintro; exact Context.reducible_fill ctx hred
      iintro %obs %e₂' %σ₂ %efs %hstep
      obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
      imod H $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, ⟨H, -⟩, Hefs⟩
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H HK]
      · iapply H $$ %Φ HK
      · iapply bigSepL_and_elim_right
        iexact Hefs
  iintro H
  ihave H := key $$ H
  iapply H
  iintro %v H'
  iexact H'

variable {S' : NSet Nm} in
/-- A total weakest precondition over a domain is one over any larger domain: a step over `S` is
one over `S'` (`wpPre_mono_world`, with `fupd_mono_domain`), and the forked threads, which run
at the whole domain, move from the mask `S` to the mask `S'` (`twp_mask_mono`). -/
theorem twp_mono_domain {E : NSet Nm} {e : Expr} {Φ : Val → PROP} (h : NSet.Subset S S') :
    twp S d E e Φ ⊢ twp S' d E e Φ :=
  twp_ind (X := fun a => twp S' d a.1 a.2.1 a.2.2) (fun ⟨_, _, _⟩ =>
    (wpPre_mono_world (fun _ _ _ => fupd_mono_domain h) (NSet.Subset.refl _) (fun _ _ => .rfl)
      (fun _ _ => twp_mask_mono h)).trans twp_unfold.2)

/-- **Reuse over a larger domain** for `twp`, at a larger mask: `twp_mono_domain` and
`twp_mask_mono`. No disjointness is needed. -/
theorem twp_lift_domain {T F : NSet Nm} :
    twp S d E e Φ ⊢ twp (NSet.union S T) d (NSet.union E F) e Φ :=
  (twp_mono_domain (NSet.subset_union_left S T)).trans (twp_mask_mono (NSet.subset_union_left E F))

end twpInd

/-! ### Total and partial correctness -/

section twpGwp

variable {J : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
  {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- Total correctness gives the weakest precondition against any interface, at any hypotheses:
the total weakest precondition is closed under one step of the program (`twp_unfold`), so it is
below `pwp` at the empty hypothesis (`pwp_coind_bot`). -/
theorem twp_gwp : twp S d E e Φ ⊢ gwp S d J r g E e Φ :=
  (pwp_coind_bot (X := fun a => twp S d a.1 a.2.1 a.2.2) fun ⟨_, _, _⟩ =>
    twp_unfold.1.trans wpPre_wpStep).trans
    (gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim)

end twpGwp

end NoStepIndex
