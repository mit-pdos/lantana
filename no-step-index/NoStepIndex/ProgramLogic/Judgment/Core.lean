import NoStepIndex.Model.Inv.FUpd
import NoStepIndex.Model.Order.Lattice
import Iris.ProgramLogic.Language

/-! # The step functional

This file is the layer below the weakest precondition of the development, `gwp` and its
abbreviation `pwp` (`ProgramLogic/Judgment/Judgment.lean`), and below the total weakest
precondition `twp` (`ProgramLogic/Judgment/TotalJudgment.lean`). It contains the step functional
`wpPre S d` over a domain `S` of invariant names at a decoder `d`: the step functional of Iris's
weakest precondition with every later modality dropped. With it:

* its monotonicity in the family (`wpPre_monotone`); a step under an evaluation context, with a
  frame, at a larger mask and in a larger world (`wpPre_bind`), whose case at the empty context
  `fun e => e` (`context_id`) gives, with the case of a value, the monotonicity in the world and
  the postcondition (`wpPre_mono_world_post`, `wpPre_mono_world`); the absorption of a masked
  update (`fupd_wpPre`);
* one pure step into any family (`wpPre_lift_pure_det_step`, and `wpPre_pure_step` for a step
  given as a pure step, with its converse `wpPre_pure_step_elim`), for proofs by coinduction and
  by induction; the step of a one-step `PureExec` instance (`PureExec.one_step`);
* the laws of any fixed point (`wpPre_fp_*`): the weakest precondition against the empty
  interface at the empty hypothesis is one (`pwp_empty_fp`), and adequacy
  (`ProgramLogic/Judgment/Adequacy.lean`) is proved from them, among them one-step preservation
  (`wpPre_fp_step_inv`);
* the laws of any pre-fixed point (`wpPre_fp_fold_*`, `wpPre_fp_lift_atomic_step`,
  `wpPre_fp_pure_step`), which hold of `twp` and of `gwp`.

Iris's guarded recursion and Löb induction are replaced by the Knaster–Tarski principles of
`Model/Order/Lattice.lean`: induction for `twp`, coinduction for `gwp`.
Masks are relative to the domain: forked threads run at the mask `S`, the whole domain.

The languages are Iris-Lean's (`Iris.ProgramLogic.Language`), with its evaluation contexts
(`Language.Context`), atomicity (`Language.Atomic`) and pure steps. The state interpretation
and the postcondition of forked threads are the fields of the class `ProgramG`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

/-- The state interpretation and the postcondition of forked threads. -/
class ProgramG (PROP : Type _) (State Val : outParam (Type _)) where
  /-- The interpretation of a physical state. -/
  stateInterp : State → PROP
  /-- The postcondition of forked threads. -/
  forkPost : Val → PROP

export ProgramG (stateInterp forkPost)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## The step functional -/

/-- The step functional of the weakest precondition over the domain `S` at the decoder `d`, for
a family `W` indexed by a mask, an expression and a postcondition. A value runs the masked
update into its postcondition. A non-value is reducible in every state allowed by the state
interpretation, and after any step the family holds of the reduct at the same mask and of every
forked thread at the mask `S` (masks are relative to the domain). -/
def wpPre (S : NSet Nm) (d : K → PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) =>
    match toVal e with
    | some v => fupd S d E E (Φ v)
    | none => iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
        iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
          fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
            [∗list] ef ∈ efs, W (S, ef, forkPost))))

variable {S : NSet Nm} {d : K → PROP}

section wpPre

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The step functional at a value. -/
theorem wpPre_of_toVal_some (h : toVal e = some v) :
    wpPre S d W (E, e, Φ) = fupd S d E E (Φ v) := by
  simp only [wpPre, h]

omit [BIAffine PROP] in
/-- The step functional at a non-value. -/
theorem wpPre_of_toVal_none (h : toVal e = none) :
    wpPre S d W (E, e, Φ) = iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, W (S, ef, forkPost)))) := by
  simp only [wpPre, h]

omit [BIAffine PROP] in
/-- The step functional is monotone. -/
theorem wpPre_monotone : Lattice.Monotone (wpPre (Expr := Expr) S d) := by
  intro X Y hXY ⟨E, e, Φ⟩
  show wpPre S d X (E, e, Φ) ⊢ wpPre S d Y (E, e, Φ)
  cases h : toVal e with
  | some v => rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    exact forall_mono fun σ => wand_mono_right <| fupd_mono <| sep_mono_right <|
      forall_mono fun obs => forall_mono fun e₂ => forall_mono fun σ₂ => forall_mono fun efs =>
        wand_mono_right <| fupd_mono <| sep_mono_right <| sep_mono (hXY _) <|
          bigSepL_mono fun _ => hXY _

/-- A masked update with an unchanged mask is absorbed by the step functional. -/
theorem fupd_wpPre : fupd S d E E (wpPre S d W (E, e, Φ)) ⊢ wpPre S d W (E, e, Φ) := by
  cases h : toVal e with
  | some v => rw [wpPre_of_toVal_some h]; exact fupd_trans
  | none =>
    rw [wpPre_of_toVal_none h]
    iintro H %σ HSI
    imod H
    iapply H
    iexact HSI

/-! ## Evaluation contexts and pure steps -/

/-- The empty evaluation context, written `fun e => e`: a rule about `ctx e` is, at it, about
`e` itself, with no unfolding. -/
instance context_id : Context (fun e : Expr => e) := instContext_id

/-- Evaluation contexts compose. -/
theorem context_comp {K₁ K₂ : Expr → Expr} (h₁ : Context K₁) (h₂ : Context K₂) :
    Context (fun e => K₁ (K₂ e)) where
  toVal_eq_none_fill h := h₁.toVal_eq_none_fill (h₂.toVal_eq_none_fill h)
  primStep_fill h := h₁.primStep_fill (h₂.primStep_fill h)
  primStep_fill_inv h hstep := by
    obtain ⟨e₂, rfl, hstep₂⟩ := h₁.primStep_fill_inv (h₂.toVal_eq_none_fill h) hstep
    obtain ⟨e₃, rfl, hstep₃⟩ := h₂.primStep_fill_inv h hstep₂
    exact ⟨e₃, rfl, hstep₃⟩

/-- **A step of the program under an evaluation context, at a larger mask, in a larger world.** A
step of an expression `e` that is not a value, together with a frame `F`, is a step of `ctx e` at
every larger mask `E'`, over a domain `S'` and a decoder `d'` whose masked updates include those
of `S` and `d` (`hfupd`): the family may change as long as every reduct of `e` with the frame is
carried to the reduct in the context at `E'` (`hW`) and the forked threads are carried over
(`hfork`). This is bind of a step of the program (`bindClo_wpStep`, `twp_bind`, where `F` is the
continuation) and, with the empty context `fun e => e`, its weakening (`weakenClo_wpStep`,
`twp_strong_mono`, where `F` weakens the postcondition) and its move to a larger world
(`wpPre_mono_world_post`). -/
theorem wpPre_bind (ctx : Expr → Expr) [Context ctx] {S' : NSet Nm} {d' : K → PROP}
    {E' : NSet Nm} {W' : NSet Nm × Expr × (Val → PROP) → PROP} {Ψ : Val → PROP} {F : PROP}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (he : toVal e = none) (hE : NSet.Subset E E') (hW : ∀ e₂, W (E, e₂, Ψ) ∗ F ⊢ W' (E', ctx e₂, Φ))
    (hfork : ∀ e Φ, W (S, e, Φ) ⊢ W' (S', e, Φ)) :
    wpPre S d W (E, e, Ψ) ∗ F ⊢ wpPre S' d' W' (E', ctx e, Φ) := by
  rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill he), wpPre_of_toVal_none he]
  iintro ⟨H, HF⟩ %σ HSI
  ihave H := H $$ HSI
  imod fupd_mask_subset (S := S') (d := d') hE with Hclose
  imod hfupd _ _ _ $$ H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact Context.reducible_fill ctx hred
  iintro %obs %e₂' %σ₂ %efs %hstep
  obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv he hstep
  ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep'
  imod hfupd _ _ _ $$ H with ⟨HSI, H, Hefs⟩
  imod Hclose
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [H HF]
  · iapply hW
    isplitl [H]
    · iexact H
    · iexact HF
  · iapply bigSepL_mono fun _ => hfork _ _
    iexact Hefs

/-- Monotonicity of the step functional in its world and its postcondition: the domain and the
decoder may change as long as every masked update of the first is one of the second (`hfupd`),
the mask may grow (`hE`), the postcondition may be weakened (`hΦ`), and the family may change as
long as the reduct (`hW`, at the old and the new mask and postcondition) and the forked threads
(`hfork`, at the old and the new domain) are carried over. At a non-value it is `wpPre_bind` at
the empty context, with no frame. -/
theorem wpPre_mono_world_post {S' : NSet Nm} {d' : K → PROP}
    {W' : NSet Nm × Expr × (Val → PROP) → PROP} {E' : NSet Nm} {Φ' : Val → PROP}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hE : NSet.Subset E E') (hΦ : ∀ v, Φ v ⊢ Φ' v) (hW : ∀ e, W (E, e, Φ) ⊢ W' (E', e, Φ'))
    (hfork : ∀ e Φ, W (S, e, Φ) ⊢ W' (S', e, Φ)) :
    wpPre S d W (E, e, Φ) ⊢ wpPre S' d' W' (E', e, Φ') := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact ((hfupd _ _ _).trans (fupd_mask_mono hE)).trans (fupd_mono (hΦ v))
  | none =>
    exact sep_emp.2.trans <|
      wpPre_bind (fun e => e) hfupd h hE (fun e => sep_emp.1.trans (hW e)) hfork

/-- Monotonicity of the step functional in its world (`wpPre_mono_world_post` at the same
postcondition): the domain and the decoder may change as long as every masked update of the
first is one of the second (`hfupd`), the mask may grow (`hE`), and the family may change as long
as the reduct (`hW`, at the old and the new mask) and the forked threads (`hfork`, at the old and
the new domain) are carried over. -/
theorem wpPre_mono_world {S' : NSet Nm} {d' : K → PROP}
    {W' : NSet Nm × Expr × (Val → PROP) → PROP} {E' : NSet Nm}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hE : NSet.Subset E E') (hW : ∀ e Φ, W (E, e, Φ) ⊢ W' (E', e, Φ))
    (hfork : ∀ e Φ, W (S, e, Φ) ⊢ W' (S', e, Φ)) :
    wpPre S d W (E, e, Φ) ⊢ wpPre S' d' W' (E', e, Φ) :=
  wpPre_mono_world_post hfupd hE (fun _ => .rfl) (fun e => hW e Φ) hfork

/-- A pure, deterministic step that forks no thread, into any family: the reduct, after a masked
update, at the same mask. The rule of a pure step of a fixed point or a pre-fixed point
(`wpPre_fp_pure_step`) and of `gwp` (`gwp_lift_pure_det_step`) is this one, folded. -/
theorem wpPre_lift_pure_det_step [Inhabited State] {e₁ e₂ : Expr} {Φ : Val → PROP}
    (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (W (E, e₂, Φ)) ⊢ wpPre S d W (E, e₁, Φ) := by
  rw [wpPre_of_toVal_none (toVal_none_of_reducible (hsafe default))]
  iintro H %σ HSI
  imod H
  imod fupd_mask_subset (S := S) (d := d) (NSet.empty_subset E) with Hclose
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

/-- A pure step into any family (`wpPre_lift_pure_det_step` without the masked update). -/
theorem wpPre_pure_step [Inhabited State] {e₁ e₂ : Expr} {Φ : Val → PROP} (hpure : e₁ -ᵖ-> e₂) :
    W (E, e₂, Φ) ⊢ wpPre S d W (E, e₁, Φ) :=
  fupd_intro.trans <| wpPre_lift_pure_det_step
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

/-- One pure step of the step functional, the converse of `wpPre_pure_step`: from any state, it
gives the family at the reduct, in the same state. In a proof by induction (`twp_ind`) it runs
the step. -/
theorem wpPre_pure_step_elim {e₁ e₂ : Expr} {Φ : Val → PROP} (hpure : e₁ -ᵖ-> e₂) :
    wpPre S d W (E, e₁, Φ) ⊢
      ∀ σ, stateInterp σ -∗ fupd S d E E iprop(stateInterp σ ∗ W (E, e₂, Φ)) := by
  iintro H %σ HSI
  obtain ⟨e₂', σ₂, efs, hstep⟩ := hpure.safe σ
  obtain ⟨-, rfl, rfl, rfl⟩ := hpure.deterministic hstep
  rw [wpPre_of_toVal_none (val_stuck hstep)]
  imod H $$ HSI with ⟨-, H⟩
  imod H $$ %(([] : List Obs)) %e₂ %σ %(([] : List Expr)) %hstep with ⟨HSI, HX, -⟩
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iexact HX

end wpPre

/-- The single step of a one-step `PureExec` instance. -/
theorem PureExec.one_step {φ : Prop} {e₁ e₂ : Expr} [hp : PureExec φ 1 e₁ e₂] (hφ : φ) :
    e₁ -ᵖ-> e₂ := by
  have h := hp.pureExec hφ
  cases h with
  | tail _ h₁ h₂ => cases h₁; exact h₂

/-! ## Rules of any fixed point

The rules that only unfold the weakest precondition hold of any fixed point `W` of the step
functional; they are proved once here, for `twp` and for the weakest precondition against the
empty interface at the empty hypothesis (`pwp_empty_fp`, `ProgramLogic/Judgment/Judgment.lean`)
alike. -/

section fixedPoint

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} (hW : ∀ a, W a ⊣⊢ wpPre S d W a)
variable {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr} {v : Val} {Φ : Val → PROP}
include hW

omit [BIAffine PROP] in
/-- A fixed point at a value. -/
theorem wpPre_fp_of_toVal_some (h : toVal e = some v) : W (E, e, Φ) ⊣⊢ fupd S d E E (Φ v) :=
  (hW _).trans (.of_eq (wpPre_of_toVal_some h))

omit [BIAffine PROP] in
/-- A fixed point at a non-value. -/
theorem wpPre_fp_of_toVal_none (h : toVal e = none) :
    W (E, e, Φ) ⊣⊢ iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, W (S, ef, forkPost)))) :=
  (hW _).trans (.of_eq (wpPre_of_toVal_none h))

omit [BIAffine PROP] in
/-- A fixed point at `ofVal v`. -/
theorem wpPre_fp_value : W (E, ofVal v, Φ) ⊣⊢ fupd S d E E (Φ v) :=
  wpPre_fp_of_toVal_some hW (toVal_coe v)

/-- A fixed point absorbs a masked update with an unchanged mask. -/
theorem wpPre_fp_fupd : fupd S d E E (W (E, e, Φ)) ⊢ W (E, e, Φ) :=
  (fupd_mono (hW _).1).trans fupd_wpPre |>.trans (hW _).2

/-- For a fixed point and an atomic expression, the masks may change around it. -/
theorem wpPre_fp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (W (E₂, e, fun v => fupd S d E₂ E₁ (Φ v))) ⊢ W (E₁, e, Φ) := by
  cases h : toVal e with
  | some v =>
    refine Entails.trans ?_ (wpPre_fp_of_toVal_some hW h).2
    iintro H
    imod H
    icases (wpPre_fp_of_toVal_some hW h).1 $$ H with H
    imod H
    imod H
    imodintro
    iexact H
  | none =>
    refine Entails.trans ?_ (wpPre_fp_of_toVal_none hW h).2
    iintro H %σ HSI
    imod H
    icases (wpPre_fp_of_toVal_none hW h).1 $$ H with H
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
    have hirr : Irreducible (e₂, σ₂) := Atomic.atomic (a := .WeaklyAtomic) hstep
    cases h₂ : toVal e₂ with
    | some v₂ =>
      icases (wpPre_fp_of_toVal_some hW h₂).1 $$ H with H
      imod H
      imod H
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H]
      · iapply (wpPre_fp_of_toVal_some hW h₂).2
        imodintro
        iexact H
      · iexact Hefs
    | none =>
      icases (wpPre_fp_of_toVal_none hW h₂).1 $$ H with H
      imod H $$ HSI with ⟨%hred₂, -⟩
      exact absurd hred₂ (not_reducible_iff_irreducible.2 hirr)

/-- One-step preservation for a fixed point. -/
theorem wpPre_fp_step_inv {σ σ₂ : State} {obs : List Obs} {efs : List Expr}
    (hstep : (e, σ) -<obs>-> (e₂, σ₂, efs)) :
    stateInterp σ ∗ W (E, e, Φ) ⊢ fupd S d E E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
      [∗list] ef ∈ efs, W (S, ef, forkPost)) := by
  iintro ⟨HSI, H⟩
  icases (wpPre_fp_of_toVal_none hW (val_stuck hstep)).1 $$ H with H
  imod H $$ HSI with ⟨-, H⟩
  iapply H
  ipureintro
  exact hstep

end fixedPoint

/-! ## Rules of any pre-fixed point

The rules that only fold the step functional hold of any family `W` with `wpPre S d W a ⊢ W a`:
of `twp`, and also of the weakest precondition with an interface
(`gwp`, `ProgramLogic/Judgment/Judgment.lean`), which is not a fixed point of `wpPre`. -/

section preFixedPoint

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} (hW : ∀ a, wpPre S d W a ⊢ W a)
variable {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr} {v : Val} {Φ : Val → PROP}
include hW

omit [BIAffine PROP] in
/-- A pre-fixed point at a value. -/
theorem wpPre_fp_fold_some (h : toVal e = some v) : fupd S d E E (Φ v) ⊢ W (E, e, Φ) :=
  (BiEntails.of_eq (wpPre_of_toVal_some h)).2.trans (hW _)

omit [BIAffine PROP] in
/-- A pre-fixed point at a non-value. -/
theorem wpPre_fp_fold_none (h : toVal e = none) :
    iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, W (S, ef, forkPost)))) ⊢ W (E, e, Φ) :=
  (BiEntails.of_eq (wpPre_of_toVal_none h)).2.trans (hW _)

/-- A step into a value, for a pre-fixed point. -/
theorem wpPre_fp_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, W (S, ef, forkPost)))) ⊢ W (E, e, Φ) := by
  refine Entails.trans ?_ (wpPre_fp_fold_none hW h)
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
  · iapply (wpPre_fp_fold_some hW hv)
    imodintro
    iexact HΦ
  · iexact Hefs

/-- A pure step, for a pre-fixed point. -/
theorem wpPre_fp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    W (E, e₂, Φ) ⊢ W (E, e₁, Φ) :=
  (wpPre_pure_step hpure).trans (hW _)

/-- A sequence of pure steps, for a pre-fixed point. -/
theorem wpPre_fp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n] e₂) :
    W (E, e₂, Φ) ⊢ W (E, e₁, Φ) := by
  induction hpure with
  | rfl => exact .rfl
  | tail _ _ hlast ih => exact (wpPre_fp_pure_step hW hlast).trans ih

end preFixedPoint

end NoStepIndex
