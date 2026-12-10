import NoStepIndex.Inv.FUpd
import NoStepIndex.Fixpoint.BIFix
import Iris.ProgramLogic.Language

/-! # The step functional, the closed weakest precondition and total correctness

This file is the layer below the weakest precondition of the development, `gwp` and its
abbreviation `pwp` (`NoStepIndex/Program/WeakestPre.lean`), which proofs use. It contains:

* the step functional `wpPre S d` over a domain `S` of invariant names at a decoder `d`
  (`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §5, and
  `docs/positive-recursion-and-wp-inside-invariants.md`, §1 and §6): the step functional of
  Iris's weakest precondition with every later modality dropped. `WeakestPre.lean` uses it for
  the steps of the program, with its monotonicity in the world (`wpPre_mono_world`) and its laws
  for any fixed point and any pre-fixed point (`wpPre_fp_*`);
* `cwp S d E e Φ`, its *greatest* fixed point: the internal closed weakest precondition for
  which adequacy is proved (`NoStepIndex/Program/Adequacy.lean`,
  `NoStepIndex/Tower/Adequacy.lean`). It is `pwp` against the empty interface at the empty
  hypothesis (`pwp_empty`), and only the rules that adequacy and that identification need are
  stated for it, among them one-step preservation (`cwp_step_inv`);
* `twp S d E e Φ`, its *least* fixed point: the weakest precondition for total correctness,
  with its rules (including reuse over a larger domain, `twp_lift_domain` and
  `twp_mono_domain`, the "theorem of reuse under extension" that note 1, §5 asks of a program
  logic), and it gives `cwp` (`twp_cwp`); its adequacy is in
  `NoStepIndex/Program/TotalAdequacy.lean` and `NoStepIndex/Tower/Adequacy.lean`.

Iris's guarded recursion and Löb induction are replaced by the Knaster–Tarski principles of
`Fixpoint/BIFix.lean`: coinduction for `cwp` and induction for `twp`. Masks are relative to the
domain: forked threads run at the mask `S`, the whole domain.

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
a family `cwp` indexed by a mask, an expression and a postcondition. A value runs the masked
update into its postcondition. A non-value is reducible in every state allowed by the state
interpretation, and after any step the family holds of the reduct at the same mask and of every
forked thread at the mask `S` (masks are relative to the domain). -/
def wpPre (S : NSet Nm) (d : K → PROP) (cwp : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) =>
    match toVal e with
    | some v => fupd S d E E (Φ v)
    | none => iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
        iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
          fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ cwp (E, e₂, Φ) ∗
            [∗list] ef ∈ efs, cwp (S, ef, forkPost))))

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
theorem wpPre_mono : Mono (wpPre (Expr := Expr) S d) := by
  intro X Y hXY ⟨E, e, Φ⟩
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

/-- Monotonicity of the step functional in its world: the domain and the decoder may change as
long as every masked update of the first is one of the second (`hfupd`), the mask may grow
(`hE`), and the family may change as long as the reduct (`hW`, at the old and the new mask) and
the forked threads (`hfork`, at the old and the new domain) are carried over. -/
theorem wpPre_mono_world {S' : NSet Nm} {d' : K → PROP}
    {W' : NSet Nm × Expr × (Val → PROP) → PROP} {E' : NSet Nm}
    (hfupd : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P)
    (hE : NSet.Subset E E') (hW : ∀ e Φ, W (E, e, Φ) ⊢ W' (E', e, Φ))
    (hfork : ∀ e Φ, W (S, e, Φ) ⊢ W' (S', e, Φ)) :
    wpPre S d W (E, e, Φ) ⊢ wpPre S' d' W' (E', e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact (hfupd _ _ _).trans (fupd_mask_mono hE)
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    iintro H %σ HSI
    ihave H := H $$ HSI
    ihave H := hfupd _ _ _ $$ H
    imod fupd_mask_subseteq (S := S') (d := d') hE with Hclose
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    ihave H := hfupd _ _ _ $$ H
    imod H with ⟨HSI, H, Hefs⟩
    imod Hclose
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · iapply hW
      iexact H
    · iapply bigSepL_mono fun _ => hfork _ _
      iexact Hefs

end wpPre

/-! ## Rules of any fixed point

The rules that only unfold the weakest precondition hold of any fixed point `W` of the step
functional; they are proved once here, for `cwp` and `twp` alike. -/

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

/-! ### Rules of any pre-fixed point

The rules that only fold the step functional hold of any family `W` with `wpPre S d W a ⊢ W a`:
of `twp`, and also of the weakest precondition with an interface
(`gwp`, `NoStepIndex/Program/WeakestPre.lean`), which is not a fixed point of `wpPre`. -/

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
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E) with Hclose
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

/-- A pure, deterministic step that forks no thread, for a pre-fixed point. -/
theorem wpPre_fp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (W (E, e₂, Φ)) ⊢ W (E, e₁, Φ) := by
  refine Entails.trans ?_ (wpPre_fp_fold_none hW (toVal_none_of_reducible (hsafe default)))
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

/-- A pure step, for a pre-fixed point. -/
theorem wpPre_fp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    W (E, e₂, Φ) ⊢ W (E, e₁, Φ) :=
  fupd_intro.trans <| wpPre_fp_lift_pure_det_step hW
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

/-- A sequence of pure steps, for a pre-fixed point. -/
theorem wpPre_fp_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n] e₂) :
    W (E, e₂, Φ) ⊢ W (E, e₁, Φ) := by
  induction hpure with
  | rfl => exact .rfl
  | tail _ _ hlast ih => exact (wpPre_fp_pure_step hW hlast).trans ih

end preFixedPoint

/-! ## The closed weakest precondition: the greatest fixed point

`cwp` is the plain greatest fixed point of the step functional: the closed weakest precondition
for which adequacy is proved (`NoStepIndex/Program/Adequacy.lean`). It is `pwp` against the empty
interface at the empty hypothesis (`pwp_empty`, in `NoStepIndex/Program/WeakestPre.lean`), and
proofs use `pwp`; only the rules that adequacy and that identification need are stated here. -/

/-- The closed weakest precondition over the domain `S` at the decoder `d`: the greatest fixed
point of the step functional. -/
def cwp (S : NSet Nm) (d : K → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  gfp (wpPre S d) (E, e, Φ)

section cwp

variable {E E₁ E₂ : NSet Nm} {e e₂ : Expr} {v : Val} {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- `cwp` is a fixed point of the step functional. -/
theorem cwp_unfold :
    cwp S d E e Φ ⊣⊢ wpPre S d (fun a => cwp S d a.1 a.2.1 a.2.2) (E, e, Φ) :=
  gfp_unfold wpPre_mono _

omit [BIAffine PROP] in
/-- Coinduction: a family that is a post-fixed point of the step functional is below `cwp`. -/
theorem cwp_coind {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, X a ⊢ wpPre S d X a) : X (E, e, Φ) ⊢ cwp S d E e Φ :=
  gfp_coind h _

omit [BIAffine PROP] in
/-- Unfolding `cwp` at a non-value. -/
theorem cwp_of_toVal_none (h : toVal e = none) :
    cwp S d E e Φ ⊣⊢ iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ cwp S d E e₂ Φ ∗
          [∗list] ef ∈ efs, cwp S d S ef forkPost))) :=
  cwp_unfold.trans (.of_eq (wpPre_of_toVal_none h))

omit [BIAffine PROP] in
/-- At a value, `cwp` gives the postcondition after a masked update. -/
theorem cwp_value_inv : cwp S d E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) :=
  cwp_unfold.1.trans (BiEntails.of_eq (wpPre_of_toVal_some (toVal_coe v))).1

/-- For an atomic expression, the masks may change around it. -/
theorem cwp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (cwp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) ⊢ cwp S d E₁ e Φ :=
  wpPre_fp_atomic (fun _ => gfp_unfold wpPre_mono _)

/-- One-step preservation: a step of the expression preserves the weakest precondition, with
the forked threads' weakest preconditions at the mask `S`. -/
theorem cwp_step_inv {σ σ₂ : State} {obs : List Obs} {efs : List Expr}
    (hstep : (e, σ) -<obs>-> (e₂, σ₂, efs)) :
    stateInterp σ ∗ cwp S d E e Φ ⊢ fupd S d E E iprop(stateInterp σ₂ ∗ cwp S d E e₂ Φ ∗
      [∗list] ef ∈ efs, cwp S d S ef forkPost) :=
  wpPre_fp_step_inv (fun _ => gfp_unfold wpPre_mono _) hstep

end cwp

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
  wpPre_fp_lift_pure_det_step (fun _ => (lfp_unfold wpPre_mono _).2) hsafe hdet

/-- A pure step. -/
theorem twp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    twp S d E e₂ Φ ⊢ twp S d E e₁ Φ :=
  wpPre_fp_pure_step (fun _ => (lfp_unfold wpPre_mono _).2) hpure

/-- A sequence of pure steps, as given by an instance of `PureExec`. -/
theorem twp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ n e₁ e₂]
    (hφ : φ) : twp S d E e₂ Φ ⊢ twp S d E e₁ Φ :=
  wpPre_fp_pure_steps (fun _ => (lfp_unfold wpPre_mono _).2) (h.pureExec hφ)

omit [BIAffine PROP] in
/-- Total correctness implies partial correctness. -/
theorem twp_cwp : twp S d E e Φ ⊢ cwp S d E e Φ :=
  lfp_le_gfp wpPre_mono _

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
      imod fupd_mask_subseteq (S := S) (d := d) hE with Hclose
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
      · iapply bigSepL_and_elim_r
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
      · iapply bigSepL_and_elim_r
        iexact Hefs
  iintro H
  ihave H := key $$ H
  iapply H
  iintro %v H'
  iexact H'

/-- Reuse over a larger domain for `twp`. -/
theorem twp_lift_domain {T F : NSet Nm} (hST : NSet.Disjoint S T) (hEF : NSet.Disjoint E F) :
    twp S d E e Φ ⊢ twp (NSet.union S T) d (NSet.union E F) e Φ := by
  have key : twp S d E e Φ ⊢ iprop(∀ F, ⌜NSet.Disjoint E F⌝ -∗
      twp (NSet.union S T) d (NSet.union E F) e Φ) := by
    refine twp_ind (X := fun (a : NSet Nm × Expr × (Val → PROP)) =>
      iprop(∀ (F : NSet Nm), ⌜NSet.Disjoint a.1 F⌝ -∗
        twp (NSet.union S T) d (NSet.union a.1 F) a.2.1 a.2.2)) ?_
    have hforks : ∀ efs : List Expr, ([∗list] ef ∈ efs, iprop(∀ F, ⌜NSet.Disjoint S F⌝ -∗
        twp (NSet.union S T) d (NSet.union S F) ef forkPost)) ⊢
        [∗list] ef ∈ efs, twp (NSet.union S T) d (NSet.union S T) ef forkPost :=
      fun _ => bigSepL_mono fun _ => by
        iintro H
        iapply H
        ipureintro; exact hST
    rintro ⟨E, e, Φ⟩
    cases h : toVal e with
    | some v =>
      rw [wpPre_of_toVal_some h]
      iintro H %F %hEF
      iapply (twp_of_toVal_some h).2
      iapply fupd_lift (T := T) hST hEF
      iexact H
    | none =>
      rw [wpPre_of_toVal_none h]
      iintro H %F %hEF
      iapply (twp_of_toVal_none h).2
      iintro %σ HSI
      ihave H := H $$ HSI
      imod fupd_lift_eq (T := T) hST hEF rfl (NSet.empty_union F) $$ H with ⟨%hred, H⟩
      imod fupd_mask_subseteq (S := NSet.union S T) (d := d) (NSet.empty_subset F) with Hclose
      imodintro
      isplitr
      · ipureintro; exact hred
      iintro %obs %e₂ %σ₂ %efs %hstep
      imod Hclose
      ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
      imod fupd_lift_eq (T := T) hST (NSet.disjoint_empty_left F) (NSet.empty_union F) rfl $$ H
        with ⟨HSI, H, Hefs⟩
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [H]
      · iapply H
        ipureintro; exact hEF
      · iapply hforks
        iexact Hefs
  iintro H
  ihave H := key $$ H
  iapply H
  ipureintro; exact hEF

/-- Reuse over a larger domain for `twp`, with `F ⊆ T` and `E ⊆ S`. -/
theorem twp_lift_domain_of_subset {T F : NSet Nm} (hST : NSet.Disjoint S T)
    (hES : NSet.Subset E S) (hFT : NSet.Subset F T) :
    twp S d E e Φ ⊢ twp (NSet.union S T) d (NSet.union E F) e Φ :=
  twp_lift_domain hST ((hST.mono_left hES).mono_right hFT)

/-- Reuse over a larger domain for `twp`, with the mask unchanged. -/
theorem twp_lift_domain_mask {T : NSet Nm} (hST : NSet.Disjoint S T) :
    twp S d E e Φ ⊢ twp (NSet.union S T) d E e Φ := by
  have h := twp_lift_domain (d := d) (E := E) (e := e) (Φ := Φ) hST (NSet.disjoint_empty E)
  rwa [NSet.union_empty] at h

variable {S' : NSet Nm} in
/-- A total weakest precondition over a domain is one over any larger domain. -/
theorem twp_mono_domain {E : NSet Nm} {e : Expr} {Φ : Val → PROP} (h : NSet.Subset S S') :
    twp S d E e Φ ⊢ twp S' d E e Φ := by
  have := twp_lift_domain_mask (d := d) (E := E) (e := e) (Φ := Φ) (T := NSet.diff S' S)
    (S := S) NSet.disjoint_diff_right
  rwa [NSet.union_diff_of_subset h] at this

end twpInd

end NoStepIndex
