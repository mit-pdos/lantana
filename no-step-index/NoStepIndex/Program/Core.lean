import NoStepIndex.Inv.FUpd
import NoStepIndex.Fixpoint.BIFix
import Iris.ProgramLogic.Language

/-! # The step functional and the closed weakest preconditions (implementation layer)

This file is the implementation layer of the program logic. Proofs use `pwp S d J X E e Φ`, the
weakest precondition against an interface with a coinduction hypothesis, of
`NoStepIndex/Program/WeakestPre.lean`, and the total `twp` defined here. The closed partial
weakest precondition `cwp` of this file is `pwp` against the empty interface at the empty
hypothesis (`pwp_empty`); it is kept for the proofs of adequacy
(`NoStepIndex/Program/Adequacy.lean`) and is not meant to be used directly. What
`WeakestPre.lean` shares with this file is the step functional `wpPre`, its monotonicity in the
world (`wpPre_mono_world`) and its laws for any pre-fixed point (`wpPre_fp_*`).

The weakest precondition over a domain `S` of invariant names at a decoder `d`
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §5, and
`docs/positive-recursion-and-wp-inside-invariants.md`, §1 and §6). It is a fixed point of the
step functional `wpPre S d`, which is the step functional of Iris's weakest precondition with
every later modality dropped:

* `cwp S d E e Φ`, partial correctness, is the *greatest* fixed point (a coinductive definition);
* `twp S d E e Φ`, total correctness, is the *least* fixed point (an inductive definition).

Iris's guarded recursion and Löb induction are replaced by the Knaster–Tarski principles of
`Fixpoint/BIFix.lean`: coinduction for `cwp` and induction for `twp`. Masks are relative to the
domain: forked threads run at the mask `S`, the whole domain.

The languages are Iris-Lean's (`Iris.ProgramLogic.Language`), with its evaluation contexts
(`Language.Context`), atomicity (`Language.Atomic`) and pure steps. The state interpretation
and the postcondition of forked threads are the fields of the class `ProgramG`.

Besides the rules of Iris's weakest precondition, two rules are specific to this development:
one-step preservation (`cwp_step_inv`) and reuse over a larger domain (`cwp_lift_domain`, and
`cwp_mono_domain`, `twp_mono_domain` for any larger domain), the "theorem of reuse under
extension" that note 1, §5 asks of a program logic.

For recursive programs, the parameterized weakest precondition `cpwp S d X` (at the end of the
file) is the greatest fixed point in which the coinduction hypothesis `X` may be used after a
step; `cwp_pcoind` proves `cwp` from `X` when every configuration of `X` reaches `X` again after a
step (`cpwp`), with the rules of `cwp` lifted to `cpwp` (`cpwp_bind`, `cpwp_value`, `cwp_cpwp`).
This is the role Löb induction plays for a recursive function in Iris. -/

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
of `cwp` and `twp`, and also of the weakest precondition with an interface
(`NoStepIndex/Program/WeakestPre.lean`), which is not a fixed point of `wpPre`. -/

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

/-! ## Partial correctness: the greatest fixed point -/

/-- The weakest precondition for partial correctness over the domain `S` at the decoder `d`: the
greatest fixed point of the step functional. -/
def cwp (S : NSet Nm) (d : K → PROP) (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  gfp (wpPre S d) (E, e, Φ)

section cwp

variable {E E₁ E₂ : NSet Nm} {e e₁ e₂ : Expr} {v : Val} {Φ Ψ : Val → PROP} {P R : PROP}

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
/-- Strong coinduction: the candidate may fall back on `cwp` itself. -/
theorem cwp_coind_strong {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, X a ⊢ wpPre S d (fun a => iprop(X a ∨ cwp S d a.1 a.2.1 a.2.2)) a) :
    X (E, e, Φ) ⊢ cwp S d E e Φ :=
  gfp_coind_strong wpPre_mono h _

omit [BIAffine PROP] in
/-- Unfolding `cwp` at a value. -/
theorem cwp_of_toVal_some (h : toVal e = some v) : cwp S d E e Φ ⊣⊢ fupd S d E E (Φ v) :=
  wpPre_fp_of_toVal_some (fun _ => gfp_unfold wpPre_mono _) h

omit [BIAffine PROP] in
/-- Unfolding `cwp` at a non-value. -/
theorem cwp_of_toVal_none (h : toVal e = none) :
    cwp S d E e Φ ⊣⊢ iprop(∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ cwp S d E e₂ Φ ∗
          [∗list] ef ∈ efs, cwp S d S ef forkPost))) :=
  wpPre_fp_of_toVal_none (fun _ => gfp_unfold wpPre_mono _) h

omit [BIAffine PROP] in
/-- A value: `cwp` is the masked update into the postcondition. -/
theorem cwp_value_fupd : cwp S d E (ofVal v : Expr) Φ ⊣⊢ fupd S d E E (Φ v) :=
  wpPre_fp_value (fun _ => gfp_unfold wpPre_mono _)

omit [BIAffine PROP] in
/-- A value satisfies `cwp` of a postcondition that holds of it. -/
theorem cwp_value : Φ v ⊢ cwp S d E (ofVal v : Expr) Φ :=
  fupd_intro.trans cwp_value_fupd.2

omit [BIAffine PROP] in
/-- The converse of `cwp_value`. -/
theorem cwp_value_inv : cwp S d E (ofVal v : Expr) Φ ⊢ fupd S d E E (Φ v) :=
  cwp_value_fupd.1

/-- A masked update with an unchanged mask is absorbed by `cwp`. -/
theorem fupd_cwp : fupd S d E E (cwp S d E e Φ) ⊢ cwp S d E e Φ :=
  wpPre_fp_fupd (fun _ => gfp_unfold wpPre_mono _)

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

omit [BIAffine PROP] in
/-- The non-value case of the weakest precondition as an introduction rule. -/
theorem cwp_lift_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E NSet.empty
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d NSet.empty E iprop(stateInterp σ₂ ∗ cwp S d E e₂ Φ ∗
          [∗list] ef ∈ efs, cwp S d S ef forkPost))) ⊢ cwp S d E e Φ :=
  (cwp_of_toVal_none h).2

/-- A step into a value, with the masks unchanged. -/
theorem cwp_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, cwp S d S ef forkPost))) ⊢ cwp S d E e Φ :=
  wpPre_fp_lift_atomic_step (fun _ => (gfp_unfold wpPre_mono _).2) h

/-- A pure, deterministic step that forks no thread. -/
theorem cwp_lift_pure_det_step [Inhabited State] (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd S d E E (cwp S d E e₂ Φ) ⊢ cwp S d E e₁ Φ :=
  wpPre_fp_lift_pure_det_step (fun _ => (gfp_unfold wpPre_mono _).2) hsafe hdet

/-- A pure step. -/
theorem cwp_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) : cwp S d E e₂ Φ ⊢ cwp S d E e₁ Φ :=
  wpPre_fp_pure_step (fun _ => (gfp_unfold wpPre_mono _).2) hpure

/-- A sequence of pure steps, as given by an instance of `PureExec`. -/
theorem cwp_pure_exec [Inhabited State] {φ : Prop} {n : Nat} [h : PureExec φ n e₁ e₂] (hφ : φ) :
    cwp S d E e₂ Φ ⊢ cwp S d E e₁ Φ :=
  wpPre_fp_pure_steps (fun _ => (gfp_unfold wpPre_mono _).2) (h.pureExec hφ)

/-- Strong monotonicity: the mask may grow, and the postcondition is weakened through a masked
update at the larger mask. -/
theorem cwp_strong_mono (hE : NSet.Subset E₁ E₂) :
    cwp S d E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) ⊢ cwp S d E₂ e Ψ := by
  refine Entails.trans ?_ (cwp_coind_strong (X := fun a => iprop(∃ E₁ Φ, ⌜NSet.Subset E₁ a.1⌝ ∗
    cwp S d E₁ a.2.1 Φ ∗ ∀ v, Φ v -∗ fupd S d a.1 a.1 (a.2.2 v))) ?_)
  · iintro ⟨Hwp, HΦ⟩
    iexists E₁, Φ
    isplitr
    · ipureintro; exact hE
    isplitl [Hwp]
    · iexact Hwp
    · iexact HΦ
  rintro ⟨E₂, e, Ψ⟩
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h]
    iintro ⟨%E₁, %Φ, %hE, Hwp, HΦ⟩
    icases (cwp_of_toVal_some h).1 $$ Hwp with Hwp
    imod fupd_mask_mono hE $$ Hwp with Hwp
    iapply HΦ
    iexact Hwp
  | none =>
    rw [wpPre_of_toVal_none h]
    iintro ⟨%E₁, %Φ, %hE, Hwp, HΦ⟩ %σ HSI
    icases (cwp_of_toVal_none h).1 $$ Hwp with Hwp
    imod fupd_mask_subseteq (S := S) (d := d) hE with Hclose
    imod Hwp $$ HSI with ⟨%hred, Hwp⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, Hwp, Hefs⟩
    imod Hclose
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [Hwp HΦ]
    · ileft
      iexists E₁, Φ
      isplitr
      · ipureintro; exact hE
      isplitl [Hwp]
      · iexact Hwp
      · iexact HΦ
    · iapply bigSepL_or_intro_r
      iexact Hefs

/-- Monotonicity in the postcondition. -/
theorem cwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : cwp S d E e Φ ⊢ cwp S d E e Ψ := by
  iintro Hwp
  iapply cwp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iapply h
  iexact HΦ

/-- Monotonicity in the mask. -/
theorem cwp_mask_mono (hE : NSet.Subset E₁ E₂) : cwp S d E₁ e Φ ⊢ cwp S d E₂ e Φ := by
  iintro Hwp
  iapply cwp_strong_mono hE
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iexact HΦ

/-- A masked update in the postcondition is absorbed. -/
theorem cwp_fupd : cwp S d E e (fun v => fupd S d E E (Φ v)) ⊢ cwp S d E e Φ := by
  iintro Hwp
  iapply cwp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  iexact HΦ

/-- Weakening the postcondition by a wand. -/
theorem cwp_wand : cwp S d E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ cwp S d E e Ψ := by
  iintro ⟨Hwp, H⟩
  iapply cwp_strong_mono (NSet.Subset.refl E)
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  imodintro
  iapply H
  iexact HΦ

/-- Framing a resource into the postcondition (on the left). -/
theorem cwp_frame_left : R ∗ cwp S d E e Φ ⊢ cwp S d E e fun v => iprop(R ∗ Φ v) := by
  iintro ⟨HR, Hwp⟩
  iapply cwp_wand
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  isplitl [HR]
  · iexact HR
  · iexact HΦ

/-- Framing a resource into the postcondition (on the right). -/
theorem cwp_frame_right : cwp S d E e Φ ∗ R ⊢ cwp S d E e fun v => iprop(Φ v ∗ R) := by
  iintro ⟨Hwp, HR⟩
  iapply cwp_wand
  isplitl [Hwp]
  · iexact Hwp
  iintro %v HΦ
  isplitl [HΦ]
  · iexact HΦ
  · iexact HR

/-- Bind: the weakest precondition of an expression in an evaluation context, from that of the
expression with the context's weakest precondition as its postcondition. -/
theorem cwp_bind (ctx : Expr → Expr) [Context ctx] :
    cwp S d E e (fun v => cwp S d E (ctx (ofVal v)) Φ) ⊢ cwp S d E (ctx e) Φ := by
  refine Entails.trans ?_ (cwp_coind_strong (X := fun a => iprop(∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗
    cwp S d a.1 e Ψ ∗ ∀ v, Ψ v -∗ cwp S d a.1 (ctx (ofVal v)) a.2.2)) ?_)
  · iintro Hwp
    iexists e, _
    isplitr
    · ipureintro; rfl
    isplitl [Hwp]
    · iexact Hwp
    iintro %v H
    iexact H
  rintro ⟨E, e', Φ⟩
  iintro ⟨%e, %Ψ, %he, Hwp, HK⟩
  subst he
  cases h : toVal e with
  | some v =>
    obtain rfl := coe_of_toVal_eq_some h
    iapply fupd_wpPre
    icases cwp_value_inv $$ Hwp with Hwp
    imod Hwp
    imodintro
    iapply wpPre_mono (fun _ => or_intro_r)
    iapply cwp_unfold.1
    iapply HK
    iexact Hwp
  | none =>
    rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill h)]
    iintro %σ HSI
    icases (cwp_of_toVal_none h).1 $$ Hwp with Hwp
    imod Hwp $$ HSI with ⟨%hred, Hwp⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
    imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, Hwp, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [Hwp HK]
    · ileft
      iexists e₂, Ψ
      isplitr
      · ipureintro; rfl
      isplitl [Hwp]
      · iexact Hwp
      · iexact HK
    · iapply bigSepL_or_intro_r
      iexact Hefs

/-- Reuse over a larger domain (note 1, §5): a weakest precondition over the domain `S` is one
over any disjoint enlargement `S ∪ T`, with any mask `F` disjoint from `E` framed. Forked threads
go from the mask `S` to the mask `S ∪ T`. -/
theorem cwp_lift_domain {T F : NSet Nm} (hST : NSet.Disjoint S T) (hEF : NSet.Disjoint E F) :
    cwp S d E e Φ ⊢ cwp (NSet.union S T) d (NSet.union E F) e Φ := by
  refine Entails.trans ?_ (cwp_coind (S := NSet.union S T) (X := fun a => iprop(∃ E F,
    ⌜a.1 = NSet.union E F ∧ NSet.Disjoint E F⌝ ∗ cwp S d E a.2.1 a.2.2)) ?_)
  · iintro Hwp
    iexists E, F
    isplitr
    · ipureintro; exact ⟨rfl, hEF⟩
    · iexact Hwp
  have hforks : ∀ efs : List Expr, ([∗list] ef ∈ efs, cwp S d S ef forkPost) ⊢
      [∗list] ef ∈ efs, iprop(∃ E F, ⌜NSet.union S T = NSet.union E F ∧ NSet.Disjoint E F⌝ ∗
        cwp S d E ef forkPost) := fun _ => bigSepL_mono fun _ => by
    iintro H
    iexists S, T
    isplitr
    · ipureintro; exact ⟨rfl, hST⟩
    · iexact H
  rintro ⟨E', e, Φ⟩
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h]
    iintro ⟨%E, %F, %hE, Hwp⟩
    obtain ⟨rfl, hEF⟩ := hE
    iapply fupd_lift (T := T) hST hEF
    iapply (cwp_of_toVal_some h).1
    iexact Hwp
  | none =>
    rw [wpPre_of_toVal_none h]
    iintro ⟨%E, %F, %hE, Hwp⟩ %σ HSI
    obtain ⟨rfl, hEF⟩ := hE
    icases (cwp_of_toVal_none h).1 $$ Hwp with Hwp
    ihave Hwp := Hwp $$ HSI
    imod fupd_lift_eq (T := T) hST hEF rfl (NSet.empty_union F) $$ Hwp with ⟨%hred, Hwp⟩
    imod fupd_mask_subseteq (S := NSet.union S T) (d := d) (NSet.empty_subset F) with Hclose
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod Hclose
    ihave Hwp := Hwp $$ %obs %e₂ %σ₂ %efs %hstep
    imod fupd_lift_eq (T := T) hST (NSet.disjoint_empty_left F) (NSet.empty_union F) rfl $$ Hwp
      with ⟨HSI, Hwp, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [Hwp]
    · iexists E, F
      isplitr
      · ipureintro; exact ⟨rfl, hEF⟩
      · iexact Hwp
    · iapply hforks
      iexact Hefs

/-- Reuse over a larger domain, with the framed mask `F` in the added part `T` of the domain and
the mask `E` in `S`. -/
theorem cwp_lift_domain_of_subset {T F : NSet Nm} (hST : NSet.Disjoint S T)
    (hES : NSet.Subset E S) (hFT : NSet.Subset F T) :
    cwp S d E e Φ ⊢ cwp (NSet.union S T) d (NSet.union E F) e Φ :=
  cwp_lift_domain hST ((hST.mono_left hES).mono_right hFT)

/-- Reuse over a larger domain with the mask unchanged. -/
theorem cwp_lift_domain_mask {T : NSet Nm} (hST : NSet.Disjoint S T) :
    cwp S d E e Φ ⊢ cwp (NSet.union S T) d E e Φ := by
  have h := cwp_lift_domain (d := d) (E := E) (e := e) (Φ := Φ) hST (NSet.disjoint_empty E)
  rwa [NSet.union_empty] at h

variable {S' : NSet Nm} in
/-- A weakest precondition over a domain is one over any larger domain. -/
theorem cwp_mono_domain {E : NSet Nm} {e : Expr} {Φ : Val → PROP} (h : NSet.Subset S S') :
    cwp S d E e Φ ⊢ cwp S' d E e Φ := by
  have := cwp_lift_domain_mask (d := d) (E := E) (e := e) (Φ := Φ) (T := NSet.diff S' S)
    (S := S) NSet.disjoint_diff_right
  rwa [NSet.union_diff_of_subset h] at this

end cwp

/-! ### Proof-mode instances for `cwp` -/

section wpProofMode

variable {E E₁ E₂ : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- `imod` on a masked update with an unchanged mask in a `cwp` goal at that mask. -/
instance (priority := high) elimModal_fupd_cwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (cwp S d E e Φ) (cwp S d E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_cwp

/-- `imod` on a basic update in a `cwp` goal. -/
instance elimModal_bupd_cwp (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false iprop(|==> P) P (cwp S d E e Φ) (cwp S d E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_cwp

/-- `imod` on a mask-changing masked update in a `cwp` goal of an atomic expression: the goal's
mask becomes the update's final mask, and the postcondition restores the original mask. -/
instance elimModal_fupd_cwp_atomic (p : Bool) (io : InOut) (P : PROP) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd S d E₁ E₂ P) P
      (cwp S d E₁ e Φ) (cwp S d E₂ e fun v => fupd S d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (by haveI := h; exact cwp_atomic)

/-- `ihave`/`ispecialize` with a `>` pattern in a `cwp` goal. -/
instance addModal_fupd_cwp (P : PROP) : AddModal (fupd S d E E P) P (cwp S d E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_cwp

end wpProofMode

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

/-! ## Parameterized coinduction: the coinduction hypothesis after a step

Iris proves the specification of a recursive function by Löb induction: the specification of a
recursive call may be assumed *later*, after the function has taken a step. Without a later,
plain coinduction (`cwp_coind`) asks for a family closed under single steps, so that every
intermediate configuration of the function's body must be listed in it. The parameterized
weakest precondition `cpwp S d X` (parameterized coinduction, after Hur, Neis, Dreyer and
Vafeiadis; `pgfp` in `NoStepIndex/Fixpoint/Lattice.lean`) is a weakest precondition that, after
any step, may conclude with the family `X` instead of continuing: `X` is the coinduction
hypothesis, available after a step as Löb's hypothesis is available later.

* `cwp_pcoind` (accumulation): if every configuration of `X` satisfies `cpwp S d X`, every
  configuration of `X` satisfies `cwp`. It is proved by `cwp_coind`.
* `cpwp` has the rules a proof steps through: values (`cpwp_value`), masked updates (`fupd_cpwp`),
  `cwp` itself (`cwp_cpwp`; conversely, `cpwp` at the hypothesis `cwp` is `cwp`, `cpwp_cwp`), and
  bind with a `cwp` inside (`cpwp_bind`), which is how an atomic operation in an evaluation
  context is
  verified with the rules of `cwp`. Pure steps, into `cpwp` or into the hypothesis `X`, are in
  `NoStepIndex/Program/HeapLang.lean` (`cpwp_pure_reshape`, `cpwp_pure_reshape_coind`,
  `cpwp_rec_reshape_coind`). -/

section cpwp

/-- The parameterized weakest precondition over the domain `S` at the decoder `d`, with the
coinduction hypothesis `X`: the greatest fixed point of the step functional in which every step
may end in `X` instead of continuing. -/
def cpwp (S : NSet Nm) (d : K → PROP) (X : NSet Nm × Expr × (Val → PROP) → PROP)
    (E : NSet Nm) (e : Expr) (Φ : Val → PROP) : PROP :=
  gfp (fun W => wpPre S d fun a => iprop(X a ∨ W a)) (E, e, Φ)

variable {X : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {v : Val}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The operator of `cpwp` is monotone. -/
theorem cpwpPre_mono : Mono (fun W => wpPre (Expr := Expr) S d fun a => iprop(X a ∨ W a)) :=
  fun _ _ h => wpPre_mono fun a => or_mono .rfl (h a)

omit [BIAffine PROP] in
/-- `cpwp` is a fixed point of its operator: one step of the step functional, into `X` or into
`cpwp`. -/
theorem cpwp_unfold :
    cpwp S d X E e Φ ⊣⊢ wpPre S d (fun a => iprop(X a ∨ cpwp S d X a.1 a.2.1 a.2.2)) (E, e, Φ) :=
  gfp_unfold cpwpPre_mono _

omit [BIAffine PROP] in
/-- Accumulation, the principle of parameterized coinduction: if every configuration of `X`
satisfies `cpwp S d X`, that is, reaches `X` again after at least one step, then every
configuration of `X` satisfies `cwp`. -/
theorem cwp_pcoind (h : ∀ a, X a ⊢ cpwp S d X a.1 a.2.1 a.2.2) : X (E, e, Φ) ⊢ cwp S d E e Φ :=
  or_intro_l.trans <| cwp_coind (X := fun a => iprop(X a ∨ cpwp S d X a.1 a.2.1 a.2.2))
    fun a => or_elim ((h a).trans cpwp_unfold.1) cpwp_unfold.1

omit [BIAffine PROP] in
/-- `cwp` is a parameterized weakest precondition for every hypothesis `X`. -/
theorem cwp_cpwp : cwp S d E e Φ ⊢ cpwp S d X E e Φ :=
  gfp_mono wpPre_mono (fun _ a => wpPre_mono (fun _ => or_intro_r) a) _

omit [BIAffine PROP] in
/-- `cpwp` with `cwp` itself as the coinduction hypothesis is `cwp` (strong coinduction): a contract
stated with `cpwp` for every hypothesis is used as a plain `cwp` by taking the hypothesis to be
`cwp`. -/
theorem cpwp_cwp : cpwp S d (fun a => cwp S d a.1 a.2.1 a.2.2) E e Φ ⊢ cwp S d E e Φ :=
  cwp_coind_strong (X := fun a => cpwp S d (fun a => cwp S d a.1 a.2.1 a.2.2) a.1 a.2.1 a.2.2)
    (fun ⟨_, _, _⟩ => cpwp_unfold.1.trans (wpPre_mono (fun _ => or_symm) _))

omit [BIAffine PROP] in
/-- A value: `cpwp` is the masked update into the postcondition. -/
theorem cpwp_value_fupd : cpwp S d X E (ofVal v : Expr) Φ ⊣⊢ fupd S d E E (Φ v) :=
  cpwp_unfold.trans (.of_eq (wpPre_of_toVal_some (toVal_coe v)))

omit [BIAffine PROP] in
/-- A value satisfies `cpwp` of a postcondition that holds of it. -/
theorem cpwp_value : Φ v ⊢ cpwp S d X E (ofVal v : Expr) Φ :=
  fupd_intro.trans cpwp_value_fupd.2

/-- A masked update with an unchanged mask is absorbed by `cpwp`. -/
theorem fupd_cpwp : fupd S d E E (cpwp S d X E e Φ) ⊢ cpwp S d X E e Φ :=
  ((fupd_mono cpwp_unfold.1).trans fupd_wpPre).trans cpwp_unfold.2

omit [BIAffine PROP] in
/-- A step of the step functional into `cpwp` is in `cpwp`. -/
theorem wpPre_cpwp :
    wpPre S d (fun a => cpwp S d X a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ cpwp S d X E e Φ :=
  (wpPre_mono (fun _ => or_intro_r) _).trans cpwp_unfold.2

omit [BIAffine PROP] in
/-- A step of the step functional into the coinduction hypothesis `X` is in `cpwp`. -/
theorem wpPre_cpwp_coind : wpPre S d X (E, e, Φ) ⊢ cpwp S d X E e Φ :=
  (wpPre_mono (fun _ => or_intro_l) _).trans cpwp_unfold.2

omit [BIAffine PROP] in
/-- Coinduction for `cpwp`, in the strong form: a family `Y` whose configurations take a step
into `X`, `Y` or `cpwp` is below `cpwp`. -/
theorem cpwp_coind {Y : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, Y a ⊢
      wpPre S d (fun a => iprop(X a ∨ (Y a ∨ cpwp S d X a.1 a.2.1 a.2.2))) a) :
    Y (E, e, Φ) ⊢ cpwp S d X E e Φ :=
  gfp_coind_strong cpwpPre_mono h _

/-- Bind with a weakest precondition inside: an expression in an evaluation context satisfies
`cpwp` if the expression satisfies `cwp` with the context's `cpwp` as its postcondition. (The
hypothesis `X` is reached in the context, once the inner expression is a value.) -/
theorem cpwp_bind (ctx : Expr → Expr) [Context ctx] :
    cwp S d E e (fun v => cpwp S d X E (ctx (ofVal v)) Φ) ⊢ cpwp S d X E (ctx e) Φ := by
  refine Entails.trans ?_ (cpwp_coind (Y := fun a => iprop(∃ e Ψ, ⌜a.2.1 = ctx e⌝ ∗
    cwp S d a.1 e Ψ ∗ ∀ v, Ψ v -∗ cpwp S d X a.1 (ctx (ofVal v)) a.2.2)) ?_)
  · iintro Hwp
    iexists e, _
    isplitr
    · ipureintro; rfl
    isplitl [Hwp]
    · iexact Hwp
    iintro %v H
    iexact H
  rintro ⟨E, e', Φ⟩
  iintro ⟨%e, %Ψ, %he, Hwp, HK⟩
  subst he
  cases h : toVal e with
  | some v =>
    obtain rfl := coe_of_toVal_eq_some h
    iapply fupd_wpPre
    icases cwp_value_inv $$ Hwp with Hwp
    imod Hwp
    imodintro
    iapply wpPre_mono (fun _ => or_mono .rfl or_intro_r)
    iapply cpwp_unfold.1
    iapply HK
    iexact Hwp
  | none =>
    rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill h)]
    iintro %σ HSI
    icases (cwp_of_toVal_none h).1 $$ Hwp with Hwp
    imod Hwp $$ HSI with ⟨%hred, Hwp⟩
    imodintro
    isplitr
    · ipureintro; exact Context.reducible_fill ctx hred
    iintro %obs %e₂' %σ₂ %efs %hstep
    obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv h hstep
    imod Hwp $$ %obs %e₂ %σ₂ %efs %hstep' with ⟨HSI, Hwp, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [Hwp HK]
    · iright
      ileft
      iexists e₂, Ψ
      isplitr
      · ipureintro; rfl
      isplitl [Hwp]
      · iexact Hwp
      · iexact HK
    · iapply BigSepL.bigSepL_mono fun _ => (cwp_cpwp (X := X)).trans (or_intro_r.trans or_intro_r)
      iexact Hefs

end cpwp

end NoStepIndex
