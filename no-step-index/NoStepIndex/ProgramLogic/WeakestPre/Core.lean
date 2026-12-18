module

public import NoStepIndex.ProgramLogic.IProp
public import NoStepIndex.Model.Inv.FUpd
public import NoStepIndex.Model.Order.Lattice
public import Iris.ProgramLogic.Language

/-! # The step functional

The step functional `wpPre β d` of the weakest precondition under the bound `β` at the decoder
`d`: the step functional of Iris's weakest precondition with every later modality dropped, whose
masked updates are under `β` (`fupd`, `Model/Inv/FUpd.lean`). The logic is `iProp B GF`
(`ProgramLogic/IProp.lean`), with the ghost state of invariants (`InvIn GF U`); the configurations
(`Conf`) and the program parameters (`ProgramG`) are over the base `B` and the ghost state `GF`.
The weakest
preconditions `gwp` (`ProgramLogic/WeakestPre/WeakestPre.lean`) and `twp`
(`ProgramLogic/WeakestPre/TotalWeakestPre.lean`) are built on it, and the rules proved here for any
fixed point or pre-fixed point hold of both. Guarded recursion and Löb induction become the
Knaster–Tarski principles of `Model/Order/Lattice.lean`: induction for `twp`, coinduction for
`gwp`. A mask is a set of names and the full mask is `NSet.univ` under every bound: a forked thread
runs at the full mask, as in Iris. The languages are Iris-Lean's (`Iris.ProgramLogic.Language`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode BigSepL Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)

/-- The state interpretation and the postcondition of forked threads. -/
class ProgramG (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)]
    (State Val : outParam (Type _)) where
  /-- The interpretation of a physical state. -/
  stateInterp : State → iProp B GF
  /-- The postcondition of forked threads. -/
  forkPost : Val → iProp B GF

export ProgramG (stateInterp forkPost)

/-- A configuration of the weakest precondition: a mask, an expression and a postcondition. The
weakest preconditions, their step and their coinduction hypotheses are families of
configurations. -/
abbrev Conf (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)] (Expr Val : Type _) :
    Type _ :=
  NSet Name × Expr × (Val → iProp B GF)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val]

/-! ## The step functional -/

/-- The step functional of the weakest precondition under the bound `β` at the decoder `d`, for a
family `W` of configurations. A value runs the masked update into its postcondition; a non-value
is reducible in every state of the state interpretation, and after any step `W` holds of the
reduct at the same mask and of every forked thread at the full mask. -/
def wpPre (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF
  | (E, e, Φ) =>
    match toVal e with
    | some v => fupd β d E E (Φ v)
    | none => iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
        iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
          fupd β d ∅ E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
            [∗list] ef ∈ efs, W (NSet.univ, ef, forkPost))))

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}

section wpPre

variable {W : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr} {v : Val}
  {Φ : Val → iProp B GF}

theorem wpPre_of_toVal_some (h : toVal e = some v) :
    wpPre β d W (E, e, Φ) = fupd β d E E (Φ v) := by
  simp only [wpPre, h]

theorem wpPre_of_toVal_none (h : toVal e = none) :
    wpPre β d W (E, e, Φ) = iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, W (NSet.univ, ef, forkPost)))) := by
  simp only [wpPre, h]

theorem wpPre_monotone : Lattice.Monotone (wpPre (Expr := Expr) β d) := by
  intro W W' hW ⟨E, e, Φ⟩
  change wpPre β d W (E, e, Φ) ⊢ wpPre β d W' (E, e, Φ)
  cases h : toVal e with
  | some v => rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h]
    exact forall_mono fun σ => wand_mono_right <| fupd_mono <| sep_mono_right <|
      forall_mono fun obs => forall_mono fun e₂ => forall_mono fun σ₂ => forall_mono fun efs =>
        wand_mono_right <| fupd_mono <| sep_mono_right <| sep_mono (hW _) <|
          bigSepL_mono fun _ => hW _

theorem fupd_wpPre : fupd β d E E (wpPre β d W (E, e, Φ)) ⊢ wpPre β d W (E, e, Φ) := by
  cases h : toVal e with
  | some v => rw [wpPre_of_toVal_some h]; exact fupd_trans
  | none =>
    rw [wpPre_of_toVal_none h]
    iintro H %σ HSI
    imod H
    iapply H $$ HSI

/-! ## Evaluation contexts and pure steps -/

/-- The empty evaluation context `fun e => e`: at it a rule about `ctx e` is about `e`, with no
unfolding. -/
instance context_id : Context (fun e : Expr => e) := instContext_id

theorem context_comp {ctx₁ ctx₂ : Expr → Expr} (h₁ : Context ctx₁) (h₂ : Context ctx₂) :
    Context (fun e => ctx₁ (ctx₂ e)) where
  toVal_eq_none_fill h := h₁.toVal_eq_none_fill (h₂.toVal_eq_none_fill h)
  primStep_fill h := h₁.primStep_fill (h₂.primStep_fill h)
  primStep_fill_inv h hstep := by
    obtain ⟨e₂, rfl, hstep₂⟩ := h₁.primStep_fill_inv (h₂.toVal_eq_none_fill h) hstep
    obtain ⟨e₃, rfl, hstep₃⟩ := h₂.primStep_fill_inv h hstep₂
    exact ⟨e₃, rfl, hstep₃⟩

/-- A step of the program under an evaluation context, at a larger mask, under `β'` and at `d'`,
with a frame `R`: the masked updates under `β` at `d` are ones under `β'` at `d'` (`hfupd`), each
reduct with the frame is carried to the reduct in the context at `E'` (`hW`), and the forked
threads are carried over (`hfork`). It is bind of a step of the program (`R` the continuation) and,
at the empty context, its weakening (`R` weakens the postcondition). -/
theorem wpPre_bind (ctx : Expr → Expr) [Context ctx] {β' : Bound Ordinal.{0}}
    {d' : Label Ordinal.{0} B GF U → iProp B GF} {E' : NSet Name}
    {W' : Conf B GF Expr Val → iProp B GF} {Ψ : Val → iProp B GF} {R : iProp B GF}
    (hfupd : ∀ (E₁ E₂ : NSet Name) (P : iProp B GF), fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P)
    (he : toVal e = none) (hE : E ⊆ E') (hW : ∀ e₂, W (E, e₂, Ψ) ∗ R ⊢ W' (E', ctx e₂, Φ))
    (hfork : ∀ e Φ, W (NSet.univ, e, Φ) ⊢ W' (NSet.univ, e, Φ)) :
    wpPre β d W (E, e, Ψ) ∗ R ⊢ wpPre β' d' W' (E', ctx e, Φ) := by
  rw [wpPre_of_toVal_none (Context.toVal_eq_none_fill he), wpPre_of_toVal_none he]
  iintro ⟨H, HR⟩ %σ HSI
  ihave H := H $$ HSI
  imod fupd_mask_subset (β := β') (d := d') hE with Hclose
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
  iframe HSI
  isplitl [H HR]
  · iapply hW
    iframe H HR
  · iapply bigSepL_mono (fun _ => hfork _ _) $$ Hefs

/-- Monotonicity in the bound, the decoder and the postcondition: the masked updates under `β` at
`d` are ones under `β'` at `d'` (`hfupd`), the mask grows (`hE`), the postcondition is weakened
(`hΦ`), and the reduct (`hW`) and the forked threads (`hfork`) are carried over. -/
theorem wpPre_mono_fupdLe_post {β' : Bound Ordinal.{0}} {d' : Label Ordinal.{0} B GF U → iProp B GF}
    {W' : Conf B GF Expr Val → iProp B GF} {E' : NSet Name}
    {Φ' : Val → iProp B GF}
    (hfupd : ∀ (E₁ E₂ : NSet Name) (P : iProp B GF), fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P)
    (hE : E ⊆ E') (hΦ : ∀ v, Φ v ⊢ Φ' v) (hW : ∀ e, W (E, e, Φ) ⊢ W' (E', e, Φ'))
    (hfork : ∀ e Φ, W (NSet.univ, e, Φ) ⊢ W' (NSet.univ, e, Φ)) :
    wpPre β d W (E, e, Φ) ⊢ wpPre β' d' W' (E', e, Φ') := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact ((hfupd _ _ _).trans (fupd_mask_mono hE)).trans (fupd_mono (hΦ v))
  | none =>
    exact sep_emp.2.trans <|
      wpPre_bind (fun e => e) hfupd h hE (fun e => sep_emp.1.trans (hW e)) hfork

/-- Monotonicity in the bound and the decoder: the masked updates under `β` at `d` are ones under
`β'` at `d'` (`hfupd`), the mask grows (`hE`), and the reduct (`hW`) and the forked threads
(`hfork`) are carried over. -/
theorem wpPre_mono_fupdLe {β' : Bound Ordinal.{0}} {d' : Label Ordinal.{0} B GF U → iProp B GF}
    {W' : Conf B GF Expr Val → iProp B GF} {E' : NSet Name}
    (hfupd : ∀ (E₁ E₂ : NSet Name) (P : iProp B GF), fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P)
    (hE : E ⊆ E') (hW : ∀ e Φ, W (E, e, Φ) ⊢ W' (E', e, Φ))
    (hfork : ∀ e Φ, W (NSet.univ, e, Φ) ⊢ W' (NSet.univ, e, Φ)) :
    wpPre β d W (E, e, Φ) ⊢ wpPre β' d' W' (E', e, Φ) :=
  wpPre_mono_fupdLe_post hfupd hE (fun _ => .rfl) (fun e => hW e Φ) hfork

/-- A pure, deterministic step that forks no thread, into any family; the rules of a pure step of a
pre-fixed point and of `gwp` fold it. -/
theorem wpPre_lift_pure_det_step [Inhabited State] {e₁ e₂ : Expr} {Φ : Val → iProp B GF}
    (hsafe : ∀ σ, Reducible (e₁, σ))
    (hdet : ∀ {σ₁ obs e₂' σ₂ efs}, (e₁, σ₁) -<obs>-> (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd β d E E (W (E, e₂, Φ)) ⊢ wpPre β d W (E, e₁, Φ) := by
  rw [wpPre_of_toVal_none (toVal_none_of_reducible (hsafe default))]
  iintro H %σ HSI
  imod H
  imod fupd_mask_subset (β := β) (d := d) empty_subset with Hclose
  imodintro
  isplitr
  · ipureintro; exact hsafe σ
  iintro %obs %e₂' %σ₂ %efs %hstep
  obtain ⟨rfl, rfl, rfl⟩ := hdet hstep
  imod Hclose
  imodintro
  iframe HSI H
  iempintro

theorem wpPre_pure_step [Inhabited State] {e₁ e₂ : Expr} {Φ : Val → iProp B GF}
    (hpure : e₁ -ᵖ-> e₂) :
    W (E, e₂, Φ) ⊢ wpPre β d W (E, e₁, Φ) :=
  fupd_intro.trans <| wpPre_lift_pure_det_step
    (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
    (fun hstep => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hpure.deterministic hstep
      exact ⟨h₁.symm, h₂.symm, h₃⟩)

/-- The converse of `wpPre_pure_step`: from any state, the family at the reduct. It runs the step in
a proof by induction (`twp_ind`). -/
theorem wpPre_pure_step_elim {e₁ e₂ : Expr} {Φ : Val → iProp B GF} (hpure : e₁ -ᵖ-> e₂) :
    wpPre β d W (E, e₁, Φ) ⊢
      ∀ σ, stateInterp σ -∗ fupd β d E E iprop(stateInterp σ ∗ W (E, e₂, Φ)) := by
  iintro H %σ HSI
  obtain ⟨e₂', σ₂, efs, hstep⟩ := hpure.safe σ
  obtain ⟨-, rfl, rfl, rfl⟩ := hpure.deterministic hstep
  rw [wpPre_of_toVal_none (val_stuck hstep)]
  imod H $$ HSI with ⟨-, H⟩
  imod H $$ %(([] : List Obs)) %e₂ %σ %(([] : List Expr)) %hstep with ⟨HSI, HX, -⟩
  imodintro
  iframe HSI HX

end wpPre

theorem PureExec.one_step {φ : Prop} {e₁ e₂ : Expr} [hp : PureExec φ 1 e₁ e₂] (hφ : φ) :
    e₁ -ᵖ-> e₂ := by
  have h := hp.pureExec hφ
  cases h with
  | tail _ h₁ h₂ => cases h₁; exact h₂

/-! ## Rules of any fixed point

For any fixed point `W` of the step functional: `twp`, and the weakest precondition against the
empty call specification at the empty hypothesis (`pwp_empty_fp`). -/

section fixedPoint

variable {W : Conf B GF Expr Val → iProp B GF} (hW : ∀ a, W a ⊣⊢ wpPre β d W a)
variable {E E₁ E₂ : NSet Name} {e e₂ : Expr} {v : Val} {Φ : Val → iProp B GF}
include hW

theorem wpPre_fp_of_toVal_some (h : toVal e = some v) : W (E, e, Φ) ⊣⊢ fupd β d E E (Φ v) :=
  (hW _).trans (.of_eq (wpPre_of_toVal_some h))

theorem wpPre_fp_of_toVal_none (h : toVal e = none) :
    W (E, e, Φ) ⊣⊢ iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, W (NSet.univ, ef, forkPost)))) :=
  (hW _).trans (.of_eq (wpPre_of_toVal_none h))

theorem wpPre_fp_value : W (E, ofVal v, Φ) ⊣⊢ fupd β d E E (Φ v) :=
  wpPre_fp_of_toVal_some hW (toVal_coe v)

theorem wpPre_fp_fupd : fupd β d E E (W (E, e, Φ)) ⊢ W (E, e, Φ) :=
  (fupd_mono (hW _).1).trans fupd_wpPre |>.trans (hW _).2

theorem wpPre_fp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ (W (E₂, e, fun v => fupd β d E₂ E₁ (Φ v))) ⊢ W (E₁, e, Φ) := by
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
      iframe HSI Hefs
      iapply (wpPre_fp_of_toVal_some hW h₂).2
      imodintro
      iexact H
    | none =>
      icases (wpPre_fp_of_toVal_none hW h₂).1 $$ H with H
      imod H $$ HSI with ⟨%hred₂, -⟩
      exact absurd hred₂ (not_reducible_iff_irreducible.2 hirr)

theorem wpPre_fp_step_inv {σ σ₂ : State} {obs : List Obs} {efs : List Expr}
    (hstep : (e, σ) -<obs>-> (e₂, σ₂, efs)) :
    stateInterp σ ∗ W (E, e, Φ) ⊢ fupd β d E E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
      [∗list] ef ∈ efs, W (NSet.univ, ef, forkPost)) := by
  iintro ⟨HSI, H⟩
  icases (wpPre_fp_of_toVal_none hW (val_stuck hstep)).1 $$ H with H
  imod H $$ HSI with ⟨-, H⟩
  iapply H $$ %obs %e₂ %σ₂ %efs %hstep

end fixedPoint

/-! ## Rules of any pre-fixed point

For any `W` with `wpPre β d W a ⊢ W a`: `twp`, and `gwp` against any call specification, which is
not a fixed point of `wpPre`. -/

section preFixedPoint

variable {W : Conf B GF Expr Val → iProp B GF} (hW : ∀ a, wpPre β d W a ⊢ W a)
variable {E : NSet Name} {e e₁ e₂ : Expr} {v : Val} {Φ : Val → iProp B GF}
include hW

theorem wpPre_fold_some (h : toVal e = some v) : fupd β d E E (Φ v) ⊢ W (E, e, Φ) :=
  (BiEntails.of_eq (wpPre_of_toVal_some h)).2.trans (hW _)

theorem wpPre_fold_none (h : toVal e = none) :
    iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, W (NSet.univ, ef, forkPost)))) ⊢ W (E, e, Φ) :=
  (BiEntails.of_eq (wpPre_of_toVal_none h)).2.trans (hW _)

theorem wpPre_fold_lift_atomic_step (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd β d E E
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, W (NSet.univ, ef, forkPost)))) ⊢ W (E, e, Φ) := by
  refine Entails.trans ?_ (wpPre_fold_none hW h)
  iintro H %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imod fupd_mask_subset (β := β) (d := d) empty_subset with Hclose
  imodintro
  isplitr
  · ipureintro; exact hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  imod Hclose
  imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, ⟨%v, %hv, HΦ⟩, Hefs⟩
  imodintro
  iframe HSI Hefs
  iapply wpPre_fold_some hW hv
  imodintro
  iexact HΦ

theorem wpPre_fold_pure_step [Inhabited State] (hpure : e₁ -ᵖ-> e₂) :
    W (E, e₂, Φ) ⊢ W (E, e₁, Φ) :=
  (wpPre_pure_step hpure).trans (hW _)

theorem wpPre_fold_pure_steps [Inhabited State] {n : Nat} (hpure : e₁ -ᵖ->^[n] e₂) :
    W (E, e₂, Φ) ⊢ W (E, e₁, Φ) := by
  induction hpure with
  | rfl => exact .rfl
  | tail _ _ hlast ih => exact (wpPre_fold_pure_step hW hlast).trans ih

end preFixedPoint

end NoStepIndex

end
