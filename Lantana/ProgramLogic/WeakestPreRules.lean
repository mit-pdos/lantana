/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Based on Iris-Lean's `Iris.ProgramLogic.TotalWeakestPre` and `Iris.ProgramLogic.WeakestPre`,
whose headers read:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Marcelo Fornet, Zongyuan Liu (`TotalWeakestPre`); Fernando Leal (`WeakestPre`)
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.ProgramLogic.WeakestPre

/-! # The rules of the liveness weakest precondition

The structural rules of `lWP[J]⟨r, g⟩` (updates around it, values, atomic expressions, bind,
strong monotonicity), the rules derived from them (framing, wands, masks), and the proof-mode
instances: updates are eliminated into the judgment, also around an atomic expression,
accessors are opened around it, and a judgment frames and is applied as an assumption or a wand.
See `docs/program-logic.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

variable [Fairness.Assumptions Idx Expr State]

/-! ## Structural rules -/

section Rules
variable {s s₁ s₂ : Stuckness} {J : lwp.CallSpec_gen Expr Val PROP} {i : ThreadId}
  {E E₁ E₂ : CoPset} {e : Expr} {Φ Ψ : Val → PROP} {P : PROP} {r g : lwp.Hyp_gen Expr Val PROP}

theorem fupd_lwp : (|={E}=> lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (fupd_mupd E E _).trans (lwp.clo_gpaco_apply (fun _ => lwp.mupdClo_le_clo) (i, E, e, Φ))

theorem mupd_lwp : (|={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp.clo_gpaco_apply (fun _ => lwp.mupdClo_le_clo) (i, E, e, Φ)

/-- Custody of the state interpretation, with a second mask: before a step of thread `i`, a base
model update at the current position is handed the state interpretation, at the current state,
events so far and pool, in which `i` runs `e`, and returns it at the mask `E'` with the weakest
precondition under a model update from `E'` back to `E`. -/
theorem lwp_stateInterp_mupd_mask {E' : CoPset} (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp.stateInterpClo_intro (W := lwp.judgment s J r g) he).trans
    (lwp.clo_gpaco_apply (fun _ => lwp.stateInterpClo_le_clo) (i, E, e, Φ))

/-- Custody of the state interpretation: before a step of thread `i`, a base model update at the
current position is handed the state interpretation, at the current state, events so far and
pool, in which `i` runs `e`, and returns it with the weakest precondition. -/
theorem lwp_stateInterp_mupd (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E}=>
        stateInterp σ es tp ∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_stateInterp_mupd_mask (E' := E) he
  iintro %K %n %σ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ %es %tp %hK %hi Hs with H
  imodintro
  iapply mupdBase_wand $$ [] H
  iintro H
  imod H with ⟨Hs, Hwp⟩
  imodintro
  iframe Hs
  iapply mupd_intro $$ Hwp

theorem lwp_value_mupd_of_toVal {v : Val} (he : toVal e = some v) :
    lWP[J] e @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v :=
  lwp_unfold_at.trans (BIBase.BiEntails.of_eq (lwp.stepAt_of_toVal_some he))

theorem lwp_value_mupd' {v : Val} : lWP[J] (v : Expr) @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v :=
  lwp_value_mupd_of_toVal (Iris.ProgramLogic.ToVal.toVal_coe v)

theorem lwp_strong_mono_mupd (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lWP[J]⟨r, g⟩ e @ s₁; i; E₁ {{ Φ }} ⊢
      (∀ v, Φ v ={E₂}=∗m Ψ v) -∗ lWP[J]⟨r, g⟩ e @ s₂; i; E₂ {{ Ψ }} :=
  wand_intro <| (sep_mono_left (Lattice.pi_le_iff_entails.1
    (Lattice.gpaco_mono (F := lwp.stepAt s₁ J) (F' := lwp.stepAt s₂ J) (clo := lwp.clo)
      (r := r) (g := g) fun _ => Lattice.pi_le_iff_entails.2 (lwp.stepAt_stuck_mono hs))
      (i, E₁, e, Φ))).trans <|
    (lwp.weakenClo_intro hE).trans
      (lwp.clo_gpaco_apply (fun _ => lwp.weakenClo_le_clo) (i, E₂, e, Ψ))

theorem lwp_strong_mono (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lWP[J]⟨r, g⟩ e @ s₁; i; E₁ {{ Φ }} ⊢
      (∀ v, Φ v ={E₂}=∗ Ψ v) -∗ lWP[J]⟨r, g⟩ e @ s₂; i; E₂ {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono_mupd hs hE $$ H
  iintro %v Hv
  iapply fupd_mupd
  iapply HΦ $$ Hv

theorem lwp_mupd :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m Φ v }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_value_mupd {v : Val} [h : Language.IntoVal e v] :
    lWP[J] e @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v := by
  obtain ⟨rfl⟩ := h
  exact lwp_value_mupd'

/-- The introduction direction of `lwp_value_mupd_of_toVal`, at any hypotheses. -/
theorem lwp_value_mupd_intro_of_toVal {v : Val} (he : toVal e = some v) :
    (|={E}=>m Φ v) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (BIBase.Entails.of_eq (lwp.pre_of_toVal_some he).symm).trans lwp_step_intro

/-- The introduction direction of `lwp_value_mupd'`, at any hypotheses. -/
theorem lwp_value_mupd_intro' {v : Val} :
    (|={E}=>m Φ v) ⊢ lWP[J]⟨r, g⟩ (v : Expr) @ s; i; E {{ Φ }} :=
  lwp_value_mupd_intro_of_toVal (Iris.ProgramLogic.ToVal.toVal_coe v)

/-- The introduction direction of `lwp_value_mupd`, at any hypotheses. -/
theorem lwp_value_mupd_intro {v : Val} [h : Language.IntoVal e v] :
    (|={E}=>m Φ v) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  obtain ⟨rfl⟩ := h
  exact lwp_value_mupd_intro'

theorem lwp_value' {v : Val} : Φ v ⊢ lWP[J]⟨r, g⟩ (v : Expr) @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd_intro'

theorem lwp_value {v : Val} [Language.IntoVal e v] : Φ v ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd_intro

/-- The value case of `lwp_atomic_mupd`. -/
private theorem lwp_atomic_value {e₂ : Expr} {v₂ : Val} (he₂ : toVal e₂ = some v₂)
    {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
    {X : PROP} :
    lWP e₂ @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }} ⊢ historyTInterp h n σ tp -∗ X -∗
      |={E₂,∅}=> |=[n]=>m |={∅,E₁}=>
        (historyTInterp h n σ tp ∗ (lWP e₂ @ s; i; E₁ {{ Φ }} ∗ X)) := by
  iintro H Hσ HX
  ihave H := (lwp_value_mupd_of_toVal he₂).mp $$ H
  ihave H := mupd_trans $$ H
  imod mupd_elim $$ H Hσ with H
  imodintro
  imod H with H
  imodintro
  imod H with ⟨Hσ, HΦ⟩
  imodintro
  iframe Hσ HX
  iapply (lwp_value_mupd_of_toVal he₂).mpr
  iapply mupd_intro $$ HΦ

/-- For an atomic expression, the masks may change around it; the premise is plain. -/
theorem lwp_atomic_mupd [hatom : Language.Atomic ↑s e] :
    (|={E₁,E₂}=>m lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  have hplain : lWP e @ s; i; E₁ {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} :=
    lwp_plain.trans lwp_of_empty
  refine (mupd_mono lwp_unfold.1).trans (Entails.trans ?_ (lwp_unfold.2.trans hplain))
  simp only [lwp.pre]
  iintro H
  cases toVal e with
  | some v =>
    imod H
    imod H
    iexact H
  | none =>
    unfold lwp.step
    iintro %K %h %n %σ₁ %tp %hK %hi Hσ
    imod mupd_elim $$ H Hσ with H
    imodintro
    imod H with H
    iapply fupd_mupdBase_elim
    imod H with ⟨Hσ, H⟩
    imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
    imodintro
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro
      exact hred
    iintro %es %e₂ %σ₂ %efs %hstep
    ispecialize H $$ %es %e₂ %σ₂ %efs %hstep
    iapply mprog_wand $$ [] H
    iintro H
    iapply mphys_wand $$ [] H
    iintro H
    imod H with H
    iapply fupd_mupdBase_elim
    imod H with ⟨Hσ, H, Hefs⟩
    have hat := hatom.atomic hstep
    cases s with
    | NotStuck =>
      cases he₂ : toVal e₂ with
      | some v₂ => iapply lwp_atomic_value he₂ $$ H Hσ Hefs
      | none =>
        ihave H := lwp_unfold.1 $$ H
        isimp only [lwp.pre, he₂, lwp.step] at H
        imod H $$ %K %_ %_ %_ %_ %hK %(List.getElem?_set_append hi) Hσ with H
        imodintro
        imod H with ⟨%hred₂, -⟩
        exact (Language.not_reducible_iff_irreducible.mpr hat hred₂).elim
    | MaybeStuck =>
      obtain ⟨v₂, he₂⟩ := Option.isSome_iff_exists.mp hat
      iapply lwp_atomic_value he₂ $$ H Hσ Hefs

/-- Bind with the continuation as a wand, from a smaller mask. -/
theorem lwp_bind_wand (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)] {E' : CoPset}
    (hE : E' ⊆ E) :
    lWP[J]⟨r, g⟩ e @ s; i; E' {{ Ψ }} ∗
        (∀ v, Ψ v -∗ lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  (lwp.bindClo_intro K hK hE).trans
    (lwp.clo_gpaco_apply (fun _ => lwp.bindClo_le_clo) (i, E, fill K e, Φ))

theorem lwp_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v, lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans <|
    lwp_bind_wand K Std.LawfulSet.subset_refl

/-- Bind with a guarded continuation: an expression that is not a value takes a step first
(`lwp_unfold_at`), so its continuation may use the guarded hypothesis `g` at once. -/
theorem lwp_bind_guarded (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)]
    (he : toVal e = none) :
    lWP[J]⟨⊥, g⟩ e @ s; i; E {{ Ψ }} ∗
        (∀ v, Ψ v -∗ lWP[J]⟨g, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  (sep_mono_left lwp_unfold_at.1).trans <|
    (lwp.stepAt_bind K he Std.LawfulSet.subset_refl (fun _ => lwp_bind_wand K
      Std.LawfulSet.subset_refl) fun _ => .rfl).trans stepAt_lwp

theorem lwp_bind_step (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v,
      |={E}=>m lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_bind K
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply mupd_lwp $$ Hv

theorem lwp_bind_mupd (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    (|={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ v,
      |={E}=>m lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }}) ⊢
      |={E}=>m lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_bind_step K $$ H

theorem mupd_lwp_mupd :
    (|={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m Φ v }}) ⊢
      |={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_mupd $$ H

/-! ## Derived rules -/

theorem lwp_fupd :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=> Φ v }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

/-- For an atomic expression, the masks may change around it; the premise is plain. -/
theorem lwp_atomic [Language.Atomic ↑s e] :
    (|={E₁,E₂}=> lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro H
  iapply lwp_atomic_mupd
  iapply fupd_mupd
  imod H
  imodintro
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply fupd_mupd $$ Hv

theorem lwp_step_mupd (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=>m |={E₂,E₁}=>m P) ∗ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ v, P -∗ |={E₁}=>m Φ v }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_step_fupd (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> P) ∗ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ v, P ={E₁}=∗ Φ v }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_mono (h : ∀ v, Φ v ⊢ Ψ v) :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply h $$ Hv

theorem lwp_stuck_mono (hs : s₁ ≤ s₂) :
    lWP[J]⟨r, g⟩ e @ s₁; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s₂; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono hs Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_stuck_weaken : lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ i; E ?{{ Φ }} :=
  lwp_stuck_mono (by cases s <;> simp [LE.le])

theorem lwp_mask_mono (hE : E₁ ⊆ E₂) :
    lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_frame_left {R : PROP} :
    R ∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_right {R : PROP} :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ R ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_step_left {R : PROP} (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> R) ∗ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_step_fupd hE
  isplitl [HR]
  · iexact HR
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iintro HR
  imodintro
  iframe

theorem lwp_frame_step_right {R : PROP} (hE : E₂ ⊆ E₁) :
    lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ Φ }} ∗ (|={E₁,E₂}=> |={E₂,E₁}=> R) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_mono (fun _ => sep_comm.mp)
  iapply lwp_frame_step_left hE
  iframe

theorem lwp_wand :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ (∀ v, Φ v -∗ Ψ v) -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply HΦ $$ Hv

theorem lwp_wand_left :
    (∀ v, Φ v -∗ Ψ v) ∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro ⟨HΦ, H⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_wand_right :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro ⟨H, HΦ⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_frame_wand {R : PROP} :
    R ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, R -∗ Φ v }} -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro HR H
  iapply lwp_wand $$ H
  iintro %v HΦ
  iapply HΦ $$ HR

end Rules

/-! ## Proof-mode instances -/

section ProofMode

variable {s : Stuckness} {J : lwp.CallSpec_gen Expr Val PROP} {i : ThreadId} {E E₁ E₂ : CoPset}
  {e : Expr} {Φ Ψ : Val → PROP} {P R : PROP} {r g : lwp.Hyp_gen Expr Val PROP}

instance frameLwp {p : Bool} [H : ∀ v, FrameInstantiateExistDisabled p R (Φ v) (Ψ v)] :
    Frame p R (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) (lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }}) where
  frame := lwp_frame_left.trans (lwp_mono fun v => (H v).frame_instantiatiate_exist_disabled.frame)

instance (priority := default + 10) elimModalFupdLwp {p io} :
    ElimModal True p io false iprop(|={E}=> P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans (fupd_wand_right.trans fupd_lwp)

instance elimModalBupdLwp {p io} :
    ElimModal True p io false iprop(|==> P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono (fupd_of_bupd (E := E)))).trans
    ((elimModalFupdLwp (p := p) (io := io)).elim_modal trivial)

instance (priority := default + 10) elimModalMupdLwp {p io} :
    ElimModal True p io false (|={E}=>m P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

/-- The error message for a non-mask-changing update at a mask other than the goal's. -/
instance (priority := low) elimModalFupdLwp_wrongMask {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `iapply fupd_lwp; imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂}=> P) iprop(False) (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      iprop(False) where
  elim_modal := nofun

/-- A mask-changing update before an atomic expression: the goal becomes a plain `lWP` at the
update's final mask. -/
instance elimModalFupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false iprop(|={E₁,E₂}=> P) P
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans
    (fupd_wand_right.trans lwp_atomic)

/-- A mask-changing model update before an atomic expression: the goal becomes a plain `lWP` at
the update's final mask. -/
instance elimModalMupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false (|={E₁,E₂}=>m P) P
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans lwp_atomic_mupd

/-- Error message for a mask-changing update in front of a non-atomic expression. -/
instance (priority := low) elimModalFupdLwpAtomic_wrongMask {E₂' : CoPset} {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂,E₂'}=> P) iprop(False) (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      iprop(False) where
  elim_modal := nofun

instance addModalFupdLwp : AddModal iprop(|={E}=> P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  add_modal := fupd_wand_right.trans fupd_lwp

instance addModalMupdLwp : AddModal (|={E}=>m P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  add_modal := mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

/-- Opening an accessor around an atomic expression: the goal at the inner mask is plain. -/
instance (priority := low) elimAcc_lwp_atomic {X : Type} (α β : X → PROP)
    (γ : X → Option (PROP)) :
    ElimAcc (Language.Atomic ↑s e) (fupd E₁ E₂) (fupd E₂ E₁) α β γ
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      (fun x => lWP e @ s; i; E₂ {{ v, |={E₂}=> β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %atomic Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

/-- Opening a model-update accessor around an atomic expression: the goal at the inner mask is
plain. -/
instance (priority := low) elimAcc_lwp_atomic_mupd {X : Type} (α β : X → PROP)
    (γ : X → Option (PROP)) :
    ElimAcc (Language.Atomic ↑s e) (mupd (Expr := Expr) (State := State) E₁ E₂)
      (mupd (Expr := Expr) (State := State) E₂ E₁) α β γ
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      (fun x => lWP e @ s; i; E₂ {{ v, |={E₂}=>m β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %atomic Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

instance elimAcc_lwp_nonatomic {X : Type} (α β : X → PROP) (γ : X → Option (PROP)) :
    ElimAcc True (fupd E E) (fupd E E) α β γ (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (fun x => lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=> β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_fupd
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

instance elimAcc_lwp_nonatomic_mupd {X : Type} (α β : X → PROP)
    (γ : X → Option (PROP)) :
    ElimAcc True (mupd (Expr := Expr) (State := State) E E)
      (mupd (Expr := Expr) (State := State) E E) α β γ (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (fun x => lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_mupd
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

/-- `iexact`/`iapply` of a plain `lWP` hypothesis, at the empty specification, in a goal against
any specification with hypotheses. -/
instance fromAssumptionLwpPlain (p : Bool) :
    FromAssumption p .in (lWP e @ s; i; E {{ Φ }}) (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  from_assumption := intuitionisticallyIf_elim.trans (lwp_plain.trans lwp_of_empty)

/-- `iexact`/`iapply` of a plain `lWP[J]` hypothesis in a goal against `J` with hypotheses. -/
instance fromAssumptionLwpSpec (p : Bool) :
    FromAssumption p .in (lWP[J] e @ s; i; E {{ Φ }}) (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  from_assumption := intuitionisticallyIf_elim.trans lwp_plain

set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a plain specification (a wand into `lWP`, at the empty specification) in a goal
against any specification with hypotheses. -/
instance (priority := low) intoWandLwpPlain (p q : Bool) (P P' : PROP)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ lWP e @ s; i; E {{ Φ }}) (.matching .result) P
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  into_wand := (intuitionisticallyIf_mono <| wand_mono h.1 (lwp_plain.trans lwp_of_empty)).trans
    intuitionisticallyIf_elim

set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a specification against `J` (a wand into `lWP[J]`) in a goal against `J` with
hypotheses. -/
instance (priority := low) intoWandLwpSpec (p q : Bool) (P P' : PROP)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ lWP[J] e @ s; i; E {{ Φ }}) (.matching .result) P
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  into_wand := (intuitionisticallyIf_mono <| wand_mono h.1 lwp_plain).trans
    intuitionisticallyIf_elim

end ProofMode

end Lwp

end Lantana
