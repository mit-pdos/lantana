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

public import Lantana.ProgramLogic.WeakestPre.Step

/-! # The weakest precondition

`glwp β d J r g i E e Φ` is the weakest precondition of thread `i` under the bound `β` at the
decoder `d` against the call specification `J`, with no step index and no later: the generalized
parameterized coinduction (`Lattice.gpaco`) of one step `lwpStep β d J` up to the closure
`lwpClo β d`. The hypothesis `r` is usable at once, `g` after a step; `plwp β d J g` is `glwp` at
`r = ⊥`. The rules: the step and the hypotheses, the closure (masked and model updates, weakening,
custody of the state interpretation, bind), coinduction, the greatest fixed point, atomic
expressions, and the proof-mode instances beside the rules they come from. See
`docs/program-logic.md`, §2.

## Main statements
`glwp`, `plwp`, `glwp_step`, `glwp_weaken`, `glwp_bind_wand`, `glwp_stateInterp_mupd`,
`glwp_cofix`, `plwp_pcoind`, `plwp_unfold`, `plwp_eq_gfp`, `glwp_atomic_mupd`,
`elimModal_mupd_glwp`, `elimAcc_glwp_atomic` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal toVal_coe)
open Iris.ProgramLogic.Language (Atomic)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ## The empty hypothesis -/

/-- The empty coinduction hypothesis. An `abbrev` rather than `Lattice.bot`, so that the proof mode
sees `False`. -/
abbrev noHyp : LConf B GF Expr Val → iProp B GF := fun _ => iprop(False)

theorem noHyp_eq_bot : (noHyp : LConf B GF Expr Val → iProp B GF) = Lattice.bot :=
  Lattice.pi_bot_eq.symm

/-- `⊥`, the empty coinduction hypothesis (`noHyp`). -/
scoped notation "⊥" => noHyp

/-! ## The weakest precondition -/

/-- The weakest precondition of thread `i` under the bound `β` at the decoder `d`, against `J`,
with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step. Its `g` is
that of `Lattice.gpaco`: generalized parameterized coinduction. -/
def glwp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (r g : LConf B GF Expr Val → iProp B GF) (i : ThreadId)
    (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  Lattice.gpaco (lwpStep β d J) (lwpClo β d) r g (i, E, e, Φ)

/-- The weakest precondition with the coinduction hypothesis `g`, usable after a step, and none
usable at once. Its `p` is that of `Lattice.pgfp`: parameterized coinduction. -/
abbrev plwp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (g : LConf B GF Expr Val → iProp B GF) (i : ThreadId)
    (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  glwp β d J ⊥ g i E e Φ

/-- `glwp` as a family of configurations. -/
abbrev glwpConf (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (r g : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF :=
  fun a => glwp β d J r g a.1 a.2.1 a.2.2.1 a.2.2.2

/-- `plwp` as a family of configurations. -/
abbrev plwpConf (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (g : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF :=
  glwpConf β d J ⊥ g

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val}

section glwp

variable {r g r' g' : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E E₁ E₂ : NSet Name}
  {e : Expr} {v : Val} {Φ Ψ : Val → iProp B GF}

/-! ## The hypothesis and a step -/

theorem glwp_base : r (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ :=
  Lattice.gpaco_base (r := r) (i, E, e, Φ)

theorem glwp_step :
    lwpStep β d J (glwpConf β d J g g) (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ :=
  Lattice.gpaco_step lwpStep_monotone (i, E, e, Φ)

theorem lwpPre_glwp :
    lwpPre β d (glwpConf β d J g g) (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ :=
  lwpPre_lwpStep.trans glwp_step

theorem call_glwp :
    J.call (glwpConf β d J g g) (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ :=
  call_lwpStep.trans glwp_step

theorem lwpStep_glwp_fold (a : LConf B GF Expr Val) :
    lwpStep β d J (glwpConf β d J r g) a ⊢ glwpConf β d J r g a :=
  Std.le_trans (lwpStep_monotone (Lattice.gpaco_monotone lwpStep_monotone Lattice.le_sup_right
    Lattice.le_sup_left)) (Lattice.gpaco_step_gen lwpStep_monotone) a

theorem lwpPre_glwp_fold (a : LConf B GF Expr Val) :
    lwpPre β d (glwpConf β d J r g) a ⊢ glwpConf β d J r g a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact lwpPre_lwpStep.trans (lwpStep_glwp_fold _)

theorem glwp_value_mupd : mupd β d E E (Φ v) ⊢ glwp β d J r g i E (ofVal v : Expr) Φ :=
  (BiEntails.of_eq (lwpPre_of_toVal_some (toVal_coe v))).2.trans lwpPre_glwp

theorem glwp_value : Φ v ⊢ glwp β d J r g i E (ofVal v : Expr) Φ :=
  mupd_intro.trans glwp_value_mupd

/-! ## The closure -/

theorem mupd_glwp : mupd β d E E (glwp β d J r g i E e Φ) ⊢ glwp β d J r g i E e Φ :=
  (lwp.mupdClo_lwpClo (W := glwpConf β d J r g) (i, E, e, Φ)).trans <|
    Lattice.clo_gpaco_le lwpClo_monotone (i, E, e, Φ)

theorem fupd_glwp : fupd β d E E (glwp β d J r g i E e Φ) ⊢ glwp β d J r g i E e Φ :=
  (fupd_mupd E E _).trans mupd_glwp

/-- Weakening to a larger mask, through a masked model update at that mask. -/
theorem glwp_weaken (hE : E₁ ⊆ E₂) :
    glwp β d J r g i E₁ e Φ ∗ (∀ v, Φ v -∗ mupd β d E₂ E₂ (Ψ v)) ⊢ glwp β d J r g i E₂ e Ψ :=
  (lwp.weakenClo_intro (W := glwpConf β d J r g) hE).trans <|
    (lwp.weakenClo_lwpClo _).trans <| Lattice.clo_gpaco_le lwpClo_monotone (i, E₂, e, Ψ)

/-- Custody of the state interpretation, returned at a second mask `E'`: before a step of the
thread, a model update is handed the state interpretation of a pool in which `i` runs `e`. -/
theorem glwp_stateInterp_mupd_mask {E' : NSet Name} (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E'
        iprop(stateInterp σ es tp ∗ mupd β d E' E (glwp β d J r g i E e Φ))))) ⊢
      glwp β d J r g i E e Φ :=
  (lwp.stateInterpClo_intro (W := glwpConf β d J r g) he).trans <|
    (lwp.stateInterpClo_lwpClo _).trans <| Lattice.clo_gpaco_le lwpClo_monotone (i, E, e, Φ)

/-- Custody of the state interpretation: before a step of the thread, a model update is handed
the state interpretation and returns it with the weakest precondition. -/
theorem glwp_stateInterp_mupd (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E
        iprop(stateInterp σ es tp ∗ glwp β d J r g i E e Φ)))) ⊢
      glwp β d J r g i E e Φ := by
  iintro H
  iapply glwp_stateInterp_mupd_mask (E' := E) he
  iintro %K %n %σ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ %es %tp %hK %hi Hs with H
  imodintro
  iapply mupdBase_wand $$ [] H
  iintro H
  imod H with ⟨Hs, Hwp⟩
  imodintro
  iframe Hs
  iapply mupd_intro $$ Hwp

/-- Bind under the evaluation context `K`, from a smaller mask. -/
theorem glwp_bind_wand (K : Ectx) [Language.Context (fill (Expr := Expr) K)] (hE : E₁ ⊆ E₂) :
    glwp β d J r g i E₁ e Ψ ∗ (∀ v, Ψ v -∗ glwp β d J r g i E₂ (fill K (ofVal v)) Φ) ⊢
      glwp β d J r g i E₂ (fill K e) Φ :=
  (lwp.bindClo_intro (W := glwpConf β d J r g) K hE).trans <|
    (lwp.bindClo_lwpClo (β := β) (d := d) _).trans <|
      Lattice.clo_gpaco_le lwpClo_monotone (i, E₂, fill K e, Φ)

theorem glwp_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    glwp β d J r g i E e (fun v => glwp β d J r g i E (fill K (ofVal v)) Φ) ⊢
      glwp β d J r g i E (fill K e) Φ := by
  iintro H
  iapply glwp_bind_wand K subset_refl
  iframe H
  iintro %v H
  iexact H

theorem glwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : glwp β d J r g i E e Φ ⊢ glwp β d J r g i E e Ψ := by
  iintro H
  iapply glwp_weaken subset_refl
  iframe H
  iintro %v Hv
  imodintro
  iapply h $$ Hv

theorem glwp_mask_mono (hE : E₁ ⊆ E₂) : glwp β d J r g i E₁ e Φ ⊢ glwp β d J r g i E₂ e Φ := by
  iintro H
  iapply glwp_weaken hE
  iframe H
  iintro %v Hv
  imodintro
  iexact Hv

theorem glwp_mupd :
    glwp β d J r g i E e (fun v => mupd β d E E (Φ v)) ⊢ glwp β d J r g i E e Φ := by
  iintro H
  iapply glwp_weaken subset_refl
  iframe H
  iintro %v Hv
  iexact Hv

theorem glwp_fupd :
    glwp β d J r g i E e (fun v => fupd β d E E (Φ v)) ⊢ glwp β d J r g i E e Φ :=
  (glwp_mono fun _ => fupd_mupd E E _).trans glwp_mupd

theorem glwp_wand : glwp β d J r g i E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ glwp β d J r g i E e Ψ := by
  iintro ⟨H, HK⟩
  iapply glwp_weaken subset_refl
  iframe H
  iintro %v Hv
  imodintro
  iapply HK $$ Hv

/-- `imod` on a masked update with an unchanged mask in a `glwp` goal at that mask. -/
instance (priority := high) elimModal_fupd_glwp (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false (fupd β d E E P) P (glwp β d J r g i E e Φ)
      (glwp β d J r g i E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_glwp

/-- `imod` on a basic update in a `glwp` goal. -/
instance elimModal_bupd_glwp (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false iprop(|==> P) P (glwp β d J r g i E e Φ)
      (glwp β d J r g i E e Φ) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans bupd_fupd)).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_glwp

/-- `imod` on a model update with an unchanged mask in a `glwp` goal at that mask. -/
instance (priority := high) elimModal_mupd_glwp (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false (mupd β d E E P) P (glwp β d J r g i E e Φ)
      (glwp β d J r g i E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_glwp

/-- `imod` on a masked update at a mask other than the goal's fails, with the advice to change the
mask of the goal first. -/
instance (priority := low) elimModal_fupd_glwp_wrongMask (p : Bool) (io : InOut)
    (P : iProp B GF) :
    ElimModal (PMError "Goal and eliminated modality must have the same mask. \
      Use `iapply fupd_glwp; imod fupd_mask_subset` to adjust the mask of the goal.")
      p io false (fupd β d E₂ E₂ P) iprop(False) (glwp β d J r g i E₁ e Φ) iprop(False) where
  elim_modal h := by cases h

/-- `ihave` and `ispecialize` with a `>` pattern on a masked update in a `glwp` goal. -/
instance addModal_fupd_glwp (P : iProp B GF) :
    AddModal (fupd β d E E P) P (glwp β d J r g i E e Φ) where
  add_modal := fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_glwp

/-- `ihave` and `ispecialize` with a `>` pattern on a model update in a `glwp` goal. -/
instance addModal_mupd_glwp (P : iProp B GF) :
    AddModal (mupd β d E E P) P (glwp β d J r g i E e Φ) where
  add_modal := mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_glwp

/-! ## Monotonicity -/

theorem glwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    glwp β d J r g i E e Φ ⊢ glwp β d J r' g' i E e Φ :=
  Lattice.gpaco_monotone lwpStep_monotone hr hg (i, E, e, Φ)

theorem glwp_mono_callSpec {J' : LCallSpec B GF Expr Val} (h : J ≤ J') :
    glwp β d J r g i E e Φ ⊢ glwp β d J' r g i E e Φ :=
  Lattice.gpaco_mono (F := lwpStep β d J) (fun _ a => lwpStep_mono_callSpec h a) (i, E, e, Φ)

theorem glwp_of_empty : glwp β d ∅ r g i E e Φ ⊢ glwp β d J r g i E e Φ :=
  glwp_mono_callSpec (LCallSpec.empty_le J)

/-- The judgment as its own hypotheses (`Lattice.gpaco_gupaco`). -/
theorem glwp_hyp_self :
    glwp β d J (glwpConf β d J r g) (glwpConf β d J r g) i E e Φ ⊢ glwp β d J r g i E e Φ :=
  Lattice.gpaco_gupaco lwpStep_monotone lwpClo_monotone (i, E, e, Φ)

/-- `glwp_hyp_self` with the guard kept (`Lattice.gpaco_gpaco`): the judgment at `r` and `g`
usable at once, and the one at `g ∨ r` usable after a step. -/
theorem glwp_hyp_self_guarded :
    glwp β d J (glwpConf β d J r g)
        (glwpConf β d J (fun a => iprop(g a ∨ r a)) (fun a => iprop(g a ∨ r a))) i E e Φ ⊢
      glwp β d J r g i E e Φ := by
  have h := Lattice.gpaco_gpaco (F := lwpStep β d J) (clo := lwpClo β d) (r := r) (g := g)
    lwpStep_monotone lwpClo_monotone (i, E, e, Φ)
  rw [Lattice.pi_sup_eq] at h
  exact h

theorem glwp_hyp_self_of_empty :
    glwp β d ∅ (glwpConf β d J r g) (glwpConf β d J r g) i E e Φ ⊢ glwp β d J r g i E e Φ :=
  glwp_of_empty.trans glwp_hyp_self

/-! ## Coinduction -/

theorem glwp_cofix {l : LConf B GF Expr Val → iProp B GF}
    (h : ∀ g' : LConf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) →
      ∀ a, l a ⊢ glwpConf β d J r g' a) :
    l (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ :=
  Lattice.gpaco_cofix lwpStep_monotone lwpClo_monotone h (i, E, e, Φ)

theorem glwp_cofix_map {α : Type _} {P : α → iProp B GF} {i : α → ThreadId}
    {E : α → NSet Name} {e : α → Expr} {Φ : α → Val → iProp B GF}
    (h : ∀ g' : LConf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) →
      (∀ x, P x ⊢ g' (i x, E x, e x, Φ x)) → ∀ x, P x ⊢ glwp β d J r g' (i x) (E x) (e x) (Φ x))
    (x : α) : P x ⊢ glwp β d J r g (i x) (E x) (e x) (Φ x) :=
  Lattice.gpaco_cofix_map lwpStep_monotone lwpClo_monotone (fun x => (i x, E x, e x, Φ x)) h x

theorem glwp_acc {l : LConf B GF Expr Val → iProp B GF}
    (h : ∀ a, l a ⊢ glwpConf β d J r (fun a => iprop(g a ∨ l a)) a) :
    l (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ :=
  glwp_cofix (l := l) fun _ hg hl a =>
    (h a).trans (glwp_hyp_mono (fun _ => .rfl) fun a => or_elim (hg a) (hl a))

/-! ## Derived rules: model updates, steps of a frame, wands -/

theorem glwp_bind_step (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    glwp β d J r g i E e (fun v => mupd β d E E (glwp β d J r g i E (fill K (ofVal v)) Φ)) ⊢
      glwp β d J r g i E (fill K e) Φ :=
  (glwp_mono fun _ => mupd_glwp).trans (glwp_bind K)

theorem glwp_bind_mupd (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    mupd β d E E
        (glwp β d J r g i E e (fun v => mupd β d E E (glwp β d J r g i E (fill K (ofVal v)) Φ))) ⊢
      mupd β d E E (glwp β d J r g i E (fill K e) Φ) :=
  mupd_mono (glwp_bind_step K)

theorem mupd_glwp_mupd :
    mupd β d E E (glwp β d J r g i E e (fun v => mupd β d E E (Φ v))) ⊢
      mupd β d E E (glwp β d J r g i E e Φ) :=
  mupd_mono glwp_mupd

/-- A resource obtained by model updates around the judgment at a smaller mask. -/
theorem glwp_step_mupd {P : iProp B GF} (hE : E₂ ⊆ E₁) :
    mupd β d E₁ E₂ (mupd β d E₂ E₁ P) ∗
        glwp β d J r g i E₂ e (fun v => iprop(P -∗ mupd β d E₁ E₁ (Φ v))) ⊢
      glwp β d J r g i E₁ e Φ := by
  iintro ⟨HP, H⟩
  iapply glwp_weaken hE
  iframe H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

/-- A resource obtained by masked updates around the judgment at a smaller mask. -/
theorem glwp_step_fupd {P : iProp B GF} (hE : E₂ ⊆ E₁) :
    fupd β d E₁ E₂ (fupd β d E₂ E₁ P) ∗
        glwp β d J r g i E₂ e (fun v => iprop(P -∗ fupd β d E₁ E₁ (Φ v))) ⊢
      glwp β d J r g i E₁ e Φ := by
  iintro ⟨HP, H⟩
  iapply glwp_step_mupd hE
  isplitl [HP]
  · iapply fupd_mupd
    imod HP
    imodintro
    iapply fupd_mupd $$ HP
  iapply glwp_wand
  iframe H
  iintro %v H HP
  iapply fupd_mupd
  iapply H $$ HP

theorem glwp_frame_left {R : iProp B GF} :
    R ∗ glwp β d J r g i E e Φ ⊢ glwp β d J r g i E e (fun v => iprop(R ∗ Φ v)) := by
  iintro ⟨HR, H⟩
  iapply glwp_wand
  iframe H
  iintro %v Hv
  iframe

theorem glwp_frame_right {R : iProp B GF} :
    glwp β d J r g i E e Φ ∗ R ⊢ glwp β d J r g i E e (fun v => iprop(Φ v ∗ R)) := by
  iintro ⟨H, HR⟩
  iapply glwp_wand
  iframe H
  iintro %v Hv
  iframe

theorem glwp_frame_step_left {R : iProp B GF} (hE : E₂ ⊆ E₁) :
    fupd β d E₁ E₂ (fupd β d E₂ E₁ R) ∗ glwp β d J r g i E₂ e Φ ⊢
      glwp β d J r g i E₁ e (fun v => iprop(R ∗ Φ v)) := by
  iintro ⟨HR, H⟩
  iapply glwp_step_fupd hE
  iframe HR
  iapply glwp_wand
  iframe H
  iintro %v Hv HR
  imodintro
  iframe

theorem glwp_frame_step_right {R : iProp B GF} (hE : E₂ ⊆ E₁) :
    glwp β d J r g i E₂ e Φ ∗ fupd β d E₁ E₂ (fupd β d E₂ E₁ R) ⊢
      glwp β d J r g i E₁ e (fun v => iprop(Φ v ∗ R)) :=
  sep_comm.1.trans <| (glwp_frame_step_left hE).trans (glwp_mono fun _ => sep_comm.1)

theorem glwp_wand_left :
    (∀ v, Φ v -∗ Ψ v) ∗ glwp β d J r g i E e Φ ⊢ glwp β d J r g i E e Ψ :=
  sep_comm.1.trans glwp_wand

theorem glwp_frame_wand {R : iProp B GF} :
    R ⊢ glwp β d J r g i E e (fun v => iprop(R -∗ Φ v)) -∗ glwp β d J r g i E e Φ := by
  iintro HR H
  iapply glwp_wand
  iframe H
  iintro %v HΦ
  iapply HΦ $$ HR

/-- `iframe` in the postcondition of a `glwp` goal. -/
instance frame_glwp {p : Bool} {R : iProp B GF}
    [h : ∀ v, FrameInstantiateExistDisabled p R (Φ v) (Ψ v)] :
    Frame p R (glwp β d J r g i E e Φ) (glwp β d J r g i E e Ψ) where
  frame := glwp_frame_left.trans
    (glwp_mono fun v => (h v).frame_instantiatiate_exist_disabled.frame)

end glwp

/-! ## The weakest precondition with a coinduction hypothesis

Every rule of `glwp` applies to `plwp`, at `r = ⊥`. -/

section plwp

variable {l r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
  {Φ Ψ : Val → iProp B GF}

theorem glwp_of_plwp : plwp β d J g i E e Φ ⊢ glwp β d J r g i E e Φ :=
  glwp_hyp_mono (fun _ => false_elim) fun _ => .rfl

theorem glwp_of_plwp_bot : plwp β d J ⊥ i E e Φ ⊢ glwp β d J r g i E e Φ :=
  glwp_hyp_mono (fun _ => false_elim) fun _ => false_elim

theorem plwp_pcoind (h : ∀ a, l a ⊢ plwpConf β d J l a) :
    l (i, E, e, Φ) ⊢ plwp β d J ⊥ i E e Φ :=
  glwp_acc (l := l) fun a => (h a).trans (glwp_hyp_mono (fun _ => .rfl) fun _ => or_intro_r)

theorem plwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : plwp β d J ⊥ i E e Φ ⊢ plwp β d J g i E e Ψ :=
  glwp_of_plwp_bot.trans (glwp_mono h)

theorem plwp_wand : plwp β d J ⊥ i E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ plwp β d J g i E e Ψ :=
  (sep_mono_left glwp_of_plwp_bot).trans glwp_wand

/-- `iexact`/`iapply` of a plain `plwp` hypothesis against the empty call specification in a goal
against any call specification with any hypotheses. -/
instance fromAssumption_glwp_plain (p : Bool) :
    FromAssumption p .in (plwp β d ∅ ⊥ i E e Φ) (glwp β d J r g i E e Φ) where
  from_assumption := intuitionisticallyIf_elim.trans (glwp_of_plwp_bot.trans glwp_of_empty)

/-- `iexact`/`iapply` of a plain `plwp` hypothesis against `J` in a goal against `J` with any
hypotheses. -/
instance fromAssumption_glwp_spec (p : Bool) :
    FromAssumption p .in (plwp β d J ⊥ i E e Φ) (glwp β d J r g i E e Φ) where
  from_assumption := intuitionisticallyIf_elim.trans glwp_of_plwp_bot

-- The call specification and the hypotheses of the goal are in the output `Q` only; the check of
-- the order of synthesis does not see that the goal fixes them, as for `intoWand_mupd_args`.
set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a plain specification (a wand into `plwp` against the empty call specification)
in a goal against any call specification with any hypotheses. -/
instance (priority := low) intoWand_glwp_plain (p q : Bool) (P P' : iProp B GF)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ plwp β d ∅ ⊥ i E e Φ) (.matching .result) P
      (glwp β d J r g i E e Φ) where
  into_wand := (intuitionisticallyIf_mono <|
    wand_mono h.1 (glwp_of_plwp_bot.trans glwp_of_empty)).trans intuitionisticallyIf_elim

-- As for `intoWand_glwp_plain`.
set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a specification against `J` (a wand into `plwp` against `J`) in a goal against
`J` with any hypotheses. -/
instance (priority := low) intoWand_glwp_spec (p q : Bool) (P P' : iProp B GF)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ plwp β d J ⊥ i E e Φ) (.matching .result) P
      (glwp β d J r g i E e Φ) where
  into_wand := (intuitionisticallyIf_mono <| wand_mono h.1 glwp_of_plwp_bot).trans
    intuitionisticallyIf_elim

end plwp

/-! ## The greatest fixed point -/

section gfp

variable {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
  {v : Val} {Φ Ψ : Val → iProp B GF}

theorem plwp_bot_eq_gpaco :
    plwpConf β d J ⊥ =
      Lattice.gpaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) Lattice.bot Lattice.bot := by
  change Lattice.gpaco (lwpStep β d J) (lwpClo β d) noHyp noHyp = _
  rw [noHyp_eq_bot]

theorem plwp_eq_gfp : plwpConf β d J ⊥ = Lattice.gfp (lwpStep (Ectx := Ectx) β d J) :=
  plwp_bot_eq_gpaco.trans (Lattice.gpaco_bot lwpStep_monotone lwpClo_wcompatible)

theorem plwp_unfold :
    plwp β d J g i E e Φ ⊣⊢ lwpStep β d J (glwpConf β d J g g) (i, E, e, Φ) := by
  have h := Lattice.gpaco_bot_eq_step (g := g) lwpStep_monotone
    (lwpClo_wcompatible (β := β) (d := d) (J := J) (Ectx := Ectx))
  rw [← noHyp_eq_bot] at h
  exact BiEntails.of_eq (congrFun h (i, E, e, Φ))

theorem plwp_value_inv : plwp β d J g i E (ofVal v : Expr) Φ ⊢ mupd β d E E (Φ v) :=
  plwp_unfold.1.trans (BiEntails.of_eq (lwpStep_of_toVal_some (toVal_coe v))).1

/-- Bind with a guarded continuation: `e` is not a value, so it takes a step first and its
continuation may use the guarded hypothesis `g` at once. -/
theorem glwp_bind_guarded (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    (he : toVal e = none) :
    glwp β d J ⊥ g i E e Ψ ∗ (∀ v, Ψ v -∗ glwp β d J g g i E (fill K (ofVal v)) Φ) ⊢
      glwp β d J r g i E (fill K e) Φ :=
  (sep_mono_left plwp_unfold.1).trans <|
    (lwpStep_bind K he subset_refl (fun _ => glwp_bind_wand K subset_refl) fun _ => .rfl).trans
      glwp_step

end gfp

/-! ## Atomic expressions and accessors -/

section emptyCallSpec

variable {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E E₁ E₂ : NSet Name}
  {e : Expr} {Φ : Val → iProp B GF}

theorem plwp_empty_fp (a : LConf B GF Expr Val) :
    plwpConf β d ∅ ⊥ a ⊣⊢ lwpPre (Ectx := Ectx) β d (plwpConf β d ∅ ⊥) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact ⟨plwp_unfold.1.trans lwpStep_empty.1, lwpPre_glwp_fold _⟩

/-- At an atomic expression, the masks may change around the judgment by model updates. The
inner judgment is against `∅` at the empty hypothesis, not at `g`: a configuration of `g` at the
inner mask is not one at the outer mask. -/
theorem glwp_atomic_mupd [hatomic : Atomic (State := State) .WeaklyAtomic e] :
    mupd β d E₁ E₂ (plwp β d ∅ ⊥ i E₂ e (fun v => mupd β d E₂ E₁ (Φ v))) ⊢
      glwp β d J r g i E₁ e Φ :=
  (lwpPre_fp_atomic (W := plwpConf β d ∅ ⊥) plwp_empty_fp).trans <|
    glwp_of_plwp_bot.trans glwp_of_empty

/-- At an atomic expression, the masks may change around the judgment by masked updates. -/
theorem glwp_atomic [hatomic : Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ (plwp β d ∅ ⊥ i E₂ e (fun v => fupd β d E₂ E₁ (Φ v))) ⊢
      glwp β d J r g i E₁ e Φ :=
  (fupd_mupd E₁ E₂ _).trans <|
    (mupd_mono (plwp_mono fun _ => fupd_mupd E₂ E₁ _)).trans glwp_atomic_mupd

/-- `imod` on a mask-changing masked update in a `glwp` goal at an atomic expression. -/
instance elimModal_fupd_glwp_atomic (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (fupd β d E₁ E₂ P) P
      (glwp β d J r g i E₁ e Φ) (plwp β d ∅ ⊥ i E₂ e fun v => fupd β d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (glwp_atomic (hatomic := h))

/-- `imod` on a mask-changing model update in a `glwp` goal at an atomic expression. -/
instance elimModal_mupd_glwp_atomic (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal (Atomic (State := State) .WeaklyAtomic e) p io false (mupd β d E₁ E₂ P) P
      (glwp β d J r g i E₁ e Φ) (plwp β d ∅ ⊥ i E₂ e fun v => mupd β d E₂ E₁ (Φ v)) where
  elim_modal h := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans
      (glwp_atomic_mupd (hatomic := h))

/-- `imod` on a mask-changing masked update at a non-atomic expression fails, with the advice to
change the mask of the goal first. -/
instance (priority := low) elimModal_fupd_glwp_atomic_wrongMask {E₃ : NSet Name} (p : Bool)
    (io : InOut) (P : iProp B GF) :
    ElimModal (PMError "Goal and eliminated modality must have the same mask. \
      Use `imod fupd_mask_subset` to adjust the mask of the goal.")
      p io false (fupd β d E₂ E₃ P) iprop(False) (glwp β d J r g i E₁ e Φ) iprop(False) where
  elim_modal h := by cases h

/-- `iinv` in a `glwp` goal at an atomic expression, as Iris-Lean's atomic instance of
`ElimAcc`. Of low priority, so that at an accessor with one mask `elimAcc_glwp_nonatomic` is
tried first. -/
instance (priority := low) elimAcc_glwp_atomic {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc (Atomic (State := State) .WeaklyAtomic e) (fupd β d E₁ E₂) (fupd β d E₂ E₁) α β' mγ
      (glwp β d J r g i E₁ e Φ)
      (fun x => plwp β d ∅ ⊥ i E₂ e fun v => fupd β d E₂ E₂ iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc h := elimAcc_of_wp (plwp β d ∅ ⊥ i E₂ e) (glwp_atomic (hatomic := h))
    fun _ _ => plwp_wand

/-- An accessor by model updates in a `glwp` goal at an atomic expression. -/
instance (priority := low) elimAcc_glwp_atomic_mupd {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc (Atomic (State := State) .WeaklyAtomic e) (mupd β d E₁ E₂) (mupd β d E₂ E₁) α β' mγ
      (glwp β d J r g i E₁ e Φ)
      (fun x => plwp β d ∅ ⊥ i E₂ e fun v => mupd β d E₂ E₂ iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc h := by
    simp only [accessor, BIBase.wandM]
    iintro Hinner Hacc
    iapply glwp_atomic_mupd (hatomic := h)
    imod Hacc with ⟨%x, Hα, Hclose⟩
    imodintro
    iapply plwp_wand
    isplitl [Hinner Hα]
    · iapply Hinner $$ %x Hα
    iintro %v H
    imod H with ⟨Hβ, HΦ⟩
    imod Hclose $$ Hβ with Hγ
    imodintro
    cases (mγ x) with
    | none => iexact HΦ
    | some p =>
      dsimp only [Option.getD]
      iapply HΦ $$ Hγ

/-- `iinv` in a `glwp` goal at any expression, with an accessor whose two masks are the goal's
(Iris-Lean's `elimAcc_wp_nonatomic`): the goal keeps its call specification and hypotheses. -/
instance elimAcc_glwp_nonatomic {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc True (fupd β d E E) (fupd β d E E) α β' mγ (glwp β d J r g i E e Φ)
      (fun x => glwp β d J r g i E e fun v => fupd β d E E iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc _ := elimAcc_of_wp (glwp β d J r g i E e) ((fupd_mono glwp_fupd).trans fupd_glwp)
    fun _ _ => glwp_wand

/-- An accessor by model updates whose two masks are the goal's, in a `glwp` goal at any
expression. -/
instance elimAcc_glwp_nonatomic_mupd {X : Type} (α β' : X → iProp B GF)
    (mγ : X → Option (iProp B GF)) :
    ElimAcc True (mupd β d E E) (mupd β d E E) α β' mγ (glwp β d J r g i E e Φ)
      (fun x => glwp β d J r g i E e fun v => mupd β d E E iprop(β' x ∗ (mγ x -∗? Φ v))) where
  elim_acc _ := by
    simp only [accessor, BIBase.wandM]
    iintro Hinner Hacc
    iapply glwp_mupd
    imod Hacc with ⟨%x, Hα, Hclose⟩
    iapply glwp_wand
    isplitl [Hinner Hα]
    · iapply Hinner $$ %x Hα
    iintro %v H
    imod H with ⟨Hβ, HΦ⟩
    imod Hclose $$ Hβ with Hγ
    imodintro
    cases (mγ x) with
    | none => iexact HΦ
    | some p =>
      dsimp only [Option.getD]
      iapply HΦ $$ Hγ

end emptyCallSpec

end Lantana

end
