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

public import NoStepIndex.ProgramLogic.Coinduction.GPaco
public import Lantana.ProgramLogic.WeakestPreStep
public import Lantana.ProgramLogic.CallSpec

/-! # The liveness weakest precondition `lWP`

`lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}` is generalized parameterized coinduction (`gpaco`,
`NoStepIndex/ProgramLogic/Coinduction/GPaco.lean`) over `lwp.stepAt s J`, up to the closure
`lwp.clo` (bind, weakening, model updates, custody of the state interpretation), weakly compatible
with the step at every `J` (`lwp.clo_wcompatible`). A step is the postcondition of a value, or an
update of the thread (`lwp.mupdAt`) before a step of the program (`lwp.pre`) or a call of `J`
(`lwp_call`). `r` is usable at once (`lwp_base`), `g` after a step (`lwp_step_intro`); loops are
proved by `lwp_cofix`, `lwp_cofix_indexed` and, in the proof mode, `lwp_coind`. The plain judgment
is the greatest fixed point of `lwp.pre` (`lwp_unfold`). See `docs/program-logic.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

/-- `Lattice.gpaco_cofix` for the candidate family that is `I x` at `a x`: the form of the loops
of `lWP` (`lwp_cofix_indexed`). -/
theorem Lattice.gpaco_cofix_indexed {PROP Arg A : Type _} [BI PROP]
    {F clo : (Arg → PROP) → Arg → PROP} (hF : Lattice.Monotone F) (hclo : Lattice.Monotone clo)
    {r g : Arg → PROP} {I : A → PROP} {a : A → Arg}
    (h : ∀ g', g ≤ g' → (∀ x, I x ⊢ g' (a x)) → ∀ x, I x ⊢ Lattice.gpaco F clo r g' (a x))
    (x : A) : I x ⊢ Lattice.gpaco F clo r g (a x) := by
  have hl : ∀ y, I y ⊢ iprop(∃ z, ⌜a y = a z⌝ ∧ I z) := fun y =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun z => iprop(⌜a y = a z⌝ ∧ I z)) y)
  refine (hl x).trans (Lattice.pi_le_iff_entails.1
    (Lattice.gpaco_cofix (l := fun b => iprop(∃ z, ⌜b = a z⌝ ∧ I z)) hF hclo
      fun g' hg hl' => Lattice.pi_le_iff_entails.2 fun b => ?_) (a x))
  refine exists_elim fun y => pure_elim_left fun hb => ?_
  subst hb
  exact h g' hg (fun z => (hl z).trans (hl' _)) y

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

/-! ### The closure -/

/-- Bind: `W (i, E', e, Ψ)` for `E' ⊆ E`, every value of `Ψ` continuing in the context `K` at `E`,
gives `(i, E, fill K e, Φ)`. -/
def lwp.bindClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e', Φ) => iprop(∃ (K : Ectx) (E' : CoPset) (e : Expr) (Ψ : Val → PROP),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e' = fill K e ∧ E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
        ∀ v, Ψ v -∗ W (i, E, fill K ((v : Val) : Expr), Φ))

/-- Weakening: `W (i, E', e, Ψ)` for `E' ⊆ E`, every value of `Ψ` updating into `Φ` at `E`, gives
`(i, E, e, Φ)`. -/
def lwp.weakenClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => iprop(∃ (E' : CoPset) (Ψ : Val → PROP), ⌜E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
      ∀ v, Ψ v ={E}=∗m Φ v)

/-- A model update at the mask of the judgment. -/
def lwp.mupdClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => iprop(|={E}=>m W (i, E, e, Φ))

/-- Custody of the state interpretation (the premise of `lwp_stateInterp_mupd_mask`). -/
def lwp.stateInterpClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => iprop(⌜toVal e = none⌝ ∗ ∃ E' : CoPset,
      ∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
        ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
        stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
          stateInterp σ es tp ∗ |={E',E}=>m W (i, E, e, Φ))

/-- The closure of `lWP`. -/
def lwp.clo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP :=
  bindClo W ⊔ weakenClo W ⊔ mupdClo W ⊔ stateInterpClo W

section closure

variable {W : lwp.Hyp_gen Expr Val PROP} {i : ThreadId} {E E' : CoPset} {e : Expr}
  {Φ Ψ : Val → PROP}

omit [DecGS PROP K] [Crash Expr State Event Val] L in
theorem lwp.bindClo_monotone :
    Lattice.Monotone (bindClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_right <| sep_mono (h _) <| forall_mono fun _ => wand_mono_right (h _)

theorem lwp.weakenClo_monotone :
    Lattice.Monotone (weakenClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => sep_mono_right <| sep_mono_left (h _)

theorem lwp.mupdClo_monotone :
    Lattice.Monotone (mupdClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ => mupd_mono (h _)

theorem lwp.stateInterpClo_monotone :
    Lattice.Monotone (stateInterpClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    sep_mono_right <| exists_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
      forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => imp_mono_right <|
        imp_mono_right <| wand_mono_right <| fupd_mono <| mupdBase_mono <| fupd_mono <|
          sep_mono_right <| mupd_mono (h _)

theorem lwp.clo_monotone : Lattice.Monotone (clo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.sup_le_sup (Lattice.sup_le_sup (Lattice.sup_le_sup (bindClo_monotone h)
    (weakenClo_monotone h)) (mupdClo_monotone h)) (stateInterpClo_monotone h)

theorem lwp.bindClo_le_clo : bindClo W ≤ clo W :=
  Lattice.le_trans Lattice.le_sup_left (Lattice.le_trans Lattice.le_sup_left Lattice.le_sup_left)

theorem lwp.weakenClo_le_clo : weakenClo W ≤ clo W :=
  Lattice.le_trans Lattice.le_sup_right (Lattice.le_trans Lattice.le_sup_left Lattice.le_sup_left)

theorem lwp.mupdClo_le_clo : mupdClo W ≤ clo W :=
  Lattice.le_trans Lattice.le_sup_right Lattice.le_sup_left

theorem lwp.stateInterpClo_le_clo : stateInterpClo W ≤ clo W := Lattice.le_sup_right

omit [DecGS PROP K] [Crash Expr State Event Val] L in
theorem lwp.bindClo_intro (K : Ectx) (hK : Language.Context (fill (Expr := Expr) K)) (hE : E' ⊆ E) :
    W (i, E', e, Ψ) ∗ (∀ v, Ψ v -∗ W (i, E, fill K ((v : Val) : Expr), Φ)) ⊢
      bindClo W (i, E, fill K e, Φ) := by
  dsimp only [bindClo]
  iintro ⟨H, HK⟩
  iexists K, E', e, Ψ
  isplitr
  · ipureintro
    exact ⟨hK, rfl, hE⟩
  isplitl [H]
  · iexact H
  · iexact HK

theorem lwp.weakenClo_intro (hE : E' ⊆ E) :
    W (i, E', e, Ψ) ∗ (∀ v, Ψ v ={E}=∗m Φ v) ⊢ weakenClo W (i, E, e, Φ) := by
  dsimp only [weakenClo]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro
    exact hE
  isplitl [H]
  · iexact H
  · iexact HK

theorem lwp.stateInterpClo_intro (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m W (i, E, e, Φ)) ⊢
      stateInterpClo W (i, E, e, Φ) := by
  dsimp only [stateInterpClo]
  iintro H
  isplitr
  · ipureintro
    exact he
  iexists E'
  iexact H

end closure

variable [Fairness.Assumptions Idx Expr State]

namespace lwp.Internal

/-- `lwp.pre` on the uncurried arguments. -/
abbrev pre' (s : Stuckness) (X : Args (Expr := Expr) (Val := Val) (PROP := PROP) → PROP) :
    Args (Expr := Expr) (Val := Val) (PROP := PROP) → PROP
  | (i, E, e, Φ) => lwp.pre s (fun i E e Φ => X (i, E, e, Φ)) i E e Φ

theorem pre'_mono (s : Stuckness) :
    Lattice.Monotone (pre' (Expr := Expr) (Val := Val) (PROP := PROP) s) :=
  fun X Y h => Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
    iintro HX
    iapply lwp.pre_mono $$ [] HX
    iintro !> %i %E %e %Φ H
    iapply (Lattice.pi_le_iff_entails.1 h (i, E, e, Φ)) $$ H

theorem pre'_stuck_mono {s₁ s₂ : Stuckness} (hs : s₁ ≤ s₂)
    (X : Args (Expr := Expr) (Val := Val) (PROP := PROP) → PROP) : pre' s₁ X ≤ pre' s₂ X :=
  fun ⟨_, _, _, _⟩ => lwp.pre_stuck_mono hs

end lwp.Internal

namespace lwp

open Internal

/-! ### One step against a call specification -/

/-- One step of `lWP` against the call specification `J`: at a value, the postcondition after a
model update, as in `lwp.pre`; otherwise an update of the thread (`lwp.mupdAt`) before a step of
the program (`lwp.pre`) or a call of `J` (`lwp.CallSpec_gen.call`). -/
def stepAt (s : Stuckness) (J : CallSpec_gen Expr Val PROP) (W : Hyp_gen Expr Val PROP) :
    Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => match toVal e with
    | some v => iprop(|={E}=>m Φ v)
    | none => lwp.mupdAt i E e
        iprop(lwp.pre s (fun i E e Φ => W (i, E, e, Φ)) i E e Φ ∨ J.call W (i, E, e, Φ))

section stepAt

variable {s : Stuckness} {J J' : CallSpec_gen Expr Val PROP} {W W' : Hyp_gen Expr Val PROP}
  {i : ThreadId} {E E' : CoPset} {e : Expr} {Φ Ψ : Val → PROP}

theorem stepAt_of_toVal_some {v : Val} (he : toVal e = some v) :
    stepAt s J W (i, E, e, Φ) = iprop(|={E}=>m Φ v) := by
  simp only [stepAt, he]

theorem stepAt_of_toVal_none (he : toVal e = none) :
    stepAt s J W (i, E, e, Φ) =
      lwp.mupdAt i E e iprop(pre' s W (i, E, e, Φ) ∨ J.call W (i, E, e, Φ)) := by
  simp only [stepAt, he]

theorem stepAt_monotone (s : Stuckness) (J : CallSpec_gen Expr Val PROP) :
    Lattice.Monotone (stepAt s J) := fun X Y h =>
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
    cases he : toVal e with
    | some v => rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
    | none =>
      rw [stepAt_of_toVal_none he, stepAt_of_toVal_none he]
      exact lwp.mupdAt_mono (or_mono (pre'_mono s h (i, E, e, Φ))
        (CallSpec_gen.call_mono (Lattice.pi_le_iff_entails.1 h) _))

/-- A step of the program is one step. -/
theorem pre_stepAt (a : Args) : pre' s W a ⊢ stepAt s J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he]
    exact BIBase.Entails.of_eq (lwp.pre_of_toVal_some he)
  | none =>
    rw [stepAt_of_toVal_none he]
    exact or_intro_l.trans lwp.mupdAt_intro

/-- A call of `J` is one step. -/
theorem call_stepAt (a : Args) : J.call W a ⊢ stepAt s J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => exact (CallSpec_gen.call_not_value (by simp [he])).trans false_elim
  | none =>
    rw [stepAt_of_toVal_none he]
    exact or_intro_r.trans lwp.mupdAt_intro

/-- At the empty specification, one step is one of `lwp.pre`. -/
theorem stepAt_empty (a : Args) : stepAt s ∅ W a ⊣⊢ pre' s W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine ⟨?_, pre_stepAt _⟩
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he]
    exact BIBase.Entails.of_eq (lwp.pre_of_toVal_some he).symm
  | none =>
    rw [stepAt_of_toVal_none he]
    exact (lwp.mupdAt_mono (or_elim .rfl ((CallSpec_gen.empty_call _).trans false_elim))).trans
      (lwp.mupdAt_pre he)

theorem stepAt_mono_iface (h : J ≤ J') (a : Args) :
    stepAt s J W a ⊢ stepAt s J' W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
  | none =>
    rw [stepAt_of_toVal_none he, stepAt_of_toVal_none he]
    exact lwp.mupdAt_mono (or_mono .rfl (CallSpec_gen.call_le h _))

theorem stepAt_stuck_mono {s₁ s₂ : Stuckness} (hs : s₁ ≤ s₂) (a : Args) :
    stepAt s₁ J W a ⊢ stepAt s₂ J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
  | none =>
    rw [stepAt_of_toVal_none he, stepAt_of_toVal_none he]
    exact lwp.mupdAt_mono (or_mono (pre'_stuck_mono hs W _) .rfl)

/-- A model update in front of one step is absorbed. -/
theorem mupd_stepAt :
    (|={E}=>m stepAt s J W (i, E, e, Φ)) ⊢
      stepAt s J W (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he]
    exact mupd_trans
  | none =>
    rw [stepAt_of_toVal_none he]
    exact lwp.mupd_mupdAt_elim

/-- An update of the thread in front of one step at a non-value is absorbed. -/
theorem mupdAt_stepAt (he : toVal e = none) :
    lwp.mupdAt i E e (stepAt s J W (i, E, e, Φ)) ⊢
      stepAt s J W (i, E, e, Φ) := by
  rw [stepAt_of_toVal_none he]
  exact lwp.mupdAt_trans

/-- One step under an evaluation context `K` at a non-value, at a larger mask, with a frame `F`,
into a larger family (`hmono`), when each continuation with the frame is carried to the
continuation in the context (`hW`): `lwp.pre_bind` for a step of the program,
`CallSpec_gen.call_bind` for a call. -/
theorem stepAt_bind (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)] {F : PROP}
    (he : toVal e = none) (hE : E' ⊆ E)
    (hW : ∀ e₂, W (i, E', e₂, Ψ) ∗ F ⊢ W' (i, E, fill K e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    stepAt s J W (i, E', e, Ψ) ∗ F ⊢ stepAt s J W' (i, E, fill K e, Φ) := by
  rw [stepAt_of_toVal_none he, stepAt_of_toVal_none (hK.toVal_eq_none_fill he)]
  refine (sep_mono_left ((lwp.mupdAt_mask_mono hE).trans (lwp.mupdAt_fill K))).trans <|
    lwp.mupdAt_frame_right.trans (lwp.mupdAt_mono ?_)
  refine sep_or_right.1.trans (or_mono ?_ ?_)
  · exact lwp.pre_bind K he hE hW (fun j E e Φ => hmono (j, E, e, Φ))
  · exact J.call_bind K hE hW hmono

/-- Weakening of one step: at a larger mask and through a model-update wand from `Ψ` to `Φ`, into
a larger family (`hmono`), when each continuation with the wand is carried to the continuation at
`E` and `Φ` (`hW`). -/
theorem stepAt_weaken (hE : E' ⊆ E)
    (hW : ∀ e₂, W (i, E', e₂, Ψ) ∗ (∀ v, Ψ v ={E}=∗m Φ v) ⊢ W' (i, E, e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    stepAt s J W (i, E', e, Ψ) ∗ (∀ v, Ψ v ={E}=∗m Φ v) ⊢ stepAt s J W' (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
    iintro ⟨H, HK⟩
    imod mupd_mask_mono hE $$ H with H
    iapply HK $$ H
  | none =>
    have h := stepAt_bind (s := s) (J := J) (W := W) (W' := W') (i := i) (e := e) (Ψ := Ψ)
      (Φ := Φ) (EvContextOps.empty : Ectx) he hE
      (fun e₂ => by rw [EvContext.fill_empty]; exact hW e₂) hmono
    rwa [EvContext.fill_empty] at h

end stepAt

/-! ### Weak compatibility: one step of each part -/

section compatible

variable {s : Stuckness} {J : CallSpec_gen Expr Val PROP} {W : Hyp_gen Expr Val PROP}
  {r g : Hyp_gen Expr Val PROP}

theorem le_gupaco_apply (a : Args) : W a ⊢ Lattice.gupaco (stepAt s J) clo W a :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a

theorem stepAt_le_gupaco_apply (a : Args) :
    stepAt s J W a ⊢ Lattice.gupaco (stepAt s J) clo W a :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans (stepAt_monotone s J Lattice.gpaco_base)
    (Lattice.gpaco_step (stepAt_monotone s J))) a

theorem stepAt_le_stepAt_gupaco_apply (a : Args) :
    stepAt s J W a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a :=
  Lattice.pi_le_iff_entails.1 (stepAt_monotone s J Lattice.gpaco_base) a

/-- A part of the closure applied to the judgment is absorbed by it. -/
theorem clo_gpaco_apply {part : Hyp_gen Expr Val PROP → Hyp_gen Expr Val PROP}
    (hpart : ∀ X, part X ≤ clo X) (a : Args) :
    part (Lattice.gpaco (stepAt s J) clo r g) a ⊢ Lattice.gpaco (stepAt s J) clo r g a :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans (hpart _) (Lattice.clo_gpaco_le clo_monotone)) a

theorem clo_gupaco_apply {part : Hyp_gen Expr Val PROP → Hyp_gen Expr Val PROP}
    (hpart : ∀ X, part X ≤ clo X) (a : Args) :
    part (Lattice.gupaco (stepAt s J) clo W) a ⊢ Lattice.gupaco (stepAt s J) clo W a :=
  clo_gpaco_apply hpart a

theorem bindClo_stepAt (a : Args) :
    bindClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e', Φ⟩ := a
  dsimp only [bindClo]
  iintro ⟨%K, %E', %e, %Ψ, %⟨hK, he, hE⟩, H, HK⟩
  subst he
  cases hv : toVal e with
  | some v =>
    obtain rfl := Iris.ProgramLogic.ToVal.coe_of_toVal_eq_some hv
    iapply mupd_stepAt
    icases (BIBase.BiEntails.of_eq (stepAt_of_toVal_some (s := s) (J := J) (W := W) (i := i)
      (E := E') (Φ := Ψ) hv)).1 $$ H with H
    imod mupd_mask_mono hE $$ H with H
    imodintro
    iapply stepAt_le_stepAt_gupaco_apply
    iapply HK $$ H
  | none =>
    haveI := hK
    have hB : ∀ e₁, iprop(W (i, E', e₁, Ψ) ∗
        ∀ v, Ψ v -∗ stepAt s J W (i, E, fill K ((v : Val) : Expr), Φ)) ⊢
        Lattice.gupaco (stepAt s J) clo W (i, E, fill K e₁, Φ) := fun e₁ => by
      iintro ⟨H, HK⟩
      iapply clo_gupaco_apply (fun _ => bindClo_le_clo)
      iapply bindClo_intro K hK hE
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v HΨ
        iapply stepAt_le_gupaco_apply
        iapply HK $$ HΨ
    iapply stepAt_bind K hv hE hB le_gupaco_apply
    isplitl [H]
    · iexact H
    · iexact HK

theorem weakenClo_stepAt (a : Args) :
    weakenClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  dsimp only [weakenClo]
  refine exists_elim fun E' => exists_elim fun Ψ => pure_elim _ sep_elim_left fun hE =>
    sep_elim_right.trans (stepAt_weaken hE (fun _ => ?_) le_gupaco_apply)
  exact (sep_mono_left (le_gupaco_apply _)).trans <| (weakenClo_intro hE).trans <|
    clo_gupaco_apply (fun _ => weakenClo_le_clo) _

theorem mupdClo_stepAt (a : Args) :
    mupdClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact mupd_stepAt.trans (stepAt_le_stepAt_gupaco_apply (i, E, e, Φ))

theorem stateInterpClo_stepAt (a : Args) :
    stateInterpClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine Entails.trans ?_ (stepAt_le_stepAt_gupaco_apply (i, E, e, Φ))
  dsimp only [stateInterpClo]
  iintro ⟨%he, %E', H⟩
  iapply mupdAt_stepAt he
  iapply lwp.mupdAt_of_stateInterp
  iexact H

/-- The closure is weakly compatible with one step against every call specification. -/
theorem clo_wcompatible (s : Stuckness) (J : CallSpec_gen Expr Val PROP) :
    Lattice.WCompatible (stepAt s J) (clo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  Lattice.wcompatible_sup (clo₁ := fun W => bindClo W ⊔ weakenClo W ⊔ mupdClo W)
    (clo₂ := stateInterpClo)
    (fun _ _ h => Lattice.sup_le_sup (Lattice.sup_le_sup (bindClo_monotone h)
      (weakenClo_monotone h)) (mupdClo_monotone h))
    stateInterpClo_monotone
    (fun _ => Lattice.sup_le (Lattice.sup_le (fun a => bindClo_stepAt a)
      (fun a => weakenClo_stepAt a)) (fun a => mupdClo_stepAt a))
    (fun _ a => stateInterpClo_stepAt a)

end compatible

/-- `lWP[J]` with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step. -/
def gen (s : Stuckness) (J : CallSpec_gen Expr Val PROP) (r g : Hyp_gen Expr Val PROP)
    (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → PROP) : PROP :=
  Lattice.gpaco (stepAt s J) clo r g (i, E, e, Φ)

end lwp

instance instLwp : Lwp PROP Expr Val Stuckness ThreadId (lwp.Hyp_gen Expr Val PROP)
    (lwp.CallSpec_gen Expr Val PROP) where
  lwp J r g s := lwp.gen s J r g
  noHyp := ⊥
  noSpec := ∅

/-- `lWP[J]⟨r, g⟩` as a family on the arguments of `lWP`: the family that one step continues in
(`stepAt_lwp`, `lwp_call`). It is `Lattice.gpaco (lwp.stepAt s J) lwp.clo r g` (`judgment_eq`);
applied to arguments, it unfolds by reduction to the judgment, which the proof mode sees. -/
abbrev lwp.judgment (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP)
    (r g : lwp.Hyp_gen Expr Val PROP) : lwp.Hyp_gen Expr Val PROP :=
  fun a => lWP[J]⟨r, g⟩ a.2.2.1 @ s ; a.1 ; a.2.1 {{ a.2.2.2 }}

/-- Client code against `J`: the plain `lWP[J]` as a family on the arguments of `lWP`, that is
`lwp.judgment s J ⊥ ⊥` (`client_eq`). -/
abbrev lwp.client (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) :
    lwp.Hyp_gen Expr Val PROP :=
  fun a => lWP[J] a.2.2.1 @ s ; a.1 ; a.2.1 {{ a.2.2.2 }}

theorem lwp.judgment_eq (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP)
    (r g : lwp.Hyp_gen Expr Val PROP) :
    lwp.judgment s J r g = Lattice.gpaco (lwp.stepAt s J) lwp.clo r g :=
  rfl

theorem lwp.client_eq (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) :
    lwp.client s J = lwp.judgment s J ⊥ ⊥ :=
  rfl

/-! ## The defining equations and coinduction -/

section Coind
variable {s : Stuckness} {J J' : lwp.CallSpec_gen Expr Val PROP} {i : ThreadId} {E : CoPset}
  {e : Expr} {Φ : Val → PROP} {r g r' g' : lwp.Hyp_gen Expr Val PROP}

/-- `lWP[J]` with no hypothesis usable at once is one step into `lWP[J]` at the guarded hypothesis
(`Lattice.gpaco_bot_eq_step`, by the weak compatibility of the closure). -/
theorem lwp_unfold_at :
    lWP[J]⟨⊥, g⟩ e @ s; i; E {{ Φ }} ⊣⊢ lwp.stepAt s J (lwp.judgment s J g g) (i, E, e, Φ) :=
  BIBase.BiEntails.of_eq <| congrFun (Lattice.gpaco_bot_eq_step (lwp.stepAt_monotone s J)
    (lwp.clo_wcompatible s J)) (i, E, e, Φ)

/-- At the empty specification, `lWP` with no hypothesis usable at once is one step of `lwp.pre`
into `lWP` at the guarded hypothesis; at `g = ⊥`, the plain `lWP` unfolds to `lwp.pre` of
itself. -/
theorem lwp_unfold :
    lWP⟨⊥, g⟩ e @ s; i; E {{ Φ }} ⊣⊢
      lwp.pre s (fun i E e Φ => lWP⟨g, g⟩ e @ s; i; E {{ Φ }}) i E e Φ :=
  lwp_unfold_at.trans (lwp.stepAt_empty (i, E, e, Φ))

/-- The plain `lWP[J]` is the greatest fixed point of one step against `J`. -/
theorem lwp_eq_gfp : lwp.client s J = Lattice.gfp (lwp.stepAt s J) :=
  Lattice.gpaco_bot (lwp.stepAt_monotone s J) (lwp.clo_wcompatible s J)

/-- One step, after which the hypothesis `g` is usable. -/
theorem stepAt_lwp :
    lwp.stepAt s J (lwp.judgment s J g g) (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step (lwp.stepAt_monotone s J)) (i, E, e, Φ)

/-- A step of `lwp.pre`, after which the hypothesis `g` is usable. -/
theorem lwp_step_intro :
    lwp.pre s (fun i E e Φ => lWP[J]⟨g, g⟩ e @ s; i; E {{ Φ }}) i E e Φ ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp.pre_stepAt (W := lwp.judgment s J g g) (i, E, e, Φ)).trans stepAt_lwp

/-- A call of `J`, after which the hypothesis `g` is usable. -/
theorem lwp_call :
    J.call (lwp.judgment s J g g) (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp.call_stepAt _).trans stepAt_lwp

theorem lwp_base : r (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base (i, E, e, Φ)

/-- The plain `lWP[J]` holds at any hypotheses. -/
theorem lwp_plain : lWP[J] e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone (lwp.stepAt_monotone s J)
    (Lattice.bot_le r) (Lattice.bot_le g)) (i, E, e, Φ)

theorem lwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r', g'⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone (lwp.stepAt_monotone s J) hr hg)
    (i, E, e, Φ)

/-- A judgment against `J` is one against any larger specification. -/
theorem lwp_mono_iface (h : J ≤ J') :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J']⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_mono (F := lwp.stepAt s J) (F' := lwp.stepAt s J')
    (clo := lwp.clo) (r := r) (g := g)
    fun _ => Lattice.pi_le_iff_entails.2 (lwp.stepAt_mono_iface h)) (i, E, e, Φ)

/-- A judgment at the empty specification is one against any specification. -/
theorem lwp_of_empty : lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp_mono_iface (lwp.CallSpec_gen.empty_le J)

/-- A judgment whose hypotheses are the judgment at `J`, `r`, `g` is that judgment
(`Lattice.gpaco_gupaco`). -/
theorem lwp_hyp_self :
    lWP[J]⟨lwp.judgment s J r g, lwp.judgment s J r g⟩ e @ s; i; E {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_gupaco (lwp.stepAt_monotone s J) lwp.clo_monotone)
    (i, E, e, Φ)

/-- `lwp_hyp_self` with the guard kept (`Lattice.gpaco_gpaco`): the judgment at `J`, `r`, `g`
usable at once, and the one at `g ⊔ r` usable after a step. -/
theorem lwp_hyp_self_guarded :
    lWP[J]⟨lwp.judgment s J r g, lwp.judgment s J (g ⊔ r) (g ⊔ r)⟩ e @ s; i; E {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_gpaco (lwp.stepAt_monotone s J) lwp.clo_monotone)
    (i, E, e, Φ)

/-- A judgment at the empty specification whose hypotheses are the judgment at `J`, `r`, `g` is that
judgment. -/
theorem lwp_hyp_self_of_empty :
    lWP⟨lwp.judgment s J r g, lwp.judgment s J r g⟩ e @ s; i; E {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp_of_empty.trans lwp_hyp_self

/-- Coinduction (`Lattice.gpaco_cofix`): the family `l` satisfies `lWP[J]⟨r, g⟩` if it satisfies
`lWP[J]⟨r, g'⟩` at every `g'` above `g` and `l`. -/
theorem lwp_cofix {l : lwp.Hyp_gen Expr Val PROP}
    (h : ∀ g' : lwp.Hyp_gen Expr Val PROP, g ≤ g' → l ≤ g' →
      ∀ a, l a ⊢ lWP[J]⟨r, g'⟩ a.2.2.1 @ s; a.1; a.2.1 {{ a.2.2.2 }}) :
    l (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_cofix (lwp.stepAt_monotone s J) lwp.clo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2 (h g' hg hl)) (i, E, e, Φ)

/-- Coinduction for the configurations `(i x, E x, e x, Φ x)` under `I x`
(`Lattice.gpaco_cofix_indexed`). -/
theorem lwp_cofix_indexed {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset}
    {e : A → Expr} {Φ : A → Val → PROP}
    (h : ∀ g' : lwp.Hyp_gen Expr Val PROP, g ≤ g' → (∀ x, I x ⊢ g' (i x, E x, e x, Φ x)) →
      ∀ x, I x ⊢ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }})
    (x : A) : I x ⊢ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} :=
  Lattice.gpaco_cofix_indexed (lwp.stepAt_monotone s J) lwp.clo_monotone
    (a := fun x => (i x, E x, e x, Φ x)) h x

/-- Parameterized coinduction for the plain `lWP[J]`: a family that holds of the judgment with
itself as the guarded hypothesis is below the plain judgment. -/
theorem lwp_pcoind {X : lwp.Hyp_gen Expr Val PROP}
    (h : ∀ a, X a ⊢ lWP[J]⟨⊥, X⟩ a.2.2.1 @ s ; a.1 ; a.2.1 {{ a.2.2.2 }}) :
    X (i, E, e, Φ) ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp_cofix (l := X) fun _ _ hl a => (h a).trans (lwp_hyp_mono (fun _ => .rfl) hl)

/-- Coinduction in the proof mode (`lwp_cofix_indexed` at `□ P ∗ I x`): `g ≤ g'` is a fact, with
which `lwp_hyp_mono` restates the judgments of the context at `g'`. -/
theorem lwp_coind {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset} {e : A → Expr}
    {Φ : A → Val → PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := by
  suffices h : ∀ P : PROP, (P ⊢ ∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
      □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) →
      □ P ⊢ ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} from h _ .rfl
  intro P hP
  have key := lwp_cofix_indexed (s := s) (J := J) (r := r) (g := g)
    (I := fun x => iprop(□ P ∗ I x)) (i := i) (E := E) (e := e) (Φ := Φ) fun g' hg hl x => by
      iintro ⟨#HP, HI⟩
      iapply hP $$ HP %g' [] [] %x HI
      · ipureintro
        exact hg
      · iintro !> %z HI
        iapply hl z
        isplitl []
        · iexact HP
        · iexact HI
  iintro #HP %x HI
  iapply key x
  isplitl []
  · iexact HP
  · iexact HI

/-- Coinduction for the plain `lWP[J]`: a family that steps into itself or into `lWP[J]` is below
`lWP[J]`. -/
theorem lwp_coind_plain (Ψ : ThreadId → CoPset → Expr → (Val → PROP) → PROP)
    (h : ∀ i E e Φ, Ψ i E e Φ ⊢
      lwp.pre s (fun i E e Φ => iprop(Ψ i E e Φ ∨ lWP[J] e @ s ; i ; E {{ Φ }})) i E e Φ) :
    Ψ i E e Φ ⊢ lWP[J] e @ s; i; E {{ Φ }} := by
  refine lwp_cofix (r := ⊥) (g := ⊥) (l := fun a => Ψ a.1 a.2.1 a.2.2.1 a.2.2.2) ?_
  rintro g' - hl ⟨i, E, e, Φ⟩
  refine (h i E e Φ).trans (Entails.trans ?_ lwp_step_intro)
  iintro H
  iapply lwp.pre_mono $$ [] H
  iintro !> %i %E %e %Φ H
  icases H with (H | H)
  · iapply lwp_base
    iapply (Lattice.pi_le_iff_entails.1 hl (i, E, e, Φ)) $$ H
  · iapply lwp_plain
    iexact H

end Coind

end Lwp

end Lantana
