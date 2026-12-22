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

public import Lantana.ProgramLogic.WeakestPre.CallSpec
public import Lantana.ProgramLogic.WeakestPre.Core
public import Lantana.ProgramLogic.ModelUpdate.Laws
public import NoStepIndex.Model.Order.GPaco

/-! # One step and the up-to closure

One step of the weakest precondition against a call specification `J` (`lwpStep β d J`): at a
value, the model update into the postcondition; otherwise, after an update of the thread, a step
of the program (`lwpPre β d`) or a call of `J` whose continuation is in `W`. The weakest
precondition is the generalized parameterized coinduction of this step up to the closure
`lwpClo β d` of bind under an evaluation context at a smaller mask, weakening by a masked model
update, a masked model update, and custody of the state interpretation; the closure does not
depend on `J` and is weakly compatible with the step (`lwpClo_wcompatible`). See
`docs/program-logic.md`, §2.

## Main statements
`lwpStep`, `lwpStep_bind`, `lwp.bindClo`, `lwp.weakenClo`, `lwp.mupdClo`, `lwp.stateInterpClo`,
`lwpClo`, `lwpClo_wcompatible` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal toVal_coe)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ## One step -/

/-- One step against `J` under the bound `β` at the decoder `d`: at a value, the model update into
the postcondition; otherwise, after an update of the thread, a step of the program into `W` or a
call of `J` whose continuation is in `W`. -/
def lwpStep (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (W : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) =>
    match toVal e with
    | some v => mupd β d E E (Φ v)
    | none => lwp.mupdAt β d i E e iprop(lwpPre β d W (i, E, e, Φ) ∨ J.call W (i, E, e, Φ))

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val}

section lwpStep

variable {W W' : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E E' : NSet Name} {e : Expr}
  {v : Val} {Φ Ψ : Val → iProp B GF}

theorem lwpStep_of_toVal_some (h : toVal e = some v) :
    lwpStep β d J W (i, E, e, Φ) = mupd β d E E (Φ v) := by
  simp only [lwpStep, h]

theorem lwpStep_of_toVal_none (h : toVal e = none) :
    lwpStep β d J W (i, E, e, Φ) =
      lwp.mupdAt β d i E e iprop(lwpPre β d W (i, E, e, Φ) ∨ J.call W (i, E, e, Φ)) := by
  simp only [lwpStep, h]

theorem lwpStep_monotone : Lattice.Monotone (lwpStep (Expr := Expr) β d J) := by
  rintro W W' h ⟨i, E, e, Φ⟩
  change lwpStep β d J W (i, E, e, Φ) ⊢ lwpStep β d J W' (i, E, e, Φ)
  cases he : toVal e with
  | some v => rw [lwpStep_of_toVal_some he, lwpStep_of_toVal_some he]
  | none =>
    rw [lwpStep_of_toVal_none he, lwpStep_of_toVal_none he]
    exact lwp.mupdAt_mono (or_mono (lwpPre_monotone h _) (J.call_monotone h _))

theorem lwpPre_lwpStep : lwpPre β d W (i, E, e, Φ) ⊢ lwpStep β d J W (i, E, e, Φ) := by
  cases he : toVal e with
  | some v => rw [lwpPre_of_toVal_some he, lwpStep_of_toVal_some he]
  | none =>
    rw [lwpStep_of_toVal_none he]
    exact or_intro_l.trans lwp.mupdAt_intro

theorem call_lwpStep : J.call W (i, E, e, Φ) ⊢ lwpStep β d J W (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    obtain rfl := Iris.ProgramLogic.coe_of_toVal_eq_some he
    exact LCallSpec.call_not_value.trans false_elim
  | none =>
    rw [lwpStep_of_toVal_none he]
    exact or_intro_r.trans lwp.mupdAt_intro

/-- Against the empty call specification, one step is the step functional. -/
theorem lwpStep_empty : lwpStep β d ∅ W (i, E, e, Φ) ⊣⊢ lwpPre β d W (i, E, e, Φ) := by
  refine ⟨?_, lwpPre_lwpStep⟩
  cases he : toVal e with
  | some v => rw [lwpStep_of_toVal_some he, lwpPre_of_toVal_some he]
  | none =>
    rw [lwpStep_of_toVal_none he]
    exact (lwp.mupdAt_mono (or_elim .rfl ((LCallSpec.call_empty _).trans false_elim))).trans
      (mupdAt_lwpPre he)

theorem lwpStep_mono_callSpec {J' : LCallSpec B GF Expr Val} (h : J ≤ J')
    (a : LConf B GF Expr Val) : lwpStep β d J W a ⊢ lwpStep β d J' W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => rw [lwpStep_of_toVal_some he, lwpStep_of_toVal_some he]
  | none =>
    rw [lwpStep_of_toVal_none he, lwpStep_of_toVal_none he]
    exact lwp.mupdAt_mono (or_mono .rfl (LCallSpec.call_le h _))

theorem mupd_lwpStep :
    mupd β d E E (lwpStep β d J W (i, E, e, Φ)) ⊢ lwpStep β d J W (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [lwpStep_of_toVal_some he]
    exact mupd_trans
  | none =>
    rw [lwpStep_of_toVal_none he]
    exact lwp.mupd_mupdAt_elim

theorem mupdAt_lwpStep (he : toVal e = none) :
    lwp.mupdAt β d i E e (lwpStep β d J W (i, E, e, Φ)) ⊢ lwpStep β d J W (i, E, e, Φ) := by
  rw [lwpStep_of_toVal_none he]
  exact lwp.mupdAt_trans

/-- One step under an evaluation context `K` at a non-value, at a larger mask, with a frame `R`,
into a larger family (`hmono`), when each continuation with the frame is carried to the
continuation in the context (`hW`): `lwpPre_bind` for a step of the program,
`LCallSpec.call_bind` for a call. -/
theorem lwpStep_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] {R : iProp B GF}
    (he : toVal e = none) (hE : E ⊆ E') (hW : ∀ e₂, W (i, E, e₂, Ψ) ∗ R ⊢ W' (i, E', fill K e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    lwpStep β d J W (i, E, e, Ψ) ∗ R ⊢ lwpStep β d J W' (i, E', fill K e, Φ) := by
  rw [lwpStep_of_toVal_none he,
    lwpStep_of_toVal_none (Language.Context.toVal_eq_none_fill (K := fill K) he)]
  refine (sep_mono_left ((lwp.mupdAt_mask_mono hE).trans (lwp.mupdAt_fill K))).trans <|
    lwp.mupdAt_frame_right.trans (lwp.mupdAt_mono ?_)
  refine sep_or_right.1.trans (or_mono ?_ ?_)
  · exact lwpPre_bind K he hE hW fun j ef => hmono (j, ⊤, ef, _)
  · exact J.call_bind K hE hW hmono

/-- Weakening of one step: at a larger mask and through a masked model update from `Ψ` to `Φ` at
that mask, into a larger family (`hmono`), when each continuation with the wand is carried to the
continuation at `E'` and `Φ` (`hW`). -/
theorem lwpStep_weaken (hE : E ⊆ E')
    (hW : ∀ e₂, W (i, E, e₂, Ψ) ∗ (∀ v, Ψ v -∗ mupd β d E' E' (Φ v)) ⊢ W' (i, E', e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    lwpStep β d J W (i, E, e, Ψ) ∗ (∀ v, Ψ v -∗ mupd β d E' E' (Φ v)) ⊢
      lwpStep β d J W' (i, E', e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [lwpStep_of_toVal_some he, lwpStep_of_toVal_some he]
    iintro ⟨H, HK⟩
    imod mupd_mask_mono hE $$ H with H
    iapply HK $$ H
  | none =>
    have h := lwpStep_bind (β := β) (d := d) (J := J) (W := W) (W' := W') (i := i) (e := e)
      (Ψ := Ψ) (Φ := Φ)
      (EvContextOps.empty : Ectx) he hE (fun e₂ => by rw [EvContext.fill_empty]; exact hW e₂)
      hmono
    rwa [EvContext.fill_empty] at h

end lwpStep

/-! ## The up-to closure -/

/-- Bind: a configuration `(i, E', e, Ψ)` of `W` at a mask `E' ⊆ E` whose returned values continue
in `W` under the evaluation context `K` at `E` with the postcondition `Φ` gives
`(i, E, fill K e, Φ)`. -/
def lwp.bindClo (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e', Φ) => iprop(∃ (K : Ectx) (E' : NSet Name) (e : Expr) (Ψ : Val → iProp B GF),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e' = fill K e ∧ E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
        ∀ v, Ψ v -∗ W (i, E, fill K (ofVal v), Φ))

/-- Weakening: a configuration `(i, E', e, Ψ)` of `W` at a mask `E' ⊆ E` whose returned values
give `Φ` after a masked model update at `E` gives `(i, E, e, Φ)`. -/
def lwp.weakenClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) => iprop(∃ (E' : NSet Name) (Ψ : Val → iProp B GF), ⌜E' ⊆ E⌝ ∗
      W (i, E', e, Ψ) ∗ ∀ v, Ψ v -∗ mupd β d E E (Φ v))

/-- A masked model update with an unchanged mask in front of a configuration of `W`. -/
def lwp.mupdClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) => mupd β d E E (W (i, E, e, Φ))

/-- Custody of the state interpretation in front of a configuration of `W` at a non-value: a model
update that is handed the state interpretation of a pool in which thread `i` runs `e`, gives it
back at a mask `E'`, and returns to `E` by a masked model update into `W`. -/
def lwp.stateInterpClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) => iprop(⌜toVal e = none⌝ ∗ ∃ E' : NSet Name,
      ∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
        ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
        stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E'
          iprop(stateInterp σ es tp ∗ mupd β d E' E (W (i, E, e, Φ))))))

/-- The up-to closure of the weakest precondition: the join of bind, weakening, masked model
updates and custody of the state interpretation. -/
def lwpClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF := fun a =>
  iprop(lwp.bindClo W a ∨ lwp.weakenClo β d W a ∨ lwp.mupdClo β d W a ∨
    lwp.stateInterpClo β d W a)


section closure

variable {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E E' : NSet Name} {e : Expr}
  {Φ Ψ : Val → iProp B GF}

omit [InvIn GF U] [ModelIn Idx B] [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Crash Expr State Event Val] in
theorem lwp.bindClo_monotone :
    Lattice.Monotone
      (lwp.bindClo (B := B) (GF := GF) (Expr := Expr) (Val := Val) (Ectx := Ectx)) := by
  rintro W W' h ⟨i, E, e', Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right (sep_mono (h _) (forall_mono fun _ => wand_mono_right (h _)))

theorem lwp.weakenClo_monotone :
    Lattice.Monotone (lwp.weakenClo (Expr := Expr) (Val := Val) β d) := by
  rintro W W' h ⟨i, E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_left (h _))

theorem lwp.mupdClo_monotone :
    Lattice.Monotone (lwp.mupdClo (Expr := Expr) (Val := Val) β d) := by
  rintro W W' h ⟨i, E, e, Φ⟩
  exact mupd_mono (h _)

theorem lwp.stateInterpClo_monotone :
    Lattice.Monotone (lwp.stateInterpClo (Expr := Expr) (Val := Val) (Ectx := Ectx) β d) := by
  rintro W W' h ⟨i, E, e, Φ⟩
  exact sep_mono_right <| exists_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => imp_mono_right <|
      imp_mono_right <| wand_mono_right <| fupd_mono <| mupdBase_mono <| fupd_mono <|
        sep_mono_right <| mupd_mono (h _)

theorem lwpClo_monotone :
    Lattice.Monotone (lwpClo (Expr := Expr) (Val := Val) (Ectx := Ectx) β d) :=
  fun _ _ h a => or_mono (lwp.bindClo_monotone h a) (or_mono (lwp.weakenClo_monotone h a)
    (or_mono (lwp.mupdClo_monotone h a) (lwp.stateInterpClo_monotone h a)))

omit [InvIn GF U] [ModelIn Idx B] [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Crash Expr State Event Val] in
theorem lwp.bindClo_intro (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)]
    (hE : E' ⊆ E) :
    W (i, E', e, Ψ) ∗ (∀ v, Ψ v -∗ W (i, E, fill K (ofVal v), Φ)) ⊢
      lwp.bindClo W (i, E, fill K e, Φ) := by
  dsimp only [lwp.bindClo]
  iintro ⟨H, HK⟩
  iexists K, E', e, Ψ
  iframe H HK
  ipureintro
  exact ⟨hK, rfl, hE⟩

theorem lwp.weakenClo_intro (hE : E' ⊆ E) :
    W (i, E', e, Ψ) ∗ (∀ v, Ψ v -∗ mupd β d E E (Φ v)) ⊢ lwp.weakenClo β d W (i, E, e, Φ) := by
  dsimp only [lwp.weakenClo]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  iframe %hE H HK

theorem lwp.stateInterpClo_intro (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E'
        iprop(stateInterp σ es tp ∗ mupd β d E' E (W (i, E, e, Φ)))))) ⊢
      lwp.stateInterpClo β d W (i, E, e, Φ) := by
  dsimp only [lwp.stateInterpClo]
  iintro H
  isplitr
  · ipureintro
    exact he
  iexists E'
  iexact H

theorem lwp.bindClo_lwpClo (a : LConf B GF Expr Val) : lwp.bindClo W a ⊢ lwpClo β d W a :=
  or_intro_l

theorem lwp.weakenClo_lwpClo (a : LConf B GF Expr Val) :
    lwp.weakenClo β d W a ⊢ lwpClo (Ectx := Ectx) β d W a :=
  or_intro_l.trans or_intro_r

theorem lwp.mupdClo_lwpClo (a : LConf B GF Expr Val) :
    lwp.mupdClo β d W a ⊢ lwpClo (Ectx := Ectx) β d W a :=
  (or_intro_l.trans or_intro_r).trans or_intro_r

theorem lwp.stateInterpClo_lwpClo (a : LConf B GF Expr Val) :
    lwp.stateInterpClo (Ectx := Ectx) β d W a ⊢ lwpClo β d W a :=
  (or_intro_r.trans or_intro_r).trans or_intro_r

end closure

/-! ## Generalized parameterized coinduction of the step -/

section gupaco

variable {W : LConf B GF Expr Val → iProp B GF}

theorem lwp.le_gupaco_apply (a : LConf B GF Expr Val) :
    W a ⊢ Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W a :=
  Lattice.gpaco_base (r := W) a

theorem lwpStep_le_gupaco_apply (a : LConf B GF Expr Val) :
    lwpStep β d J W a ⊢ Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W a :=
  Std.le_trans (lwpStep_monotone Lattice.gpaco_base) (Lattice.gpaco_step lwpStep_monotone) a

theorem lwpStep_le_lwpStep_gupaco_apply (a : LConf B GF Expr Val) :
    lwpStep β d J W a ⊢
      lwpStep β d J (Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W) a :=
  lwpStep_monotone Lattice.gpaco_base a

theorem lwpClo_gupaco_apply (a : LConf B GF Expr Val) :
    lwpClo β d (Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W) a ⊢
      Lattice.gupaco (lwpStep β d J) (lwpClo β d) W a :=
  Lattice.clo_gpaco_le lwpClo_monotone a

end gupaco

/-! ## Weak compatibility -/

section compatible

variable {W : LConf B GF Expr Val → iProp B GF}

theorem lwp.bindClo_lwpStep (a : LConf B GF Expr Val) :
    lwp.bindClo (lwpStep β d J W) a ⊢
      lwpStep β d J (Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W) a := by
  obtain ⟨i, E, e', Φ⟩ := a
  dsimp only [lwp.bindClo]
  iintro ⟨%K, %E', %e, %Ψ, %h, H, HK⟩
  obtain ⟨hK, rfl, hE⟩ := h
  haveI := hK
  cases hv : toVal e with
  | some v =>
    -- At a value, the continuation takes the step.
    obtain rfl := Iris.ProgramLogic.coe_of_toVal_eq_some hv
    iapply mupd_lwpStep
    icases (BiEntails.of_eq (lwpStep_of_toVal_some (J := J) (W := W) (i := i) (E := E')
      (Φ := Ψ) hv)).1 $$ H with H
    imod mupd_mask_mono hE $$ H with H
    imodintro
    iapply lwpStep_le_lwpStep_gupaco_apply
    iapply HK $$ H
  | none =>
    -- A configuration of `W` under the context, with the continuation, is in bind.
    have hB : ∀ e₁, iprop(W (i, E', e₁, Ψ) ∗
        ∀ v, Ψ v -∗ lwpStep β d J W (i, E, fill K (ofVal v), Φ)) ⊢
        Lattice.gupaco (lwpStep β d J) (lwpClo β d) W (i, E, fill K e₁, Φ) := fun e₁ => by
      iintro ⟨H, HK⟩
      iapply lwpClo_gupaco_apply
      iapply lwp.bindClo_lwpClo
      iapply lwp.bindClo_intro K hE
      isplitl [H]
      · iapply lwp.le_gupaco_apply $$ H
      · iintro %v HΨ
        iapply lwpStep_le_gupaco_apply
        iapply HK $$ HΨ
    iapply lwpStep_bind K hv hE hB lwp.le_gupaco_apply
    iframe H HK

theorem lwp.weakenClo_lwpStep (a : LConf B GF Expr Val) :
    lwp.weakenClo β d (lwpStep β d J W) a ⊢
      lwpStep β d J (Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine exists_elim fun E' => exists_elim fun Ψ => pure_elim _ sep_elim_left fun hE =>
    sep_elim_right.trans (lwpStep_weaken hE (fun _ => ?_) lwp.le_gupaco_apply)
  -- A configuration of `W` at the smaller mask, with the weakening, is in weakening.
  exact (sep_mono_left (lwp.le_gupaco_apply _)).trans <| (lwp.weakenClo_intro hE).trans <|
    (lwp.weakenClo_lwpClo _).trans (lwpClo_gupaco_apply _)

theorem lwp.mupdClo_lwpStep (a : LConf B GF Expr Val) :
    lwp.mupdClo β d (lwpStep β d J W) a ⊢
      lwpStep β d J (Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact mupd_lwpStep.trans (lwpStep_le_lwpStep_gupaco_apply _)

theorem lwp.stateInterpClo_lwpStep (a : LConf B GF Expr Val) :
    lwp.stateInterpClo β d (lwpStep β d J W) a ⊢
      lwpStep β d J (Lattice.gupaco (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine Entails.trans ?_ (lwpStep_le_lwpStep_gupaco_apply _)
  dsimp only [lwp.stateInterpClo]
  iintro ⟨%he, %E', H⟩
  iapply mupdAt_lwpStep he
  iapply lwp.mupdAt_of_stateInterp
  iexact H

theorem lwpClo_wcompatible :
    Lattice.WCompatible (lwpStep β d J) (lwpClo (Ectx := Ectx) β d) :=
  ⟨lwpClo_monotone, fun _ a =>
    or_elim (lwp.bindClo_lwpStep a) (or_elim (lwp.weakenClo_lwpStep a)
      (or_elim (lwp.mupdClo_lwpStep a) (lwp.stateInterpClo_lwpStep a)))⟩

end compatible

end Lantana

end
