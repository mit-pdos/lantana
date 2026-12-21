/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.WeakestPre

/-! # Simulation and a persistent frame

Simulation of the weakest precondition along an adjunction that maps its closure into a closure
(`glwp_sim`). Under a persistent proposition the call specification may change
(`glwp_mono_callSpec_persistent`), by simulation along `R ∗ ·`: the step functional, one step
and the closure keep a persistent frame. No rule relates two bounds: every weakest precondition of
a signature is under one bound. See `docs/program-logic.md`, §2.4.

## Main statements
`glwp_sim`, `lwpPre_sep_persistent`, `lwpStep_sep_persistent`, `lwpClo_sep_persistent`,
`glwp_mono_callSpec_persistent` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ## Simulation

Along a map `ρ` into another complete lattice, such as the weakest precondition of another
language along a compiler. -/

section simulation

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val}
variable {L₂ : Type _} [Lattice.CompleteLattice L₂] {F₂ clo₂ : L₂ → L₂}
  {ρ : (LConf B GF Expr Val → iProp B GF) → L₂} {ρ' : L₂ → LConf B GF Expr Val → iProp B GF}
  {r g : LConf B GF Expr Val → iProp B GF} {r₂ g₂ : L₂}

/-- Simulation: along `ρ`, a left adjoint (`hρ`) that maps the closure into the closure `clo₂`
(`hclo`) and one step into the coinduction of `F₂` (`hstep`), the weakest precondition is below
the coinduction of `F₂` at the images of its hypotheses. -/
theorem glwp_sim (hF₂ : Lattice.Monotone F₂) (hclo₂ : Lattice.Monotone clo₂)
    (hρ : ∀ W y, ρ W ≤ y ↔ W ≤ ρ' y) (hclo : ∀ W, ρ (lwpClo (Ectx := Ectx) β d W) ≤ clo₂ (ρ W))
    (hstep : ∀ W, ρ (lwpStep β d J W) ≤ Lattice.gpaco F₂ clo₂ r₂ (ρ W))
    (hr : ρ r ≤ Lattice.gpaco F₂ clo₂ r₂ g₂) (hg : ρ g ≤ g₂) :
    ρ (glwpConf β d J r g) ≤ Lattice.gpaco F₂ clo₂ r₂ g₂ :=
  Lattice.gpaco_sim lwpStep_monotone hF₂ hclo₂ hρ hclo hstep hr hg

end simulation

/-! ## A persistent frame -/

section frame

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {R : iProp B GF} [Persistent R]
  {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
  {Φ : Val → iProp B GF}

/-- A step of the program keeps a persistent frame: every thread it leaves holds it. -/
theorem lwpPre_sep_persistent :
    R ∗ lwpPre β d W (i, E, e, Φ) ⊢ lwpPre β d (fun a => iprop(R ∗ W a)) (i, E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [lwpPre_of_toVal_some h, lwpPre_of_toVal_some h]
    exact sep_elim_right
  | none =>
    have hfork : ∀ (len : Nat) (efs : List Expr),
        R ∗ ([∗list] j ↦ ef ∈ efs, W (len + j, ⊤, ef, lwp.liftTerm (len + j) L.forkPost)) ⊢
          [∗list] j ↦ ef ∈ efs, iprop(R ∗ W (len + j, ⊤, ef, lwp.liftTerm (len + j) L.forkPost)) :=
      fun _ _ => (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
        (BigSepL.bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans
        BigSepL.bigSepL_sep_eqv.2
    rw [lwpPre_of_toVal_none h, lwpPre_of_toVal_none h]
    iintro ⟨#HR, H⟩
    iapply lwp.step_wand $$ [] H
    iintro %e₂ %len %efs ⟨H, Hefs⟩
    iframe HR H
    iapply hfork
    iframe HR Hefs

/-- One step keeps a persistent frame, into the family with the frame, when each call of `J` with
the frame is a call of `J'` into the family with the frame (`h`). -/
theorem lwpStep_sep_persistent {J' : LCallSpec B GF Expr Val}
    (h : ∀ W i E e Q, R ∗ J.spec W i E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) i E e Q)
    (a : LConf B GF Expr Val) :
    R ∗ lwpStep β d J W a ⊢ lwpStep β d J' (fun a => iprop(R ∗ W a)) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v =>
    rw [lwpStep_of_toVal_some he, lwpStep_of_toVal_some he]
    exact sep_elim_right
  | none =>
    rw [lwpStep_of_toVal_none he, lwpStep_of_toVal_none he]
    refine sep_comm.1.trans (lwp.mupdAt_frame_right.trans (lwp.mupdAt_mono ?_))
    refine sep_comm.1.trans (sep_or_left.1.trans (or_mono lwpPre_sep_persistent ?_))
    rw [LCallSpec.call_eq, LCallSpec.call_eq]
    iintro ⟨#HR, %K, %e', %hK, H⟩
    iexists K, e'
    iframe %hK
    iapply J'.wand
    isplitl [H]
    · iapply h
      iframe HR H
    · iintro %v Hv
      iframe HR Hv

/-- The closure keeps a persistent frame. -/
theorem lwpClo_sep_persistent (a : LConf B GF Expr Val) :
    R ∗ lwpClo (Ectx := Ectx) β d W a ⊢ lwpClo β d (fun a => iprop(R ∗ W a)) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine sep_or_left.1.trans (or_mono ?_ (sep_or_left.1.trans (or_mono ?_
    (sep_or_left.1.trans (or_mono mupd_frame_left ?_)))))
  · dsimp only [lwp.bindClo]
    iintro ⟨#HR, %K, %E', %e₀, %Ψ, %h, H, HK⟩
    iexists K, E', e₀, Ψ
    iframe %h HR H
    iintro %v HΨ
    iapply HK $$ HΨ
  · dsimp only [lwp.weakenClo]
    iintro ⟨#HR, %E', %Ψ, %h, H, HK⟩
    iexists E', Ψ
    iframe %h HR H HK
  · dsimp only [lwp.stateInterpClo]
    iintro ⟨HR, %he, %E', H⟩
    iframe %he
    iexists E'
    iintro %K %n %σ %es %tp %hK %hi Hs
    imod H $$ %K %n %σ %es %tp %hK %hi Hs with H
    imodintro
    iapply mupdBase_wand $$ [HR] H
    iintro H
    imod H with ⟨Hs, H⟩
    imodintro
    iframe Hs
    iapply mupd_frame_left
    iframe HR H

/-- Under a persistent `R`, the call specification may change to one whose calls, with `R`, give
the calls of `J` into the family with `R` (`h`). -/
theorem glwp_mono_callSpec_persistent {J' : LCallSpec B GF Expr Val}
    {r g : LConf B GF Expr Val → iProp B GF}
    (h : ∀ W i E e Q, R ∗ J.spec W i E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) i E e Q) :
    R ∗ glwp β d J r g i E e Φ ⊢ glwp β d J' r g i E e Φ := by
  have hρ : ∀ W W' : LConf B GF Expr Val → iProp B GF,
      (fun a => iprop(R ∗ W a)) ≤ W' ↔ W ≤ fun a => iprop(R -∗ W' a) := fun W W' => by
    rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
    exact ⟨fun h a => wand_intro (sep_comm.1.trans (h a)), fun h a => wand_elim_swap (h a)⟩
  refine Lattice.pi_le_iff_entails.1 (glwp_sim (ρ := fun W a => iprop(R ∗ W a))
    (ρ' := fun W' a => iprop(R -∗ W' a)) (F₂ := lwpStep β d J') (clo₂ := lwpClo β d) (r₂ := r)
    (g₂ := g) lwpStep_monotone lwpClo_monotone hρ ?_ ?_ ?_ ?_) (i, E, e, Φ)
  · exact fun W => Lattice.pi_le_iff_entails.2 (lwpClo_sep_persistent (W := W))
  · intro W
    refine Lattice.pi_le_iff_entails.2 fun a => ?_
    have hW : ∀ a, iprop(R ∗ W a) ⊢
        glwpConf β d J' (fun a => iprop(R ∗ W a)) (fun a => iprop(R ∗ W a)) a := fun _ =>
      glwp_base (r := fun a => iprop(R ∗ W a))
    exact (lwpStep_sep_persistent h a).trans <| (lwpStep_monotone hW a).trans glwp_step
  · exact Lattice.pi_le_iff_entails.2 fun _ => sep_elim_right.trans glwp_base
  · exact Lattice.pi_le_iff_entails.2 fun _ => sep_elim_right

end frame

end Lantana

end
