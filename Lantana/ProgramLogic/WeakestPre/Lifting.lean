/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Based on Iris-Lean's `Iris.ProgramLogic.Lifting`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Fernando Leal
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.ProgramLogic.Obligations.ForestRules
public import Lantana.ProgramLogic.WeakestPre.WeakestPre

/-! # Lifting lemmas

The steps of the operational semantics as rules of `glwp β d J r g`: the reduct and the forked
threads continue at the hypotheses `g, g`, and each step carries the obligation interface: the
bill and its fuel, the witnesses, the counts of the fairness assumptions it grants and the nodes of
the threads it crashes or recovers. One root over the history and the temporal interpretation
runs the rounds of the step, for any family of configurations (`lwpPre_lift_step_nodes`); the
other forms follow from it. The suffix `_nodes` marks the forms in which the thread hands in the
nodes of the threads the step crashes and receives those it recovers (`Th.nodes`); the others are
over the state interpretation (`_si`), with the bill after the step (`_late`), in the shape of
Iris-Lean's `wp_lift_step` (`_fupd`), with a model update in front of the step (`_mupd`), for
steps that keep the statuses (`_or_crashed`) and also grant nothing (no suffix). Last comes the
atomic step. After Iris-Lean's `Iris.ProgramLogic.Lifting`; see `docs/program-logic.md`, §3.

## Main statements
`lwpPre_lift_step_nodes`, `glwp_lift_step_nodes`, `glwp_lift_step_or_crashed`,
`glwp_lift_step_si`, `glwp_lift_step_nodes_si_late`, `glwp_lift_step_nodes_si`,
`glwp_lift_step_nodes_fupd`, `glwp_lift_step_or_crashed_fupd_mupd`, `glwp_lift_step_fupd`,
`glwp_lift_atomic_step` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext coe_of_toVal_eq_some)
open Iris.ProgramLogic.PrimStep (primStep Reducible)
open Iris.ProgramLogic.EvContext (fill)
open Lantana.Model
open Fairness.FairnessAssumption (GrantsOnly)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E E₁ E₂ : NSet Name} {e₁ : Expr} {Φ : Val → iProp B GF}

/-! ## The root -/

/-- One step of the step functional, for any family `W`: after each step, the thread pays its bill
or, crashed, steps for free, with the counts `c` of the assumptions the step grants and its
fairness witnesses; it hands in the nodes of the threads the step crashes and receives those it
recovers, and the reduct and the forked threads continue in `W`. -/
theorem lwpPre_lift_step_nodes {W : LConf B GF Expr Val → iProp B GF} (he : toVal e₁ = none) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp β d h n σ₁ tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              mupdBase β d (n + 1) iprop(
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  mupdFancy β d ∅ E (n + 1)
                    iprop(historyTInterp β d (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)])
                        (n + 1) σ₂ (tp.set i (fill K e₂) ++ efs) ∗
                      mupd β d E E iprop(W (i, E, e₂, Φ) ∗
                        [∗list] j ↦ ef ∈ efs,
                          W (tp.length + j, ⊤, ef, lwp.liftTerm (tp.length + j) L.forkPost))))))))))
      ⊢ lwpPre β d W (i, E, e₁, Φ) := by
  rw [lwpPre_of_toVal_none he]
  unfold lwp.step
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  iapply fupd_mprog
  imod H $$ %es %e₂ %σ₂ %efs %hstep with ⟨%D, %D', HD, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  -- The physical round, the same whether the thread pays or steps for free.
  ihave H : thCarriers i D' -∗ Wit.creds R -∗
      Fair.counts (fun f => (c f).map (· +
        (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
      Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
      fupd β d ∅ ∅ (mphys β d n (n + 1) tp.length (tp.length + efs.length) (Cfg.Crashed (tp, σ₁))
        (Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂))
        (mupdBase β d (n + 1) (fupd β d ∅ E iprop(
          historyTInterp β d (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
            (tp.set i (fill K e₂) ++ efs) ∗
          W (i, E, e₂, Φ) ∗
          [∗list] j ↦ ef ∈ efs,
            W (tp.length + j, ⊤, ef, lwp.liftTerm (tp.length + j) L.forkPost))))) $$ [H]
  · iintro HD HW Hc HRf
    imodintro
    iapply step_physical n (n + 1) tp.length (tp.length + efs.length) _ _ _ (Nat.le_succ n)
      (Nat.le_add_right _ _) (fun _ hj => Cfg.not_crashed_of_le hj)
    iintro Hforks
    ihave Hforks := (bigSepL_range'_sub (Ψ := fun j => iprop(thActive j ∗ thKids j ∅ ∗
      thCarriers j ∅)) tp.length efs.length).mp $$ Hforks
    ispecialize H $$ HD HW Hc HRf Hforks
    imodintro
    iapply mupdBase_wand $$ [] H
    iintro ⟨Hin, Hout⟩
    iframe Hin
    iintro Hout'
    ispecialize Hout $$ Hout'
    iapply fupd_mupdBase_elim
    iapply mupdFancy_elim $$ Hout
    iintro ⟨Hσ, H⟩
    ihave H := mupd_elim E E _ _ _ _ _ $$ H Hσ
    iunfold mupdFancy at H
    iexact H
  icases HF with (⟨HF, %hD⟩ | %⟨hcr, hD⟩)
  · subst hD
    iapply step_progress n tp.length _ _ i D' R Rf c _ hc $$ HD HF HR Hc HRf H
  · subst hD
    iapply step_progress_crashed n tp.length _ _ hcr D R Rf c _ hc $$ HD HR Hc HRf H

/-- The most general lifting lemma: `lwpPre_lift_step_nodes` for the weakest precondition, whose
reduct and forked threads continue at the hypotheses `g, g`. -/
theorem glwp_lift_step_nodes (he : toVal e₁ = none) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp β d h n σ₁ tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              mupdBase β d (n + 1) iprop(
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  mupdFancy β d ∅ E (n + 1)
                    iprop(historyTInterp β d (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)])
                        (n + 1) σ₂ (tp.set i (fill K e₂) ++ efs) ∗
                      mupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                        [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                          (lwp.liftTerm (tp.length + j) L.forkPost))))))))))
      ⊢ glwp β d J r g i E e₁ Φ :=
  (lwpPre_lift_step_nodes (W := glwpConf β d J g g) he).trans lwpPre_glwp

/-! ## Steps over the history and the temporal interpretation -/

/-- `glwp_lift_step_nodes` for a step that keeps the statuses: no node goes in or comes out, and,
having seen the configuration, the thread pays its bill or, crashed, steps for free. -/
theorem glwp_lift_step_or_crashed (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp β d h n σ₁ tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D D', thCarriers i D ∗
          (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat), Wit.layers R ∗ Fair.counts c ∗
            Fair.witnesses Rf ∗
          ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜GrantsOnly (fun f => (c f).isSome)
              (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              mupdFancy β d ∅ E (n + 1)
                iprop(historyTInterp β d (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
                    (tp.set i (fill K e₂) ++ efs) ∗
                  mupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                    [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                      (lwp.liftTerm (tp.length + j) L.forkPost))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes he
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  iapply mupdBase_wand $$ [] H
  iintro ⟨%hred, %D, %D', HD, HF, %R, %Rf, %c, HR, Hc, HRf, H⟩
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  imod H $$ %es %e₂ %σ₂ %efs %hstep with ⟨%hc, H⟩
  imodintro
  iexists D, D'
  iframe HD HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HD HW Hc HRf Hforks
  ispecialize H $$ HD HW Hc HRf Hforks
  iapply mupdBase_intro
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es e₂ σ₂ efs hK hi hstep) $$ H

/-- A step that keeps the statuses and grants nothing, for a thread that pays its bill. -/
theorem glwp_lift_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp β d h n σ₁ tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i D -∗ Wit.creds R -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              mupdFancy β d ∅ E (n + 1)
                iprop(historyTInterp β d (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
                    (tp.set i (fill K e₂) ++ efs) ∗
                  mupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                    [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                      (lwp.liftTerm (tp.length + j) L.forkPost))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_or_crashed he hkeep
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  ihave Hc := Fair.counts_none (B := B) (GF := GF) (Idx := Idx)
  imodintro
  iapply mupdBase_wand $$ [Hc] H
  iintro ⟨%hred, %D, HD, HF, %R, HR, H⟩
  isplitr
  · ipureintro
    exact hred
  iexists D, D
  iframe HD
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iexists R, ∅, fun _ => none
  iframe HR Hc
  isplitr
  · iapply Fair.witnesses_empty
  iintro %es %e₂ %σ₂ %efs %hstep
  imod H $$ %es %e₂ %σ₂ %efs %hstep with ⟨%hu, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hu.mono fun _ => False.elim
  iintro HD HW - - Hforks
  iapply H $$ HD HW Hforks

/-! ## Steps over the state interpretation -/

/-- `glwp_lift_step` over the state interpretation, with no model update around the step: the
state interpretation after the events `es` so far is at `es ++ es'` after a step that emits
`es'`. -/
theorem glwp_lift_step_si (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i D -∗ Wit.creds R -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                mupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                  [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                    (lwp.liftTerm (tp.length + j) L.forkPost)))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step he hkeep
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  icases historyTInterp_step h n σ₁ tp $$ Hσ with ⟨Hs, Hσ⟩
  imod H $$ %K %σ₁ %(histEvents h) %tp %hK %hi Hs with ⟨%hred, %D, HD, HF, %R, HR, H⟩
  imodintro
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hu
  iintro HD HW Hforks
  ispecialize H $$ HD HW Hforks
  iapply fupd_mupdFancy
  imod H with ⟨Hs, H⟩
  imod Hσ $$ %σ₂ %(tp.set i (fill K e₂) ++ efs) %es' Hs with Hσ
  imodintro
  iframe Hσ H

/-- `glwp_lift_step_nodes_si_late` with a base model update at the step's position `n` between
the opening of the state interpretation and the step. -/
theorem glwp_lift_step_nodes_si_late_mupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ ∅ iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                mupd β d ∅ ∅ iprop(Th.nodes (tp.length + efs.length) (fun j =>
                    ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                  (Th.nodes (tp.length + efs.length) (fun j =>
                      Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                    mupd β d ∅ E iprop(glwp β d J g g i E e₂ Φ ∗
                      [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                        (lwp.liftTerm (tp.length + j) L.forkPost))))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes he
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  icases historyTInterp_step h n σ₁ tp $$ Hσ with ⟨Hs, Hσ⟩
  imod H $$ %K %n %σ₁ %(histEvents h) %tp %hK %hi Hs with H
  imodintro
  iapply mupdBase_wand $$ [Hσ] H
  iintro ⟨%hred, H⟩
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%D, %D', HD, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists D, D'
  iframe HD HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HD HW Hc HRf Hforks
  ispecialize H $$ HD HW Hc HRf Hforks
  iapply fupd_mupdBase_elim
  imod H with ⟨Hs, H⟩
  imod Hσ $$ %σ₂ %(tp.set i (fill K e₂) ++ efs) %es' Hs with Hσ
  imodintro
  -- The model update at the empty mask, at the view after the step.
  ihave H := mupd_elim ∅ ∅ _ _ _ _ _ $$ H Hσ
  iunfold mupdFancy at H
  imod H with H
  imod H with H
  imod H with ⟨Hσ, Hin, Hout⟩
  imodintro
  iframe Hin
  iintro Hin'
  ispecialize Hout $$ Hin'
  ihave H := mupd_elim ∅ E _ _ _ _ _ $$ Hout Hσ
  iunfold mupdFancy at H
  iunfold mupdFancy
  imod H with H
  imodintro
  imod H with H
  imodintro
  imod H with ⟨Hσ, H⟩
  imodintro
  iframe Hσ
  iapply mupd_intro $$ H

/-- `glwp_lift_step_nodes_si` with the bill, the witnesses and the counts presented after the
step, and the state interpretation asked back once they and the forked threads' pieces have come
back. -/
theorem glwp_lift_step_nodes_si_late (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ ∅ iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                mupd β d ∅ ∅ iprop(Th.nodes (tp.length + efs.length) (fun j =>
                    ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                  (Th.nodes (tp.length + efs.length) (fun j =>
                      Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                    mupd β d ∅ E iprop(glwp β d J g g i E e₂ Φ ∗
                      [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                        (lwp.liftTerm (tp.length + j) L.forkPost)))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_si_late_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

/-- `glwp_lift_step_nodes` over the state interpretation; the update inside the physical round
is a model update at the empty mask. -/
theorem glwp_lift_step_nodes_si (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D D', thCarriers i D ∗
          (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat), Wit.layers R ∗ Fair.counts c ∗
            Fair.witnesses Rf ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜GrantsOnly (fun f => (c f).isSome)
              (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
            stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              mupd β d ∅ ∅ iprop(
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  fupd β d ∅ E (mupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                    [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                      (lwp.liftTerm (tp.length + j) L.forkPost)))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_si_late he
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, %D, %D', HD, HF, %R, %Rf, %c, HR, Hc, HRf, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hc, Hs, H⟩
  imodintro
  iexists D, D'
  iframe HD HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HD HW Hc HRf Hforks
  ispecialize H $$ HD HW Hc HRf Hforks
  imodintro
  iframe Hs
  iapply mupd_wand $$ [] H
  iintro ⟨Hout, Hin⟩
  iframe Hout
  iintro Hin'
  iapply mupd_fupd_left $$ [Hin Hin']
  iapply Hin $$ Hin'

/-! ## Steps in the shape of Iris-Lean's `wp_lift_step` -/

/-- `glwp_lift_step_nodes_fupd` with a base model update at the step's position `n` between the
opening of the state interpretation and the step. -/
theorem glwp_lift_step_nodes_fupd_mupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  fupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                    [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                      (lwp.liftTerm (tp.length + j) L.forkPost)))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_si_late_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%D, %D', HD, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists D, D'
  iframe HD HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HD HW Hc HRf Hforks
  ispecialize H $$ HD HW Hc HRf Hforks
  imod H with ⟨Hs, Hout, Hin⟩
  iapply fupd_mask_intro empty_subset
  iintro Hclose
  iframe Hs
  iapply mupd_intro
  iframe Hout
  iintro Hin'
  iapply mupd_fupd_left
  imod Hclose
  imod Hin $$ Hin' with H
  imodintro
  iapply mupd_intro $$ H

/-- `glwp_lift_step_nodes_si_late` in the shape of Iris-Lean's `wp_lift_step`: once the bill has
come back, a masked update back to `E` that returns the state interpretation, the nodes of the
threads the step crashes, and the continuation, which receives the nodes of the threads it
recovers. -/
theorem glwp_lift_step_nodes_fupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  fupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                    [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                      (lwp.liftTerm (tp.length + j) L.forkPost))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_fupd_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

/-- `glwp_lift_step_or_crashed_fupd` with a base model update at the step's position `n` between
the opening of the state interpretation and the step. -/
theorem glwp_lift_step_or_crashed_fupd_mupd (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                glwp β d J g g i E e₂ Φ ∗
                [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                  (lwp.liftTerm (tp.length + j) L.forkPost)))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_fupd_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%D, %D', HD, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists D, D'
  iframe HD HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HD HW Hc HRf Hforks
  ispecialize H $$ HD HW Hc HRf Hforks
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep)
  imodintro
  iexact H

/-- `glwp_lift_step_nodes_fupd` for a step that keeps the statuses: no node goes in or comes out,
and the thread pays its bill or, crashed, steps for free and gets its bill back empty. -/
theorem glwp_lift_step_or_crashed_fupd (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                glwp β d J g g i E e₂ Φ ∗
                [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                  (lwp.liftTerm (tp.length + j) L.forkPost))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_or_crashed_fupd_mupd he hkeep
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

/-- `glwp_lift_step_nodes_fupd` for a step that keeps the statuses and grants nothing, by a
thread that pays its bill. -/
theorem glwp_lift_step_fupd (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
            (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
          ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          (thCarriers i D -∗ Wit.creds R -∗
            ([∗list] j ∈ List.range efs.length,
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                thCarriers (tp.length + j) ∅) -∗
            fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
              glwp β d J g g i E e₂ Φ ∗
              [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                (lwp.liftTerm (tp.length + j) L.forkPost))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_fupd he
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, %D, HD, HF, %R, HR, H⟩
  ihave Hc := Fair.counts_none (B := B) (GF := GF) (Idx := Idx)
  imodintro
  iexists D, D
  iframe HD
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iexists R, ∅, fun _ => none
  iframe HR Hc
  isplitr
  · ipureintro
    exact hu.mono fun _ => False.elim
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD HW - - Hforks
  ispecialize H $$ HD HW Hforks
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep)
  imodintro
  iexact H

/-! ## Atomic steps -/

/-- An atomic step that grants nothing: the thread reaches a value, and the masks may change
around the step. -/
theorem glwp_lift_atomic_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E₁ E₂ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i D -∗ Wit.creds R -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d E₂ E₁ iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                mupd β d E₁ E₁ iprop((∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
                  [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                    (lwp.liftTerm (tp.length + j) L.forkPost)))))))
      ⊢ glwp β d J r g i E₁ e₁ Φ := by
  iintro H
  iapply glwp_lift_step_si he hkeep
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, %D, HD, HF, %R, HR, H⟩
  iapply fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact hred
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hu
  iintro HD HW Hforks
  ispecialize H $$ HD HW Hforks
  imod Hclose
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  imod H with ⟨⟨%v, %hv, HΦ⟩, Hefs⟩
  imodintro
  iframe Hefs
  rw [← coe_of_toVal_eq_some hv]
  iapply glwp_value $$ HΦ

end Lantana

end
