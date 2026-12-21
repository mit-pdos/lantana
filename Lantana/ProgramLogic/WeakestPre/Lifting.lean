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

public import Lantana.ProgramLogic.WeakestPreRules

/-! # Lifting lemmas

The steps of the operational semantics as rules of `lWP[J]⟨r, g⟩`: the reduct and the forked
threads continue at `⟨g, g⟩`, and each step carries the obligation interface, the bill and its
fuel, the witnesses, the counts of the fairness assumptions it grants and the nodes of the
threads it crashes or recovers. One root over the history interpretation runs the rounds of the
step; the other forms follow from it. The suffix `_nodes` marks the forms in which the thread
hands in the nodes of the threads the step crashes and receives those it recovers (`Th.nodes`);
the others are over the state interpretation (`_si`), with the bill after the step (`_late`), in
the shape of Iris-Lean's `wp_lift_step` (`_fupd`), with a model update in front of the step
(`_mupd`), for steps that keep the statuses (`_or_crashed`) and also grant nothing (no suffix).
Last come the stuck and atomic steps.
After Iris-Lean's `Iris.ProgramLogic.Lifting`; see `docs/program-logic.md`, §3.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Ordinals Ordinal
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (GrantsOnly)

section Lifting

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

variable {s : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e e₁ : Expr} {Φ : Val → PROP}
  {J : lwp.CallSpec_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}

/-- The most general lifting lemma: after each step, the thread pays its bill or, crashed, steps
for free, with the counts `c` of the assumptions the step grants and its fairness witnesses; it
hands in the nodes of the threads the step crashes and receives those it recovers. -/
theorem lwp_lift_step_nodes (he : toVal e₁ = none) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp h n σ₁ tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              |=[n + 1]=>m
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  mupdFancy ∅ E (n + 1)
                    iprop(historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1)
                        σ₂ (tp.set i (fill K e₂) ++ efs) ∗
                      |={E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                        [∗list] j ↦ ef ∈ efs,
                          lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                            {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_step_intro
  rw [lwp.pre_of_toVal_none he]
  unfold lwp.step
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  iapply fupd_mprog
  imod H $$ %es %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  ihave H : thCarriers i G' -∗ Wit.creds R -∗
      Fair.counts (fun f => (c f).map (· +
        (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
      Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)) Rf
        ={∅}=∗
      mphys n (n + 1) tp.length (tp.length + efs.length) (Cfg.Crashed (tp, σ₁))
        (Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂))
        (|=[n + 1]=>m |={∅,E}=>
          historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
            (tp.set i (fill K e₂) ++ efs) ∗
          lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
          [∗list] j ↦ ef ∈ efs,
            lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
              {{ lwp.liftTerm (tp.length + j) L.forkPost }}) $$ [H]
  · iintro HG HW Hc HRf
    imodintro
    iapply step_physical n (n + 1) tp.length (tp.length + efs.length) _ _ _ (Nat.le_succ n)
      (Nat.le_add_right _ _) (fun _ hj => Cfg.not_crashed_of_le hj)
    iintro Hforks
    ihave Hforks := (bigSepL_range'_sub (Ψ := fun j => iprop(thActive j ∗ thKids j ∅ ∗
      thCarriers j ∅)) tp.length efs.length).mp $$ Hforks
    ispecialize H $$ HG HW Hc HRf Hforks
    imodintro
    iapply mupdBase_wand $$ [] H
    iintro ⟨Hin, Hout⟩
    iframe Hin
    iintro Hout'
    ispecialize Hout $$ Hout'
    iapply fupd_mupdBase_elim
    iapply mupdFancy_elim $$ Hout
    iintro ⟨Hσ, H⟩
    iapply mupd_elim $$ H Hσ
  icases HF with (⟨HF, %hG⟩ | %⟨hcr, hG⟩)
  · subst hG
    iapply step_progress n tp.length _ _ i G' R Rf c _ hc $$ HG HF HR Hc HRf H
  · subst hG
    iapply step_progress_crashed n tp.length _ _ hcr G R Rf c _ hc $$ HG HR Hc HRf H

/-- `lwp_lift_step_nodes` for a step that keeps the statuses: no node goes in or comes out, and,
having seen the configuration, the thread pays its bill or, crashed, steps for free. -/
theorem lwp_lift_step_or_crashed (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp h n σ₁ tp ={E,∅}=∗ |=[n]=>m
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G G', thCarriers i G ∗
          (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat), Wit.layers R ∗ Fair.counts c ∗
            Fair.witnesses Rf ∗
          ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜GrantsOnly (fun f => (c f).isSome)
              (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              mupdFancy ∅ E (n + 1)
                iprop(historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
                    (tp.set i (fill K e₂) ++ efs) ∗
                  |={E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                    [∗list] j ↦ ef ∈ efs,
                      lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                        {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes he
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  iapply mupdBase_wand $$ [] H
  iintro ⟨%hred, %G, %G', HG, HF, %R, %Rf, %c, HR, Hc, HRf, H⟩
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  imod H $$ %es %e₂ %σ₂ %efs %hstep with ⟨%hc, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  iapply mupdBase_intro
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es e₂ σ₂ efs hK hi hstep) $$ H

/-- A step that keeps the statuses and grants nothing, for a thread that pays its bill. -/
theorem lwp_lift_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp h n σ₁ tp ={E,∅}=∗ |=[n]=>m
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i G -∗ Wit.creds R -∗
            ([∗list] j ∈ List.range efs.length,
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗ thCarriers (tp.length + j) ∅) -∗
            (mupdFancy ∅ E (n + 1)
              iprop(historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
                  (tp.set i (fill K e₂) ++ efs) ∗
                |={E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                  [∗list] j ↦ ef ∈ efs,
                    lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                      {{ lwp.liftTerm (tp.length + j) L.forkPost }})))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_or_crashed he hkeep
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imod Fair.counts_none (PROP := PROP) (Idx := Idx) with Hc
  imodintro
  iapply mupdBase_wand $$ [Hc] H
  iintro ⟨%hred, %G, HG, HF, %R, HR, H⟩
  isplitr
  · ipureintro
    exact hred
  iexists G, G
  iframe HG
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
  iintro HG HW - - Hforks
  iapply H $$ HG HW Hforks

/-- `lwp_lift_step` over the state interpretation, with no model update around the step: the
state interpretation after the events `es` so far is at `es ++ es'` after a step that emits
`es'`. -/
theorem lwp_lift_step_si (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i G -∗ Wit.creds R -∗
            ([∗list] j ∈ List.range efs.length,
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗ thCarriers (tp.length + j) ∅) -∗
            (|={∅,E}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
              |={E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                    {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step he hkeep
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  icases historyTInterp_step h n σ₁ tp $$ Hσ with ⟨Hs, Hσ⟩
  imod H $$ %K %σ₁ %(histEvents h) %tp %hK %hi Hs with ⟨%hred, %G, HG, HF, %R, HR, H⟩
  imodintro
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists G
  iframe HG HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hu
  iintro HG HW Hforks
  ispecialize H $$ HG HW Hforks
  iapply fupd_mupdFancy
  imod H with ⟨Hs, H⟩
  imod Hσ $$ %σ₂ %(tp.set i (fill K e₂) ++ efs) %es' Hs with Hσ
  imodintro
  iframe Hσ H

/-- `lwp_lift_step_nodes_si_late` with a base model update at the step's position `n` between the
opening of the state interpretation and the step. -/
theorem lwp_lift_step_nodes_si_late_mupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              (|={∅}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                |={∅}=>m (Th.nodes (tp.length + efs.length) (fun j =>
                    ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                  (Th.nodes (tp.length + efs.length) (fun j =>
                      Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                    |={∅,E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                      [∗list] j ↦ ef ∈ efs,
                        lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                          {{ lwp.liftTerm (tp.length + j) L.forkPost }})))))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes he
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
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  iapply fupd_mupdBase_elim
  imod H with ⟨Hs, H⟩
  imod Hσ $$ %σ₂ %(tp.set i (fill K e₂) ++ efs) %es' Hs with Hσ
  imodintro
  imod mupd_elim $$ H Hσ with H
  imod H with H
  imod H with ⟨Hσ, Hin, Hout⟩
  imodintro
  iframe Hin
  iintro Hin'
  ispecialize Hout $$ Hin'
  unfold mupdFancy
  imod mupd_elim $$ Hout Hσ with H
  imodintro
  imod H with H
  imodintro
  imod H with ⟨Hσ, H⟩
  imodintro
  iframe Hσ
  iapply mupd_intro $$ H

/-- `lwp_lift_step_nodes_si` with the bill, the witnesses and the counts presented after the step,
and the state interpretation asked back once they and the forked threads' pieces have come back. -/
theorem lwp_lift_step_nodes_si_late (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              (|={∅}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                |={∅}=>m (Th.nodes (tp.length + efs.length) (fun j =>
                    ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                  (Th.nodes (tp.length + efs.length) (fun j =>
                      Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                    |={∅,E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                      [∗list] j ↦ ef ∈ efs,
                        lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                          {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes_si_late_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

/-- `lwp_lift_step_nodes` over the state interpretation; the update inside the physical round is a
model update at the empty mask. -/
theorem lwp_lift_step_nodes_si (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G G', thCarriers i G ∗
          (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat), Wit.layers R ∗ Fair.counts c ∗
            Fair.witnesses Rf ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜GrantsOnly (fun f => (c f).isSome)
              (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
            stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              (|={∅}=>m
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  |={∅,E}=> |={E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                    [∗list] j ↦ ef ∈ efs,
                      lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                        {{ lwp.liftTerm (tp.length + j) L.forkPost }})))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes_si_late he
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, %G, %G', HG, HF, %R, %Rf, %c, HR, Hc, HRf, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hc, Hs, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  imodintro
  iframe Hs
  iapply mupd_wand $$ [] H
  iintro ⟨Hout, Hin⟩
  iframe Hout
  iintro Hin'
  iapply mupd_fupd_left $$ [Hin Hin']
  iapply Hin $$ Hin'

/-- `lwp_lift_step_nodes_fupd` with a base model update at the step's position `n` between the
opening of the state interpretation and the step. -/
theorem lwp_lift_step_nodes_fupd_mupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              |={∅,E}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j)
                  ={E}=∗ lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                    [∗list] j ↦ ef ∈ efs,
                      lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                        {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes_si_late_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  imod H with ⟨Hs, Hout, Hin⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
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

/-- `lwp_lift_step_nodes_si_late` in the shape of Iris-Lean's `wp_lift_step`: once the bill has come
back, a fancy update back to `E` that returns the state interpretation, the nodes of the threads
the step crashes, and the continuation, which receives the nodes of the threads it recovers. -/
theorem lwp_lift_step_nodes_fupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              |={∅,E}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j)
                  ={E}=∗ lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                    [∗list] j ↦ ef ∈ efs,
                      lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                        {{ lwp.liftTerm (tp.length + j) L.forkPost }})))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes_fupd_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

/-- `lwp_lift_step_or_crashed_fupd` with a base model update at the step's position `n` between
the opening of the state interpretation and the step. -/
theorem lwp_lift_step_or_crashed_fupd_mupd (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              |={∅,E}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                    {{ lwp.liftTerm (tp.length + j) L.forkPost }})))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes_fupd_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep)
  imodintro
  iexact H

/-- `lwp_lift_step_nodes_fupd` for a step that keeps the statuses: no node goes in or comes out,
and the thread pays its bill or, crashed, steps for free and gets its bill back empty. -/
theorem lwp_lift_step_or_crashed_fupd (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              |={∅,E}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                    {{ lwp.liftTerm (tp.length + j) L.forkPost }}))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_or_crashed_fupd_mupd he hkeep
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

/-- `lwp_lift_step_nodes_fupd` for a step that keeps the statuses and grants nothing, by a thread
that pays its bill. -/
theorem lwp_lift_step_fupd (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
            (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
          ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          (thCarriers i G -∗ Wit.creds R -∗
            ([∗list] j ∈ List.range efs.length,
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗ thCarriers (tp.length + j) ∅) -∗
            |={∅,E}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
              lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
              [∗list] j ↦ ef ∈ efs,
                lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                  {{ lwp.liftTerm (tp.length + j) L.forkPost }}))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes_fupd he
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, %G, HG, HF, %R, HR, H⟩
  imod Fair.counts_none (PROP := PROP) (Idx := Idx) with Hc
  imodintro
  iexists G, G
  iframe HG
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
  iintro HG HW - - Hforks
  ispecialize H $$ HG HW Hforks
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep)
  imodintro
  iexact H

theorem lwp_lift_stuck (he : toVal e = none) :
    (∀ (K : Ectx) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ ⌜PrimStep.Stuck (e, σ)⌝)
      ⊢ lWP[J]⟨r, g⟩ e @ i; E ?{{ Φ }} := by
  iintro H
  iapply lwp_step_intro
  rw [lwp.pre_of_toVal_none he]
  unfold lwp.step
  iintro %K %h %n %σ %tp %hK %hi Hσ
  icases historyTInterp_acc h n σ tp $$ Hσ with ⟨Hs, -⟩
  imod H $$ %K %σ %(histEvents h) %tp %hK %hi Hs with %hstuck
  imodintro
  imodintro
  isplitr
  · ipureintro
    trivial
  iintro %es %e₂ %σ₂ %efs %hstep
  exact (hstuck.2 _ _ _ _ hstep).elim

/-- An atomic step that grants nothing: the thread reaches a value. -/
theorem lwp_lift_atomic_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E₁,E₂}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i G -∗ Wit.creds R -∗
            ([∗list] j ∈ List.range efs.length,
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗ thCarriers (tp.length + j) ∅) -∗
            (|={E₂,E₁}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
              |={E₁}=>m ((∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                    {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E₁ {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_si he hkeep
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, %G, HG, HF, %R, HR, H⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact hred
  iexists G
  iframe HG HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hu
  iintro HG HW Hforks
  ispecialize H $$ HG HW Hforks
  imod Hclose
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  imod H with ⟨⟨%v, %hv, HΦ⟩, Hefs⟩
  imodintro
  iframe Hefs
  iapply lwp_value_mupd_intro_of_toVal hv
  iapply mupd_intro $$ HΦ

end Lifting

end Lantana
