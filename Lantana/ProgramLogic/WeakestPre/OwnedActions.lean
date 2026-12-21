/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OwnedActions
public import Lantana.ProgramLogic.WeakestPre.Lifting

/-! # Actions owned by threads: the lifting lemmas

The lifting lemmas with the suffix `_owned`, which ask for the counts of the assumptions that the
stepping thread owns: by `Fairness.OwnedActions.grantsOnly_move`, a step grants only assumptions
that its thread owns, so no step owes a fact about its grants. See `docs/fairness.md`, §4.

## Main statements
`Fair.countsOn_hand_in`, `glwp_lift_step_nodes_si_owned`, `glwp_lift_step_or_crashed_si_owned`,
`glwp_lift_step_nodes_si_late_owned`, `glwp_lift_step_or_crashed_fupd_mupd_owned` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.PrimStep (primStep Reducible)
open Iris.ProgramLogic.EvContext (fill)
open Lantana.Model
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open Fairness.OwnedActions (owner action)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.OwnedActions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e₁ : Expr} {Φ : Val → iProp B GF}

open Classical in
omit [Fairness.OwnedActions Idx Expr State] in
private theorem counts_map_grants (S : Idx → Prop) (c : Idx → Nat) (mv : Idx → CounterMove) :
    Fair.counts (fun f => (if S f then some (c f) else none).map (· + (mv f).grants))
      ⊢@{iProp B GF} Fair.countsOn S (fun f => c f + (mv f).grants) := by
  unfold Fair.countsOn
  refine Fair.counts_congr fun f => ?_
  by_cases h : S f
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

omit [TraceIn Expr State Event B] L in
/-- The counts of a part handed in to a step of `i`, in the form of the general lifting lemmas;
`hmv` is `Fairness.OwnedActions.grantsOnly_move` of the step. -/
theorem Fair.countsOn_hand_in {tp : ThreadPool Expr} {σ₁ : State} {mv : Idx → CounterMove}
    (hmv : GrantsOnly (fun f => owner f = i ∧ (action f).enabled (tp, σ₁)) mv)
    (A Y X : iProp B GF) :
    (∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
        ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
        Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
        (A -∗ Wit.creds R -∗ Fair.countsOn S (fun f => c f + (mv f).grants) -∗
          Fair.outcomes mv Rf -∗ Y -∗ X)) ⊢
      ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
        ⌜GrantsOnly (fun f => (c f).isSome) mv⌝ ∗
        Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
        (A -∗ Wit.creds R -∗ Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗
          Fair.outcomes mv Rf -∗ Y -∗ X) := by
  iintro ⟨%R, %Rf, %S, %c, %hS, HR, Hc, HRf, H⟩
  iunfold Fair.countsOn at Hc
  iexists R, Rf, _
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hmv.mono fun f hf => by
      rw [ite_eq_left (hS f hf.1 hf.2)]
      rfl
  iintro HA HW Hc HRf HY
  iapply H $$ HA HW [Hc] HRf HY
  iapply counts_map_grants $$ Hc

/-- `glwp_lift_step_nodes_si` for a thread that hands in the counts `c` of a part `S` of the
assumptions, which contains every assumption the thread owns that is enabled at the
configuration: no step owes a fact about its grants, and the counts come back with the grants of
the step added. -/
theorem glwp_lift_step_nodes_si_owned (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D D', thCarriers i D ∗
          (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
            ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
            Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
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
  iapply glwp_lift_step_nodes_si he
  iintro %K %σ₁ %es %tp %hK %hi Hσ
  imod H $$ %K %σ₁ %es %tp %hK %hi Hσ
    with ⟨%hred, %D, %D', HD, HF, %R, %Rf, %S, %c, %hS, HR, Hc, HRf, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists D, D'
  iframe HD HF
  iunfold Fair.countsOn at Hc
  iexists R, Rf, _
  iframe HR Hc HRf
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨Hs, H⟩
  imodintro
  isplitr
  · ipureintro
    exact (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs).mono fun f hf => by
      rw [ite_eq_left (hS f hf.1 hf.2)]
      rfl
  iframe Hs
  iintro HD HW Hc HRf Hforks
  iapply H $$ HD HW [Hc] HRf Hforks
  iapply counts_map_grants $$ Hc

/-- `glwp_lift_step_nodes_si_owned` for a step that keeps the statuses. -/
theorem glwp_lift_step_or_crashed_si_owned (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D D', thCarriers i D ∗
          (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
            ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
            Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E (mupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                  (lwp.liftTerm (tp.length + j) L.forkPost)))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_si_owned he
  iintro %K %σ₁ %es %tp %hK %hi Hσ
  imod H $$ %K %σ₁ %es %tp %hK %hi Hσ
    with ⟨%hred, %D, %D', HD, HF, %R, %Rf, %S, %c, %hS, HR, Hc, HRf, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists D, D'
  iframe HD HF
  iexists R, Rf, S, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hS
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iintro HD HW Hc HRf Hforks
  ispecialize H $$ HD HW Hc HRf Hforks
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep) $$ H

/-- `glwp_lift_step_nodes_si_late` for a thread that hands in the counts of a part of the
assumptions, as in `glwp_lift_step_nodes_si_owned`. -/
theorem glwp_lift_step_nodes_si_late_owned (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
              ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
              Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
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
  iapply glwp_lift_step_nodes_si_late he
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%D, %D', HD, HF, H⟩
  imodintro
  iexists D, D'
  iframe HD HF
  iapply Fair.countsOn_hand_in
    (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

/-- `glwp_lift_step_or_crashed_fupd_mupd` for a thread that hands in the counts of a part of the
assumptions, as in `glwp_lift_step_nodes_si_owned`. -/
theorem glwp_lift_step_or_crashed_fupd_mupd_owned (he : toVal e₁ = none)
    (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ D D', thCarriers i D ∗
            (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
              ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
              Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
            (thCarriers i D' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                glwp β d J g g i E e₂ Φ ∗
                [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                  (lwp.liftTerm (tp.length + j) L.forkPost)))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_or_crashed_fupd_mupd he hkeep
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%D, %D', HD, HF, H⟩
  imodintro
  iexists D, D'
  iframe HD HF
  iapply Fair.countsOn_hand_in
    (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

end Lantana

end
