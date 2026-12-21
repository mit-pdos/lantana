/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Lifting
public import Lantana.ProgramLogic.OwnedActions

/-! # Actions owned by threads: the lifting lemmas

The lifting lemmas with the suffix `_owned`, which ask for the counts of the assumptions that the
stepping thread owns. See `docs/fairness.md`, §4. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff)

/-! ## Lifting lemmas -/

section Lifting

open Fairness.OwnedActions (owner action)

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
variable [Crash Expr State Event Val] [Fairness.OwnedActions Idx Expr State]
  [L : LantanaGS_gen Expr State Event Val Lv PROP] [TemporalInterp_gen Expr State Event PROP]

variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr} {Φ : Val → PROP}
  {J : lwp.CallSpec_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}

omit [DecGS PROP K] [Crash Expr State Event Val]
  [Fairness.OwnedActions Idx Expr State] in
open Classical in
private theorem counts_map_grants (S : Idx → Prop) (c : Idx → Nat) (mv : Idx → CounterMove) :
    Fair.counts (fun f => (if S f then some (c f) else none).map (· + (mv f).grants))
      ⊢@{PROP} Fair.countsOn S (fun f => c f + (mv f).grants) := by
  unfold Fair.countsOn
  refine Fair.counts_congr fun f => ?_
  by_cases h : S f
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

omit [DecGS PROP K] L [TemporalInterp_gen Expr State Event PROP] in
/-- The counts of a part handed in to a step of `i`, in the form of the general lifting lemmas;
`hmv` is `Fairness.OwnedActions.grantsOnly_move` of the step. -/
theorem Fair.countsOn_hand_in {tp : ThreadPool Expr} {σ₁ : State} {mv : Idx → CounterMove}
    (hmv : GrantsOnly (fun f => owner f = i ∧ (action f).enabled (tp, σ₁)) mv) (A Y X : PROP) :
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

/-- `lwp_lift_step_nodes_si` for a thread that hands in the counts `c` of a part `S` of the
assumptions, which contains every assumption the thread owns that is enabled at the
configuration: no step owes a fact about its grants, and the counts come back with the grants of
the step added. -/
theorem lwp_lift_step_nodes_si_owned (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G G', thCarriers i G ∗
          (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
            ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
            Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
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
  iapply lwp_lift_step_nodes_si he
  iintro %K %σ₁ %es %tp %hK %hi Hσ
  imod H $$ %K %σ₁ %es %tp %hK %hi Hσ
    with ⟨%hred, %G, %G', HG, HF, %R, %Rf, %S, %c, %hS, HR, Hc, HRf, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists G, G'
  iframe HG HF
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
  iintro HG HW Hc HRf Hforks
  iapply H $$ HG HW [Hc] HRf Hforks
  iapply counts_map_grants $$ Hc

/-- `lwp_lift_step_nodes_si_owned` for a step that keeps the statuses. -/
theorem lwp_lift_step_or_crashed_si_owned (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G G', thCarriers i G ∗
          (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
          ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
            ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
            Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              (|={∅,E}=> |={E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                    {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_nodes_si_owned he
  iintro %K %σ₁ %es %tp %hK %hi Hσ
  imod H $$ %K %σ₁ %es %tp %hK %hi Hσ
    with ⟨%hred, %G, %G', HG, HF, %R, %Rf, %S, %c, %hS, HR, Hc, HRf, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists G, G'
  iframe HG HF
  iexists R, Rf, S, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hS
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep) $$ H

/-- `lwp_lift_step_nodes_si_late` for a thread that hands in the counts of a part of the
assumptions, as in `lwp_lift_step_nodes_si_owned`. -/
theorem lwp_lift_step_nodes_si_late_owned (he : toVal e₁ = none) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
              ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
              Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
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
  iapply lwp_lift_step_nodes_si_late he
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iapply Fair.countsOn_hand_in
    (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

/-- `lwp_lift_step_or_crashed_fupd_mupd` for a thread that hands in the counts of a part of the
assumptions, as in `lwp_lift_step_nodes_si_owned`. -/
theorem lwp_lift_step_or_crashed_fupd_mupd_owned (he : toVal e₁ = none)
    (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
              ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
              Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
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
  iapply lwp_lift_step_or_crashed_fupd_mupd he hkeep
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iapply Fair.countsOn_hand_in
    (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

end Lifting

end Lantana
