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

public import Lantana.ProgramLogic.WeakestPre

/-! # Lifting lemmas

The rules of the operational semantics as rules of `lWP[J]⟨r, g⟩`, whose reduct and forked threads
continue at `⟨g, g⟩`, with the obligation interface in each step: the general
`lwp_lift_step_gen`, which takes the counts of the fairness assumptions a step grants, and its
forms for steps that grant nothing, `lwp_lift_step_or_crashed`, `lwp_lift_step` and
`lwp_lift_step_crashed`; over the state interpretation, at the events so far,
`lwp_lift_step_si`, `lwp_lift_step_gen_si`, its form `lwp_lift_step_gen_si_late` with the bill
presented after the step and the state interpretation asked back late, the shape of Iris-Lean's
`wp_lift_step` (`lwp_lift_step_gen_fupd`, `lwp_lift_step_or_crashed_fupd`,
`lwp_lift_step_fupd`), and the stuck, atomic and pure steps; `lwp_pure_step_simple`.  Three of
them are corollaries of their forms with a base model update in front of the step, at the
opening of the state interpretation: `lwp_lift_step_gen_si_late_mupd`,
`lwp_lift_step_gen_fupd_mupd` and `lwp_lift_step_or_crashed_fupd_mupd`.  After Iris-Lean's
`Iris.ProgramLogic.Lifting`; see `docs/program-logic.md`, §3.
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

/-- A pure step of thread `i` from `fill K e₁` to `fill K e₂` that emits the events `es'` updates
the token `ς i e₁` and the state interpretation together. -/
class PureExecSI (ς : ThreadId → Expr → PROP) (i : ThreadId) : Prop where
  pureExecSI {K : Ectx} {e₁ e₂ : Expr} {σ : State} {es es' : List Event} {tp : ThreadPool Expr} :
    Language.Context (fill (Expr := Expr) K) → tp[i]? = some (fill K e₁) →
      primStep (e₁, σ) es' (e₂, σ, []) →
      ς i e₁ ∗ stateInterp σ es tp ⊢
        |==> (ς i e₂ ∗ stateInterp σ (es ++ es') (tp.set i (fill K e₂)))

variable {s : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e e₁ : Expr} {Φ : Val → PROP}
  {J : lwp.CallSpec_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}

/-- The safety condition of the pure lifting lemmas. -/
def _root_.Iris.Stuckness.PureSafe : Stuckness → Expr → State → Prop
  | .NotStuck, e, σ => PrimStep.Reducible (e, σ)
  | .MaybeStuck, e, _ => toVal e = none

omit [Crash Expr State Event Val] in
theorem _root_.Iris.Stuckness.PureSafe.toVal_eq_none {s : Stuckness} {e : Expr} {σ : State}
    (h : s.PureSafe e σ) : toVal e = none := by
  cases s
  · exact Language.toVal_none_of_reducible h
  · exact h

omit [Crash Expr State Event Val] in
theorem _root_.Iris.Stuckness.PureSafe.maybeReducible {s : Stuckness} {e : Expr} {σ : State}
    (h : s.PureSafe e σ) : s.MaybeReducible (e, σ) := by
  cases s
  · exact h
  · trivial

omit [Crash Expr State Event Val] in
theorem _root_.Iris.Stuckness.pureSafe_of_pureStep [Inhabited State] {s : Stuckness}
    {e₁ e₂ : Expr} (h : Language.PurePrimStep e₁ e₂) (σ : State) : s.PureSafe e₁ σ := by
  cases s
  · exact Language.reducible_of_reducibleNoObs (h.safe σ)
  · exact Language.toVal_none_of_reducible (Language.reducible_of_reducibleNoObs (h.safe default))

omit [DecGS PROP K] [ModelGS_gen Idx G] in
/-- The forked threads `tc, …, tc + n - 1`, indexed from `0`. -/
theorem bigSepL_range'_sub {Ψ : Nat → PROP} (tc n : Nat) :
    ([∗list] j ∈ List.range' tc (tc + n - tc), Ψ j) ⊣⊢ [∗list] j ∈ List.range n, Ψ (tc + j) := by
  rw [Nat.add_sub_cancel_left, List.range'_eq_map_range, BigSepL.bigSepL_map]
  exact .rfl

/-- Every step of thread `i` from `e₁`, in any evaluation context and any pool, keeps the
statuses: the same threads are crashed before and after. -/
def KeepsCrashed (i : ThreadId) (e₁ : Expr) : Prop :=
  ∀ (K : Ectx) (tp : ThreadPool Expr) (σ₁ : State) (es : List Event) (e₂ : Expr) (σ₂ : State)
    (efs : List Expr), Language.Context (fill (Expr := Expr) K) → tp[i]? = some (fill K e₁) →
    primStep (e₁, σ₁) es (e₂, σ₂, efs) →
    Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) = Cfg.Crashed (tp, σ₁)

/-- In a language that never crashes, every step keeps the statuses. -/
theorem KeepsCrashed.of_never (hnc : ∀ (e : Expr) (σ : State), ¬ Crash.crashed e σ)
    (i : ThreadId) (e₁ : Expr) : KeepsCrashed (Ectx := Ectx) i e₁ :=
  fun _ _ _ _ _ _ _ _ _ _ => Cfg.crashed_eq_of_never hnc _ _

/-- The most general lifting lemma: the thread pays its bill or, crashed, steps for free, with
the counts `c` of the assumptions its step may grant and fairness witnesses `Rf`; after the step,
it hands in the nodes of the threads the step crashes and receives those it recovers. -/
theorem lwp_lift_step_gen (he : toVal e₁ = none) :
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
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗ thCarriers (tp.length + j) ∅) -∗
            (|=[n + 1]=>m
              Th.nodes (tp.length + efs.length) (fun j =>
                ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
              (Th.nodes (tp.length + efs.length) (fun j =>
                  Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
              mupdFancy ∅ E (n + 1)
                iprop(historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
                    (tp.set i (fill K e₂) ++ efs) ∗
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
  imod H with ⟨%hred, %G, %G', HG, HF, %R, %Rf, %c, HR, Hc, HRf, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  iapply fupd_mprog
  imod H $$ %es %e₂ %σ₂ %efs %hstep with ⟨%hc, H⟩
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
    unfold mupdFancy
    imod Hout with H
    imod H with H
    iapply fupd_mupdBase_elim
    imod H with ⟨Hσ, H⟩
    iapply mupd_elim $$ H Hσ
  icases HF with (⟨HF, %hG⟩ | %⟨hcr, hG⟩)
  · subst hG
    iapply step_progress n tp.length _ _ i G' R Rf c _ hc $$ HG HF HR Hc HRf H
  · subst hG
    iapply step_progress_crashed n tp.length _ _ hcr G R Rf c _ hc $$ HG HR Hc HRf H

/-- `lwp_lift_step_gen` for a step that keeps the statuses and grants nothing: having seen the
configuration, the thread pays its bill or, crashed, nothing. -/
theorem lwp_lift_step_or_crashed (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp h n σ₁ tp ={E,∅}=∗ |=[n]=>m
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∃ G G', thCarriers i G ∗
          (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
          ∃ R, Wit.layers R ∗
          ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i G' -∗ Wit.creds R -∗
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
  iapply lwp_lift_step_gen he
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imod Fair.counts_none (PROP := PROP) (Idx := Idx) with Hc
  imodintro
  iapply mupdBase_wand $$ [Hc] H
  iintro ⟨%hred, %G, %G', HG, HF, %R, HR, H⟩
  isplitr
  · ipureintro
    exact hred
  iexists G, G'
  iframe HG HF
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
  ispecialize H $$ HG HW Hforks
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
  imodintro
  iapply mupdBase_wand $$ [] H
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
  iexists R
  iframe HR
  iexact H

/-- `lwp_lift_step` for a thread crashed in the current configuration: it takes its bill `G`,
pays nothing, and gets it back empty. -/
theorem lwp_lift_step_crashed (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
        (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp h n σ₁ tp ={E,∅}=∗ |=[n]=>m
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗ ⌜Cfg.Crashed (tp, σ₁) i⌝ ∗
        ∃ G, thCarriers i G ∗ ∃ R, Wit.layers R ∗
          ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i ∅ -∗ Wit.creds R -∗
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
  imodintro
  iapply mupdBase_wand $$ [] H
  iintro ⟨%hred, %hc, %G, HG, %R, HR, H⟩
  isplitr
  · ipureintro
    exact hred
  iexists G, ∅
  iframe HG
  isplitr
  · iright
    ipureintro
    exact ⟨hc, rfl⟩
  iexists R
  iframe HR
  iexact H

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
  iunfold historyTInterp, historyInterp at Hσ
  icases Hσ with ⟨⟨%hh, Ha, Hs⟩, HT⟩
  have hne : h ≠ [] := fun he => by simp [he] at hh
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
  unfold mupdFancy
  imodintro
  imodintro
  imod H with ⟨Hs, H⟩
  imod histAuth_append h [(σ₂, tp.set i (fill K e₂) ++ efs, es')] $$ Ha with Ha
  imodintro
  iunfold historyTInterp, historyInterp
  rw [histEvents_append_singleton hne]
  iframe Hs Ha HT H
  ipureintro
  simp [hh.1]

/-- `lwp_lift_step_gen_si_late` with a base model update at the step's position `n` between the
opening of the state interpretation and the step. -/
theorem lwp_lift_step_gen_si_late_mupd (he : toVal e₁ = none) :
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
  iapply lwp_step_intro
  rw [lwp.pre_of_toVal_none he]
  unfold lwp.step
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  iunfold historyTInterp, historyInterp at Hσ
  icases Hσ with ⟨⟨%hh, Ha, Hs⟩, HT⟩
  have hne : h ≠ [] := fun he => by simp [he] at hh
  imod H $$ %K %n %σ₁ %(histEvents h) %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  iapply fupd_mprog
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imod histAuth_append h [(σ₂, tp.set i (fill K e₂) ++ efs, es')] $$ Ha with Ha
  imodintro
  ihave H : thCarriers i G' -∗ Wit.creds R -∗
      Fair.counts (fun f => (c f).map (· +
        (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
      Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)) Rf
        ={∅}=∗
      mphys n (n + 1) tp.length (tp.length + efs.length) (Cfg.Crashed (tp, σ₁))
        (Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂))
        (|=[n + 1]=>m |={∅,E}=>
          historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es')]) (n + 1) σ₂
            (tp.set i (fill K e₂) ++ efs) ∗
          lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
          [∗list] j ↦ ef ∈ efs,
            lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
              {{ lwp.liftTerm (tp.length + j) L.forkPost }})
      $$ [H Ha HT]
  · iintro HG HW Hc HRf
    imodintro
    iapply step_physical n (n + 1) tp.length (tp.length + efs.length) _ _ _ (Nat.le_succ n)
      (Nat.le_add_right _ _) (fun _ hj => Cfg.not_crashed_of_le hj)
    iintro Hforks
    ihave Hforks := (bigSepL_range'_sub (Ψ := fun j => iprop(thActive j ∗ thKids j ∅ ∗
      thCarriers j ∅)) tp.length efs.length).mp $$ Hforks
    ispecialize H $$ HG HW Hc HRf Hforks
    imodintro
    imod H with ⟨Hs, H⟩
    ihave HH : historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es')]) (n + 1) σ₂
        (tp.set i (fill K e₂) ++ efs) $$ [Ha HT Hs]
    · iunfold historyTInterp, historyInterp
      rw [histEvents_append_singleton hne]
      iframe Ha HT Hs
      ipureintro
      simp [hh.1]
    imod mupd_elim $$ H HH with H
    imod H with H
    imod H with ⟨HH, Hin, Hout⟩
    imodintro
    iframe Hin
    iintro Hout'
    ispecialize Hout $$ Hout'
    iapply fupd_mupdBase_elim
    iapply mupd_elim $$ Hout HH
  icases HF with (⟨HF, %hG⟩ | %⟨hcr, hG⟩)
  · subst hG
    iapply step_progress n tp.length _ _ i G' R Rf c _ hc $$ HG HF HR Hc HRf H
  · subst hG
    iapply step_progress_crashed n tp.length _ _ hcr G R Rf c _ hc $$ HG HR Hc HRf H

/-- `lwp_lift_step_gen_si` with the bill, the witnesses and the counts presented after the step,
and the state interpretation asked back once they and the forked threads' pieces have come back,
before the model update inside the physical round; the weakest preconditions come under a model
update that restores the mask. -/
theorem lwp_lift_step_gen_si_late (he : toVal e₁ = none) :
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
  iapply lwp_lift_step_gen_si_late_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

/-- `lwp_lift_step_gen` over the state interpretation; the update inside the physical round is a
model update at the empty mask. -/
theorem lwp_lift_step_gen_si (he : toVal e₁ = none) :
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
  iapply lwp_lift_step_gen_si_late he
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

/-- `lwp_lift_step_gen_fupd` with a base model update at the step's position `n` between the
opening of the state interpretation and the step. -/
theorem lwp_lift_step_gen_fupd_mupd (he : toVal e₁ = none) :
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
  iapply lwp_lift_step_gen_si_late_mupd he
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

/-- `lwp_lift_step_gen_si_late` in the shape of Iris-Lean's `wp_lift_step`: once the bill has come
back, a fancy update back to `E` that returns the state interpretation, the nodes of the threads
the step crashes, and the continuation, which receives the nodes of the threads it recovers. -/
theorem lwp_lift_step_gen_fupd (he : toVal e₁ = none) :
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
  iapply lwp_lift_step_gen_fupd_mupd he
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
  iapply lwp_lift_step_gen_fupd_mupd he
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

/-- `lwp_lift_step_gen_fupd` for a step that keeps the statuses: no node goes in or comes out,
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

/-- `lwp_lift_step_gen_fupd` for a step that keeps the statuses and grants nothing, by a thread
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
  iapply lwp_lift_step_gen_fupd he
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
  iunfold historyTInterp, historyInterp at Hσ
  icases Hσ with ⟨⟨-, -, Hs⟩, -⟩
  imod H $$ %K %σ %(histEvents h) %tp %hK %hi Hs with %hstuck
  imodintro
  imodintro
  isplitr
  · ipureintro
    trivial
  iintro %es %e₂ %σ₂ %efs %hstep
  exact (hstuck.2 _ _ _ _ hstep).elim

/-! ## Derived lifting lemmas -/

/-- A pure step that forks no thread and grants nothing. -/
theorem lwp_lift_pure_step_no_fork [Inhabited State] {ς : ThreadId → Expr → PROP}
    [hς : PureExecSI ς i] (E' : CoPset)
    (hsafe : ∀ σ₁, s.PureSafe e₁ σ₁)
    (hstep : ∀ σ₁ es e₂ σ₂ efs, primStep (e₁, σ₁) es (e₂, σ₂, efs) → σ₂ = σ₁ ∧ efs = [])
    (hkeep : KeepsCrashed i e₁) (hng : NeverGranted (Idx := Idx) i e₁) :
    (|={E,E'}=> ς i e₁ ∗ ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
      ∀ (σ : State) (es : List Event) (e₂ : Expr), ⌜primStep (e₁, σ) es (e₂, σ, [])⌝ -∗
        ς i e₂ -∗ thCarriers i G -∗ Wit.creds R -∗
        (|={E',E}=> |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }}))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  have hnv : toVal e₁ = none := Stuckness.PureSafe.toVal_eq_none (hsafe default)
  iintro H
  iapply lwp_lift_step_si hnv hkeep
  iintro %K %σ₁ %es₁ %tp %hK %hi Hs
  imod H with ⟨Hc, %G, HG, HF, %R, HR, H⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact Stuckness.PureSafe.maybeReducible (hsafe σ₁)
  iexists G
  iframe HG HF
  iexists R
  iframe HR
  iintro %es %e₂ %σ₂ %efs %hst
  obtain ⟨rfl, rfl⟩ := hstep _ _ _ _ _ hst
  imod hς.pureExecSI (es := es₁) hK hi hst $$ [Hc Hs] with ⟨Hc, Hs⟩
  · iframe
  imodintro
  isplitr
  · ipureintro
    exact hng K tp _ es e₂ _ [] hK hi hst
  iintro HG HW -
  ispecialize H $$ %_ %es %e₂ %hst Hc HG HW
  imod Hclose
  imod H with H
  imodintro
  rw [List.append_nil]
  iframe Hs
  imod H
  imodintro
  iframe H
  iempintro

theorem lwp_lift_pure_stuck [Inhabited State] (hstuck : ∀ σ, PrimStep.Stuck (e, σ)) :
    iprop(True) ⊢ lWP[J]⟨r, g⟩ e @ i; E ?{{ Φ }} := by
  iintro -
  iapply lwp_lift_stuck (hstuck default).1
  iintro %K %σ %es %tp %hK %hi -
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro -
  ipureintro
  exact hstuck σ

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

/-- A pure deterministic step that forks no thread and grants nothing. -/
theorem lwp_lift_pure_det_step_no_fork [Inhabited State] {ς : ThreadId → Expr → PROP}
    [PureExecSI ς i] (E' : CoPset) {e₂ : Expr}
    (hsafe : ∀ σ₁, s.PureSafe e₁ σ₁)
    (hdet : ∀ σ₁ es e₂' σ₂ efs, primStep (e₁, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) (hkeep : KeepsCrashed i e₁)
    (hng : NeverGranted (Idx := Idx) i e₁) :
    (|={E,E'}=> ς i e₁ ∗ ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i G -∗ Wit.creds R -∗
        (|={E',E}=> |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }})))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_pure_step_no_fork (ς := ς) E' hsafe
    (fun _ _ _ _ _ h => ⟨(hdet _ _ _ _ _ h).1, (hdet _ _ _ _ _ h).2.2⟩) hkeep hng
  imod H with ⟨Hc, %G, HG, HF, %R, HR, H⟩
  imodintro
  iframe Hc
  iexists G
  iframe HG HF
  iexists R
  iframe HR
  iintro %σ %es %e₂' %hst Hc HG HW
  obtain ⟨-, rfl, -⟩ := hdet _ _ _ _ _ hst
  iapply H $$ Hc HG HW

/-- `n > 0` pure steps, each paid with one unit of fuel of the bill and with witness layers, and
each giving back the witnesses' credits. -/
theorem lwp_pure_step [Inhabited State] {ς : ThreadId → Expr → PROP} [PureExecSI ς i]
    (n : Nat) (hn : 0 < n) (E' : CoPset) {φ : Prop} {e₂ : Expr}
    [hex : Language.PureExec φ n e₁ e₂] (hφ : φ)
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' → NeverGranted (Idx := Idx) i e) :
    ς i e₁ ∗ Nat.repeat (fun P => iprop(|={E,E'}=>
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          (thCarriers i G -∗ Wit.creds R -∗ |={E',E}=> |={E}=>m P))) n
      iprop(ς i e₂ -∗ |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }})
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  -- After the first step the hypotheses are `⟨g, g⟩`: the induction carries `r' = g` at `0`.
  suffices h : ∀ (k : Nat) (a : Expr) (r' : lwp.Hyp_gen Expr Val PROP),
      Relation.Iterate Language.PurePrimStep k a e₂ → (k = 0 → r' = g) →
      ς i a ∗ Nat.repeat (fun P => iprop(|={E,E'}=>
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          (thCarriers i G -∗ Wit.creds R -∗ |={E',E}=> |={E}=>m P))) k
        iprop(ς i e₂ -∗ |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }})
        ⊢ lWP[J]⟨r', g⟩ a @ s; i; E {{ Φ }} from
    h n e₁ r (hex.pureExec hφ) fun h0 => absurd h0 (Nat.pos_iff_ne_zero.mp hn)
  intro k a r' hexec
  induction hexec using Relation.Iterate.head_induction_on generalizing r' with
  | rfl =>
    intro hr
    obtain rfl := hr rfl
    simp only [Nat.repeat]
    iintro ⟨Hc, H⟩
    iapply mupd_lwp
    iapply H $$ Hc
  | @head k a c hpure _ IH =>
    intro _
    simp only [Nat.repeat]
    iintro ⟨Hc, H⟩
    iapply lwp_lift_pure_det_step_no_fork (ς := ς) E' (e₂ := c)
      (Stuckness.pureSafe_of_pureStep hpure)
      (fun _ _ _ _ _ h => let ⟨_, h₁, h₂, h₃⟩ := hpure.deterministic h; ⟨h₁.symm, h₂.symm, h₃⟩)
      (hkeep _ _ hpure) (hng _ _ hpure)
    imod H with ⟨%G, HG, HF, %R, HR, H⟩
    imodintro
    iframe Hc
    iexists G
    iframe HG HF
    iexists R
    iframe HR
    iintro Hc HG HW
    ispecialize H $$ HG HW
    imod H with H
    imodintro
    imod H
    imodintro
    iapply IH g fun _ => rfl
    iframe

/-! ## Several pure steps at once -/

instance Wit.layers_persistent (R : OblIds) : Persistent (Wit.layers (PROP := PROP) R) := by
  unfold Wit.layers
  infer_instance

omit [DecGS PROP K] in
/-- `m + 1` units of fuel are `m` units and one unit. -/
theorem Obl.fuels_succ (G : OblIds) (m : Nat) :
    Obl.fuels (PROP := PROP) G ((m + 1 : Nat) : Measure) ⊢
      Obl.fuels G (m : Measure) ∗ Obl.fuels G 1 := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono fun _ => ?_).trans BigSepS.bigSepS_sep.mp
  iintro ⟨%ℓ, H⟩
  ihave H := (Obl.fuel_eq_of_rep _ (ℓ := ℓ) (μ₂ := (m : Measure) + 1)
    (by rw [Measure.rep_nat_add, Measure.rep_add]; rfl)).mp $$ H
  icases (Obl.fuel_add _ ℓ _ _).mp $$ H with ⟨H1, H2⟩
  isplitl [H1]
  · iexists ℓ
    iexact H1
  · iexists ℓ
    iexact H2

omit [DecGS PROP K] in
/-- The credits of `m` steps and of one more step are the credits of `m + 1` steps. -/
theorem Wit.creds_succ (R : OblIds) (m : Nat) :
    ([∗set] r ∈ R, Wit.cred (PROP := PROP) r (m : Fuel) ∨ Obl.discharged r) ∗ Wit.creds R ⊢
      [∗set] r ∈ R, Wit.cred r ((m + 1 : Nat) : Fuel) ∨ Obl.discharged r := by
  unfold Wit.creds
  refine BigSepS.bigSepS_sep.mpr.trans (BigSepS.bigSepS_mono fun _ => ?_)
  iintro ⟨H1 | #H1, H2 | #H2⟩
  · ileft
    rw [show ((m + 1 : Nat) : Fuel) = (m : Fuel) +ₕ 1 from (nadd_ofNat m 1).symm]
    iapply (Wit.cred_split _ _ _).mpr
    iframe
  · iright
    iexact H2
  · iright
    iexact H1
  · iright
    iexact H1

omit [Fairness.Assumptions Idx Expr State] in
/-- The iterated premise of `lwp_pure_step` from the fuel of `m + 1` steps. -/
private theorem pure_step_simple_aux (G R : OblIds) (X : PROP) (m : Nat) :
    thCarriers i G ∗ Obl.fuels G ((m + 1 : Nat) : Measure) ∗ Wit.layers R ∗
      (thCarriers i G -∗ ([∗set] r ∈ R, Wit.cred r ((m + 1 : Nat) : Fuel) ∨ Obl.discharged r) -∗
        X)
      ⊢ Nat.repeat (fun P => iprop(|={E,E}=>
          ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
            (thCarriers i G -∗ Wit.creds R -∗ |={E,E}=> |={E}=>m P))) (m + 1) X := by
  induction m generalizing X with
  | zero =>
    simp only [Nat.repeat]
    iintro ⟨HG, HF, #HR, H⟩
    imodintro
    iexists G
    iframe HG HF
    iexists R
    iframe HR
    iintro HG HW
    imodintro
    imodintro
    iunfold Wit.creds at HW
    iapply H $$ HG HW
  | succ m IH =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl]
    simp only [Nat.repeat] at IH ⊢
    iintro ⟨HG, HF, #HR, H⟩
    icases Obl.fuels_succ G (m + 1) $$ HF with ⟨HF, HF1⟩
    imodintro
    iexists G
    iframe HG HF1
    iexists R
    iframe HR
    iintro HG HW1
    imodintro
    imodintro
    iapply IH
    iframe HG HF HR
    iintro HG HW
    iapply H $$ HG [HW HW1]
    iapply Wit.creds_succ R (m + 1)
    iframe

/-- `n > 0` pure steps paid at once with `n` units of fuel of the bill: the paper's STEP-PURE
and STEP-PURE-WIT in one. -/
theorem lwp_pure_step_simple [Inhabited State] {ς : ThreadId → Expr → PROP} [PureExecSI ς i]
    (n : Nat) (hn : 0 < n) (G R : OblIds) {φ : Prop} {e₂ : Expr}
    [Language.PureExec φ n e₁ e₂] (hφ : φ)
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' → NeverGranted (Idx := Idx) i e) :
    ς i e₁ ∗ thCarriers i G ∗ Obl.fuels G (n : Measure) ∗ Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i G -∗ ([∗set] r ∈ R, Wit.cred r (n : Fuel) ∨ Obl.discharged r) -∗
        |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }})
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  iintro ⟨Hc, HG, HF, HR, H⟩
  iapply lwp_pure_step (ς := ς) (m + 1) hn E hφ hkeep hng
  iframe Hc
  iapply pure_step_simple_aux G R _ m
  iframe HG HF HR
  iintro HG HW Hc
  iapply H $$ Hc HG HW

end Lifting

end Lantana
