/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Lifting

/-! # Fairness assumptions owned by threads

`Fairness.OwnedActions Idx Expr State`, the actions that a language declares as data, each owned
by a thread: every grant is a step of the owner, and a grant from a configuration where the
action is enabled changes the owner's entry of the pool.  The declared assumptions are the
owners' views of the actions (`toAssumptions`); they hold where every action is strongly fair
(`hold_of_strongFair`), and the converse holds under fair scheduling of the owners and
persistence (`hold_iff_strongFair`).  A step of thread `j` grants only assumptions that `j` owns
and that are enabled before the step (`grantsOnly_move`), so a thread that hands in the counts of
those assumptions owes no fact about its step (`lwp_lift_step_gen_si_owned`,
`lwp_lift_step_or_crashed_si_owned`; with the bill presented after the step,
`lwp_lift_step_gen_si_late_owned`, and in the shape of Iris-Lean's `wp_lift_step`,
`lwp_lift_step_gen_later_owned` and `lwp_lift_step_or_crashed_later_owned`).  The last is a
corollary of its form with a base model update in front of the step, at the opening of the state
interpretation, `lwp_lift_step_or_crashed_later_owned_mupd`.  See `docs/fairness.md`.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff)

/-- The actions that a language declares, each owned by a thread. -/
class Fairness.OwnedActions (Idx : Type) (Expr State : outParam Type) {Event Val : outParam Type}
    [Language Expr State Event Val] [Crash Expr State Event Val] where
  /-- The thread that owns the action of an index. -/
  owner : Idx → ThreadId
  /-- The action of an index. -/
  action : Idx → Fairness.Action (Cfg Expr State)
  /-- Every grant is a step of the owner. -/
  ownGrant : ∀ f, (action f).OwnGrant (owner f)
  /-- A grant from a configuration where the action is enabled changes the owner's entry. -/
  grant_changes : ∀ f (c c' : Cfg Expr State), (action f).enabled c → (action f).grant c c' →
    c.1[owner f]? ≠ c'.1[owner f]?

namespace Fairness.OwnedActions

variable {Idx Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] [OwnedActions Idx Expr State]

/-- The declared assumptions: the owners' views of the actions. -/
instance toAssumptions : Fairness.Assumptions Idx Expr State where
  get f := (action f).own (owner f)
  stutter_ungranted f c := fun ⟨⟨_, hen⟩, hg⟩ => grant_changes f c c hen hg rfl

variable {τ : Trace (Cfg Expr State)}

/-- Where every declared action is strongly fair, the declared assumptions hold. -/
theorem hold_of_strongFair (h : ∀ f : Idx, (action f).strongFair τ) :
    Fairness.Assumptions.hold (Idx := Idx) τ :=
  fun f => Fairness.Action.own_holds_of_strongFair (ownGrant f) τ (h f)

/-- Where the owners step infinitely often and the enabling conditions persist, the declared
assumptions give the strong fairness of every action. -/
theorem strongFair_of_hold (hsched : ∀ f : Idx, stepOfInfOften (owner f) τ)
    (hper : ∀ f : Idx, (action f).persists (owner f) τ)
    (h : Fairness.Assumptions.hold (Idx := Idx) τ) (f : Idx) : (action f).strongFair τ :=
  Fairness.Action.strongFair_of_own_holds τ ⟨hsched f, hper f, h f⟩

/-- Where the owners step infinitely often and the enabling conditions persist, the declared
assumptions are the strong fairness of every action. -/
theorem hold_iff_strongFair (hsched : ∀ f : Idx, stepOfInfOften (owner f) τ)
    (hper : ∀ f : Idx, (action f).persists (owner f) τ) :
    Fairness.Assumptions.hold (Idx := Idx) τ ↔ ∀ f : Idx, (action f).strongFair τ :=
  ⟨strongFair_of_hold hsched hper, hold_of_strongFair⟩

/-- The move of an assumption stays at a transition that is not a step of its owner. -/
theorem move_eq_stay_of_not_step {f : Idx} {c c' : Cfg Expr State}
    (hs : ¬ ThreadSystem.step (owner f) c c') : Fairness.Assumptions.move c c' f = .stay :=
  Fairness.Action.own_counterMove_stay_of_other hs

omit [Crash Expr State Event Val] [OwnedActions Idx Expr State] in
/-- A thread that takes a trace step is in the pool. -/
private theorem isSome_getElem?_of_traceStep {i : ThreadId} {ρ₁ ρ₂ : Cfg Expr State}
    {es : List Event} (hs : TraceStep i ρ₁ es ρ₂) : (ρ₁.1[i]?).isSome := by
  rcases hs with hs | ⟨-, ⟨e, he, -⟩ | ⟨e, he, -⟩⟩
  · cases hs with
    | step h _ => simp [h]
  · simp [he]
  · simp [he]

/-- A step of thread `j` grants only assumptions that `j` owns and that are enabled before the
step. -/
theorem grantsOnly_move (tp : ThreadPool Expr) (σ₁ σ₂ : State) (j : ThreadId) (e₂ : Expr)
    (efs : List Expr) :
    GrantsOnly (fun f : Idx => owner f = j ∧ (action f).enabled (tp, σ₁))
      (Fairness.Assumptions.move (tp, σ₁) (tp.set j e₂ ++ efs, σ₂)) := by
  intro f hf
  obtain ⟨⟨⟨_, hs⟩, hen⟩, hg⟩ := counterMove_eq_reset_iff.1 hf
  refine ⟨Decidable.byContradiction fun hj => grant_changes f _ _ hen hg ?_, hen⟩
  have hlt : owner f < tp.length := by simpa using isSome_getElem?_of_traceStep hs
  dsimp only
  rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_ne (Ne.symm hj)]

end Fairness.OwnedActions

/-! ## Lifting lemmas -/

section Lifting

open Fairness.OwnedActions (owner action)

variable {Expr State Event Val Ectx : Type} {GF : BundledGFunctors}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [ModelGS Idx GF]
variable [Crash Expr State Event Val] [Fairness.OwnedActions Idx Expr State]
  [L : LantanaGS Expr State Event Val GF] [TemporalInterp Expr State Event GF]

variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr} {Φ : Val → IProp GF}

omit [Crash Expr State Event Val] [Fairness.OwnedActions Idx Expr State] in
open Classical in
/-- The counts of a part handed in to a step come back with the grants of the step added. -/
private theorem counts_map_grants (S : Idx → Prop) (c : Idx → Nat) (mv : Idx → CounterMove) :
    Fair.counts (fun f => (if S f then some (c f) else none).map (· + (mv f).grants))
      ⊢@{IProp GF} Fair.countsOn S (fun f => c f + (mv f).grants) := by
  unfold Fair.countsOn
  refine Fair.counts_congr fun f => ?_
  by_cases h : S f
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

omit L [TemporalInterp Expr State Event GF] in
/-- The counts of a part that contains every assumption thread `i` owns that is enabled at
`(tp, σ₁)`, handed in with the layers, the witnesses and the continuation to a step of `i` from
there, in the form of the general lifting lemmas. -/
private theorem hand_in_countsOn {tp : ThreadPool Expr} {σ₁ : State} {mv : Idx → CounterMove}
    (hmv : GrantsOnly (fun f => owner f = i ∧ (action f).enabled (tp, σ₁)) mv) (A Y X : IProp GF) :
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

/-- `lwp_lift_step_gen_si` for a thread that hands in the counts `c` of a part `S` of the
assumptions, which contains every assumption the thread owns that is enabled at the
configuration: no step owes a fact about its grants, and the counts come back with the grants of
the step added. -/
theorem lwp_lift_step_gen_si_owned (he : toVal e₁ = none) :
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
              alc (|={∅}=>m
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                  |={∅,E}=> |={E}=>m (lWP e₂ @ s; i; E {{ Φ }} ∗
                    [∗list] j ↦ ef ∈ efs,
                      lWP ef @ s; (tp.length + j); ⊤
                        {{ lwp.liftTerm (tp.length + j) L.forkPost }})))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_gen_si he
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

/-- `lwp_lift_step_gen_si_owned` for a step that keeps the statuses. -/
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
              alc iprop(|={∅,E}=> |={E}=>m (lWP e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP ef @ s; (tp.length + j); ⊤ {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_gen_si_owned he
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
  iapply alc_wand $$ [] H
  iintro H
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep) $$ H

/-- `lwp_lift_step_gen_si_late` for a thread that hands in the counts `c` of a part `S` of the
assumptions, which contains every assumption the thread owns that is enabled at the
configuration: no step owes a fact about its grants, and the counts come back with the grants of
the step added. -/
theorem lwp_lift_step_gen_si_late_owned (he : toVal e₁ = none) :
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
              alc iprop(|={∅}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                |={∅}=>m (Th.nodes (tp.length + efs.length) (fun j =>
                    ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                  (Th.nodes (tp.length + efs.length) (fun j =>
                      Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                    |={∅,E}=>m (lWP e₂ @ s; i; E {{ Φ }} ∗
                      [∗list] j ↦ ef ∈ efs,
                        lWP ef @ s; (tp.length + j); ⊤
                          {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_gen_si_late he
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
  iapply hand_in_countsOn (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

/-- `lwp_lift_step_gen_later` for a thread that hands in the counts `c` of a part `S` of the
assumptions, which contains every assumption the thread owns that is enabled at the
configuration: no step owes a fact about its grants, and the counts come back with the grants of
the step added. -/
theorem lwp_lift_step_gen_later_owned (he : toVal e₁ = none) :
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
              ▷ (£ 1 ={∅,E}=∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j)
                  ={E}=∗ lWP e₂ @ s; i; E {{ Φ }} ∗
                    [∗list] j ↦ ef ∈ efs,
                      lWP ef @ s; (tp.length + j); ⊤
                        {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_gen_later he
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
  iapply hand_in_countsOn (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

/-- `lwp_lift_step_or_crashed_later_owned` with a base model update at the step's position `n`
between the opening of the state interpretation and the step. -/
theorem lwp_lift_step_or_crashed_later_owned_mupd (he : toVal e₁ = none)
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
              ▷ (£ 1 ={∅,E}=∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                lWP e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP ef @ s; (tp.length + j); ⊤ {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_or_crashed_later_mupd he hkeep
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
  iapply hand_in_countsOn (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

/-- `lwp_lift_step_gen_later_owned` for a step that keeps the statuses: no node goes in or comes
out, and the thread pays its bill or, crashed, steps for free and gets its bill back empty. -/
theorem lwp_lift_step_or_crashed_later_owned (he : toVal e₁ = none)
    (hkeep : KeepsCrashed i e₁) :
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
              ▷ (£ 1 ={∅,E}=∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                lWP e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP ef @ s; (tp.length + j); ⊤ {{ lwp.liftTerm (tp.length + j) L.forkPost }})))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_or_crashed_later_owned_mupd he hkeep
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imodintro
  iexact H

end Lifting

end Lantana
