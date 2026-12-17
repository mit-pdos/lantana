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

public import Lantana.ProgramLogic.Lifting

/-! # Pure steps

The lifting lemmas of the steps that keep the state and fork no thread, and of an expression
that is stuck at every state (`lwp_lift_pure_stuck`). A pure step updates the token `ς i e` of
the thread and the state interpretation together (`PureExecSI`); it is paid with one unit of fuel
of the bill and with witness layers, and gives back the witnesses' credits (`lwp_pure_step`);
`lwp_pure_step_simple` pays for `n` steps at once.
After Iris-Lean's `Iris.ProgramLogic.Lifting`; see `docs/program-logic.md`, §3.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Ordinals Ordinal
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (GrantsOnly)

section PureSteps

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

/-- A pure step of thread `i` from `fill K e₁` to `fill K e₂` that emits the events `es'` updates
the token `ς i e₁` and the state interpretation together. -/
class PureExecSI (ς : ThreadId → Expr → PROP) (i : ThreadId) : Prop where
  /-- Along the step, the token and the state interpretation are updated together. -/
  pureExecSI {K : Ectx} {e₁ e₂ : Expr} {σ : State} {es es' : List Event} {tp : ThreadPool Expr} :
    Language.Context (fill (Expr := Expr) K) → tp[i]? = some (fill K e₁) →
      primStep (e₁, σ) es' (e₂, σ, []) →
      ς i e₁ ∗ stateInterp σ es tp ⊢
        |==> (ς i e₂ ∗ stateInterp σ (es ++ es') (tp.set i (fill K e₂)))

variable {s : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e e₁ : Expr} {Φ : Val → PROP}
  {J : lwp.CallSpec_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}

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
    icases Obl.fuels_add (m + 1) 1 G $$ HF with ⟨HF, HF1⟩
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

end PureSteps

end Lantana
