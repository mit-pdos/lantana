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

public import Lantana.ProgramLogic.WeakestPre.Lifting

/-! # Pure steps

The lifting lemmas of the steps that keep the state and fork no thread. A pure step updates the
token `ς i e` of the thread and the state interpretation together (`PureExecSI`); every step,
pure or not, is paid with one unit of fuel of the bill and with witness layers, and gives back
the witnesses' credits. The one-step rules hold for any family of configurations (`lwpPre_…`),
as in the package's `wpPre_lift_pure_det_step`, and for the weakest precondition (`glwp_…`);
`glwp_pure_step` runs `n` steps of `PureExec`, and `glwp_pure_step_simple` pays for them at
once. After Iris-Lean's `Iris.ProgramLogic.Lifting`; see `docs/program-logic.md`, §3.

## Main statements
`PureExecSI`, `lwpPre_lift_pure_step_no_fork`, `glwp_lift_pure_step_no_fork`,
`lwpPre_lift_pure_det_step_no_fork`, `glwp_lift_pure_det_step_no_fork`, `glwp_pure_step`,
`glwp_pure_step_simple` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.PrimStep (primStep Reducible)
open Iris.ProgramLogic.Language (PurePrimStep PureExec toVal_none_of_reducible
  reducible_of_reducibleNoObs)
open Iris.ProgramLogic.EvContext (fill)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]

/-- A pure step of thread `i` from `fill K e₁` to `fill K e₂` that emits the events `es'` updates
the token `ς i e₁` and the state interpretation together. -/
class PureExecSI (ς : ThreadId → Expr → iProp B GF) (i : ThreadId) : Prop where
  /-- Along the step, the token and the state interpretation are updated together. -/
  pureExecSI {K : Ectx} {e₁ e₂ : Expr} {σ : State} {es es' : List Event} {tp : ThreadPool Expr} :
    Language.Context (fill (Expr := Expr) K) → tp[i]? = some (fill K e₁) →
      primStep (e₁, σ) es' (e₂, σ, []) →
      ς i e₁ ∗ stateInterp σ es tp ⊢
        |==> (ς i e₂ ∗ stateInterp σ (es ++ es') (tp.set i (fill K e₂)))

variable [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e₁ : Expr} {Φ : Val → iProp B GF}

/-! ## One pure step -/

/-- A pure step that forks no thread and grants nothing, for any family `W`: the thread pays one
unit of fuel of its bill, and the reduct continues in `W`. -/
theorem lwpPre_lift_pure_step_no_fork {W : LConf B GF Expr Val → iProp B GF} [Nonempty State]
    {ς : ThreadId → Expr → iProp B GF} [hς : PureExecSI ς i] (E' : NSet Name)
    (hsafe : ∀ σ₁, Reducible (e₁, σ₁))
    (hstep : ∀ σ₁ es e₂ σ₂ efs, primStep (e₁, σ₁) es (e₂, σ₂, efs) → σ₂ = σ₁ ∧ efs = [])
    (hkeep : KeepsCrashed i e₁)
    (hng : NeverGranted (Idx := Idx) i e₁) :
    fupd β d E E' iprop(ς i e₁ ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
      ∀ (σ : State) (es : List Event) (e₂ : Expr), ⌜primStep (e₁, σ) es (e₂, σ, [])⌝ -∗
        ς i e₂ -∗ thCarriers i D -∗ Wit.creds R -∗
        fupd β d E' E (mupd β d E E (W (i, E, e₂, Φ))))
      ⊢ lwpPre β d W (i, E, e₁, Φ) := by
  iintro H
  iapply lwpPre_lift_step_nodes (toVal_none_of_reducible (hsafe Classical.ofNonempty))
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  icases historyTInterp_step h n σ₁ tp $$ Hσ with ⟨Hs, Hσ⟩
  imod H with ⟨Hc, %D, HD, HF, %R, HR, H⟩
  ihave Hcn := Fair.counts_none (B := B) (GF := GF) (Idx := Idx)
  iapply fupd_mask_intro empty_subset
  iintro Hclose
  iapply mupdBase_intro
  isplitr
  · ipureintro
    exact hsafe σ₁
  iintro %es %e₂ %σ₂ %efs %hst
  obtain ⟨rfl, rfl⟩ := hstep _ _ _ _ _ hst
  imod hς.pureExecSI (es := histEvents h) hK hi hst $$ [Hc Hs] with ⟨Hc, Hs⟩
  · iframe
  imodintro
  iexists D, D
  iframe HD
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iexists R, ∅, fun _ => none
  iframe HR Hcn
  isplitr
  · ipureintro
    exact (hng K tp _ es e₂ _ [] hK hi hst).mono fun _ => False.elim
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD HW - - -
  iapply mupdBase_intro
  iapply Th.nodes_unchanged _ (hkeep K tp _ es e₂ _ [] hK hi hst)
  ispecialize H $$ %_ %es %e₂ %hst Hc HD HW
  rw [List.append_nil]
  iapply fupd_mupdFancy
  imod Hclose
  imod H with H
  imod Hσ $$ %_ %(tp.set i (fill K e₂)) %es Hs with Hσ
  imodintro
  iframe Hσ
  imod H with H
  imodintro
  iframe H
  iempintro

/-- A pure step that forks no thread and grants nothing: the reduct continues at the hypotheses
`g, g`. -/
theorem glwp_lift_pure_step_no_fork [Nonempty State] {ς : ThreadId → Expr → iProp B GF}
    [PureExecSI ς i] (E' : NSet Name)
    (hsafe : ∀ σ₁, Reducible (e₁, σ₁))
    (hstep : ∀ σ₁ es e₂ σ₂ efs, primStep (e₁, σ₁) es (e₂, σ₂, efs) → σ₂ = σ₁ ∧ efs = [])
    (hkeep : KeepsCrashed i e₁) (hng : NeverGranted (Idx := Idx) i e₁) :
    fupd β d E E' iprop(ς i e₁ ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
      ∀ (σ : State) (es : List Event) (e₂ : Expr), ⌜primStep (e₁, σ) es (e₂, σ, [])⌝ -∗
        ς i e₂ -∗ thCarriers i D -∗ Wit.creds R -∗
        fupd β d E' E (mupd β d E E (glwp β d J g g i E e₂ Φ)))
      ⊢ glwp β d J r g i E e₁ Φ :=
  (lwpPre_lift_pure_step_no_fork (W := glwpConf β d J g g) E' hsafe hstep hkeep hng).trans
    lwpPre_glwp

/-- A pure deterministic step that forks no thread and grants nothing, for any family `W`. -/
theorem lwpPre_lift_pure_det_step_no_fork {W : LConf B GF Expr Val → iProp B GF}
    [Nonempty State] {ς : ThreadId → Expr → iProp B GF} [PureExecSI ς i]
    (E' : NSet Name) {e₂ : Expr} (hsafe : ∀ σ₁, Reducible (e₁, σ₁))
    (hdet : ∀ σ₁ es e₂' σ₂ efs, primStep (e₁, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) (hkeep : KeepsCrashed i e₁)
    (hng : NeverGranted (Idx := Idx) i e₁) :
    fupd β d E E' iprop(ς i e₁ ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i D -∗ Wit.creds R -∗
        fupd β d E' E (mupd β d E E (W (i, E, e₂, Φ)))))
      ⊢ lwpPre β d W (i, E, e₁, Φ) := by
  iintro H
  iapply lwpPre_lift_pure_step_no_fork (ς := ς) E' hsafe
    (fun _ _ _ _ _ h => ⟨(hdet _ _ _ _ _ h).1, (hdet _ _ _ _ _ h).2.2⟩) hkeep hng
  imod H with ⟨Hc, %D, HD, HF, %R, HR, H⟩
  imodintro
  iframe Hc
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %σ %es %e₂' %hst Hc HD HW
  obtain ⟨-, rfl, -⟩ := hdet _ _ _ _ _ hst
  iapply H $$ Hc HD HW

/-- A pure deterministic step that forks no thread and grants nothing: the reduct continues at
the hypotheses `g, g`. -/
theorem glwp_lift_pure_det_step_no_fork [Nonempty State] {ς : ThreadId → Expr → iProp B GF}
    [PureExecSI ς i] (E' : NSet Name) {e₂ : Expr}
    (hsafe : ∀ σ₁, Reducible (e₁, σ₁))
    (hdet : ∀ σ₁ es e₂' σ₂ efs, primStep (e₁, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) (hkeep : KeepsCrashed i e₁)
    (hng : NeverGranted (Idx := Idx) i e₁) :
    fupd β d E E' iprop(ς i e₁ ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i D -∗ Wit.creds R -∗
        fupd β d E' E (mupd β d E E (glwp β d J g g i E e₂ Φ))))
      ⊢ glwp β d J r g i E e₁ Φ :=
  (lwpPre_lift_pure_det_step_no_fork (W := glwpConf β d J g g) E' hsafe hdet hkeep hng).trans
    lwpPre_glwp

/-! ## Several pure steps -/

/-- `n > 0` pure steps, each paid with one unit of fuel of the bill and with witness layers, and
each giving back the witnesses' credits. -/
theorem glwp_pure_step [Nonempty State] {ς : ThreadId → Expr → iProp B GF}
    [PureExecSI ς i] (n : Nat) (hn : 0 < n) (E' : NSet Name) {φ : Prop}
    {e₂ : Expr} [hex : PureExec φ n e₁ e₂] (hφ : φ)
    (hkeep : ∀ e e' : Expr, PurePrimStep e e' → KeepsCrashed i e)
    (hng : ∀ e e' : Expr, PurePrimStep e e' → NeverGranted (Idx := Idx) i e) :
    ς i e₁ ∗ Nat.repeat (fun P => fupd β d E E' iprop(
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          (thCarriers i D -∗ Wit.creds R -∗ fupd β d E' E (mupd β d E E P)))) n
      iprop(ς i e₂ -∗ mupd β d E E (glwp β d J g g i E e₂ Φ))
      ⊢ glwp β d J r g i E e₁ Φ := by
  -- After the first step the hypotheses are `g, g`: the induction carries `r' = g` at `0`.
  suffices h : ∀ (k : Nat) (a : Expr) (r' : LConf B GF Expr Val → iProp B GF),
      Relation.Iterate PurePrimStep k a e₂ → (k = 0 → r' = g) →
      ς i a ∗ Nat.repeat (fun P => fupd β d E E' iprop(
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          (thCarriers i D -∗ Wit.creds R -∗ fupd β d E' E (mupd β d E E P)))) k
        iprop(ς i e₂ -∗ mupd β d E E (glwp β d J g g i E e₂ Φ))
        ⊢ glwp β d J r' g i E a Φ from
    h n e₁ r (hex.pureExec hφ) fun h0 => absurd h0 (Nat.pos_iff_ne_zero.mp hn)
  intro k a r' hexec
  induction hexec using Relation.Iterate.head_induction_on generalizing r' with
  | rfl =>
    intro hr
    obtain rfl := hr rfl
    simp only [Nat.repeat]
    iintro ⟨Hc, H⟩
    iapply mupd_glwp
    iapply H $$ Hc
  | @head k a c hpure _ IH =>
    intro _
    simp only [Nat.repeat]
    iintro ⟨Hc, H⟩
    iapply glwp_lift_pure_det_step_no_fork (ς := ς) E' (e₂ := c)
      (fun σ => reducible_of_reducibleNoObs (hpure.safe σ))
      (fun _ _ _ _ _ h => let ⟨_, h₁, h₂, h₃⟩ := hpure.deterministic h; ⟨h₁.symm, h₂.symm, h₃⟩)
      (hkeep _ _ hpure) (hng _ _ hpure)
    imod H with ⟨%D, HD, HF, %R, HR, H⟩
    imodintro
    iframe Hc
    iexists D
    iframe HD HF
    iexists R
    iframe HR
    iintro Hc HD HW
    ispecialize H $$ HD HW
    imod H with H
    imodintro
    imod H with H
    imodintro
    iapply IH g fun _ => rfl
    iframe

/-- The iterated premise of `glwp_pure_step` from the fuel of `m + 1` steps. -/
private theorem pure_step_simple_aux (D R : OblIds) (X : iProp B GF) (m : Nat) :
    thCarriers i D ∗ Obl.fuels D ((m + 1 : Nat) : Measure) ∗ Wit.layers R ∗
      (thCarriers i D -∗ ([∗set] r ∈ R, Wit.cred r ((m + 1 : Nat) : Fuel) ∨ Obl.discharged r) -∗
        X)
      ⊢ Nat.repeat (fun P => fupd β d E E iprop(
          ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
            (thCarriers i D -∗ Wit.creds R -∗ fupd β d E E (mupd β d E E P)))) (m + 1) X := by
  induction m generalizing X with
  | zero =>
    simp only [Nat.repeat]
    iintro ⟨HD, HF, #HR, H⟩
    imodintro
    iexists D
    iframe HD HF
    iexists R
    iframe HR
    iintro HD HW
    imodintro
    imodintro
    iunfold Wit.creds at HW
    iapply H $$ HD HW
  | succ m IH =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl]
    simp only [Nat.repeat] at IH ⊢
    iintro ⟨HD, HF, #HR, H⟩
    icases Obl.fuels_add (m + 1) 1 D $$ HF with ⟨HF, HF1⟩
    imodintro
    iexists D
    iframe HD HF1
    iexists R
    iframe HR
    iintro HD HW1
    imodintro
    imodintro
    iapply IH
    iframe HD HF HR
    iintro HD HW
    iapply H $$ HD [HW HW1]
    iapply Wit.creds_succ R (m + 1)
    iframe

/-- `n > 0` pure steps paid at once with `n` units of fuel of the bill: the paper's STEP-PURE
and STEP-PURE-WIT in one. -/
theorem glwp_pure_step_simple [Nonempty State] {ς : ThreadId → Expr → iProp B GF}
    [PureExecSI ς i] (n : Nat) (hn : 0 < n) (D R : OblIds) {φ : Prop} {e₂ : Expr}
    [PureExec φ n e₁ e₂] (hφ : φ)
    (hkeep : ∀ e e' : Expr, PurePrimStep e e' → KeepsCrashed i e)
    (hng : ∀ e e' : Expr, PurePrimStep e e' → NeverGranted (Idx := Idx) i e) :
    ς i e₁ ∗ thCarriers i D ∗ Obl.fuels D (n : Measure) ∗ Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i D -∗ ([∗set] r ∈ R, Wit.cred r (n : Fuel) ∨ Obl.discharged r) -∗
        mupd β d E E (glwp β d J g g i E e₂ Φ))
      ⊢ glwp β d J r g i E e₁ Φ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  iintro ⟨Hc, HD, HF, HR, H⟩
  iapply glwp_pure_step (ς := ς) (m + 1) hn E hφ hkeep hng
  iframe Hc
  iapply pure_step_simple_aux D R _ m
  iframe HD HF HR
  iintro HD HW Hc
  iapply H $$ Hc HD HW

end Lantana

end
