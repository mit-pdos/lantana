/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Lifting
public import Lantana.ProofMode.Cofix
public import Lantana.Examples.Events.Lang

/-! # A language whose steps emit events: the step rule and the counter

`glwp_step`, the library's `glwp_lift_step_si` for this language: after a step from the state
`n`, the state interpretation is at the state `n + 1` with the events so far extended by those of
the step. `counter_spec`: the counter runs for ever, by coinduction (`lwp_cofix`).
See `docs/adequacy.md`, §2.1.

## Main statements
`glwp_step`, `counter_spec` -/

@[expose] public noncomputable section

namespace Lantana.Events

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal EvContext)
open Lantana.Model
open Ordinals (Ordinal)

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] [ModelIn Empty B] [TraceIn Exp St Nat B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Empty} {r g : LConf B GF Exp Empty → iProp B GF} {i : ThreadId}
  {E : NSet Name} {Φ : Empty → iProp B GF}

/-! ## The step rule -/

/-- `glwp_lift_step_si` for this language, which has no context, no fork, no crash, no witness
and no declared fairness assumption: the counter pays its bill `D`; after the step from the
state `n`, the state interpretation is at `n + 1` with the events so far `es` extended by the
events of the step, and the counter continues at `g, g`. -/
theorem glwp_step :
    (∀ (n : St) (es : List Nat) (tp : ThreadPool Exp), ⌜tp[i]? = some .count⌝ →
      stateInterp n es tp -∗ fupd β d E ∅ iprop(
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗
          (thCarriers i D -∗ fupd β d ∅ E iprop(stateInterp (n + 1) (es ++ stepEvents n) tp ∗
            mupd β d E E (glwp β d J g g i E Exp.count Φ)))))
      ⊢ glwp β d J r g i E Exp.count Φ := by
  iintro H
  iapply glwp_lift_step_si (rfl : toVal Exp.count = none)
    (KeepsCrashed.of_never (fun _ _ h => h) i Exp.count)
  iintro %K %n %es %tp %_ %hi Hs
  imod H $$ %n %es %tp %hi Hs with ⟨%D, HD, HF, H⟩
  imodintro
  isplitr
  · ipureintro
    exact reducible_count n
  iexists D
  iframe HD HF
  iexists ∅
  isplitr
  · iapply Wit.layers_empty
  iintro %es' %e₂ %n₂ %efs %hstep
  obtain ⟨hst, rfl⟩ := primStep_iff.mp hstep
  cases hst
  imodintro
  isplitr
  · ipureintro
    exact nofun
  iintro HD - -
  simp only [fill_eq, List.append_nil, List.set_eq_of_getElem? hi]
  ispecialize H $$ HD
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply mupd_wand $$ [] H
  iintro H
  iframe H
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

/-! ## The counter -/

/-- The counter, with an empty bill, runs for ever from any state. -/
theorem counter_spec : thCarriers i ∅ ⊢ glwp β d J r g i E Exp.count Φ := by
  iintro HD
  lwp_cofix as IH
  iapply glwp_step
  iintro %n %es %tp %_ Hs
  rw [stateInterp_eq]
  icases Hs with %hes
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hcl
  iexists ∅
  iframe HD
  isplitr
  · iapply Obl.fuels_empty
  iintro HD
  imod Hcl with -
  imodintro
  rw [stateInterp_eq]
  isplitr
  · ipureintro
    rw [hes, eventsUpTo_succ]
  iapply mupd_intro
  iapply IH $$ HD

end Lantana.Events
