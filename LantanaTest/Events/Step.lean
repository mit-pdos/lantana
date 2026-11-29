/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Lifting
public import LantanaTest.Events.Lang

/-! # A language whose steps emit events: the step rule and the counter

`lwp_step`, the library's `lwp_lift_step_si` for this language: after a step from the state `n`,
the state interpretation is at the state `n + 1` with the events so far extended by those of the
step. `counter_spec`: the counter runs for ever, by Löb induction with the later credit of each
step.
-/

@[expose] public noncomputable section

namespace LantanaTest.Events

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

theorem set_self {tp : ThreadPool Exp} {i : ThreadId} {e : Exp} (hi : tp[i]? = some e) :
    tp.set i e = tp := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← heq, List.set_getElem_self hlt]

/-! ## The step rule -/

section Lifting
variable {GF : BundledGFunctors} [ModelGS Empty GF] [TemporalGS Exp St Nat GF]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {Φ : Empty → IProp GF}

/-- `lwp_lift_step_si` for this language, which has no context, no fork, no crash, no witness
and no declared fairness assumption: the counter pays its bill `G`; after the step from the
state `n`, the state interpretation is at `n + 1` with the events so far `es` extended by the
events of the step. -/
theorem lwp_step :
    (∀ (n : St) (es : List Nat) (tp : ThreadPool Exp), ⌜tp[i]? = some .count⌝ →
      stateInterp n es tp ={E,∅}=∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗
          (thCarriers i G -∗ alc iprop(|={∅,E}=> stateInterp (n + 1) (es ++ stepEvents n) tp ∗
            |={E}=>m lWP Exp.count @ s; i; E {{ Φ }})))
      ⊢ lWP Exp.count @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_si (rfl : toVal Exp.count = none)
    (KeepsCrashed.of_never (fun _ _ h => h) i Exp.count)
  iintro %K %n %es %tp %_ %hi Hs
  imod H $$ %n %es %tp %hi Hs with ⟨%G, HG, HF, H⟩
  imodintro
  isplitr
  · ipureintro
    cases s
    · exact reducible_count n
    · trivial
  iexists G
  iframe HG HF
  iexists ∅
  isplitr
  · iunfold Wit.layers
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  iintro %es' %e₂ %n₂ %efs %hstep
  obtain ⟨hst, rfl⟩ := primStep_iff.mp hstep
  cases hst
  imodintro
  isplitr
  · ipureintro
    exact nofun
  iintro HG - -
  simp only [fill_eq, List.append_nil, set_self hi]
  ispecialize H $$ HG
  iapply alc_wand $$ [] H
  iintro H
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
theorem counter_spec : ⊢ thCarriers i ∅ -∗ lWP Exp.count @ s; i; E {{ Φ }} := by
  iloeb as IH
  iintro HG
  iapply lwp_step
  iintro %n %es %tp %_ Hs
  rw [stateInterp_eq]
  icases Hs with %hes
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  iexists ∅
  iframe HG
  isplitr
  · iunfold Obl.fuels
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  iintro HG
  iapply (alc_credits 1).mpr
  iapply alc_intro
  iintro Hc
  imod Hcl with -
  imodintro
  rw [stateInterp_eq]
  isplitr
  · ipureintro
    rw [hes, eventsUpTo_succ]
  imodintro
  iapply lwp_credit_later $$ Hc
  inext
  iapply IH $$ HG

end Lifting

end LantanaTest.Events
