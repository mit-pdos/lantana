/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Lifting
public import Lantana.ProgramLogic.Coind
public import LantanaTest.Events.Lang

/-! # A language whose steps emit events: the step rule and the counter

`lwp_step`, the library's `lwp_lift_step_si` for this language: after a step from the state `n`,
the state interpretation is at the state `n + 1` with the events so far extended by those of the
step. `counter_spec`: the counter runs for ever, by coinduction (`lwp_coind`).
See `docs/adequacy.md`, §2.1.
-/

@[expose] public noncomputable section

namespace LantanaTest.Events

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

/-! ## The step rule -/

section Lifting
variable {GF : WorldSig} [InvGS GF] [ModelGS Empty GF.G] [TemporalGS Exp St Nat GF.I GF.G]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {Φ : Empty → IProp GF}
  {r g : lwp.Hyp Exp Empty (IProp GF)}

/-- `lwp_lift_step_si` for this language, which has no context, no fork, no crash, no witness
and no declared fairness assumption: the counter pays its bill `G`; after the step from the
state `n`, the state interpretation is at `n + 1` with the events so far `es` extended by the
events of the step, and the counter continues at `⟨g, g⟩`. -/
theorem lwp_step :
    (∀ (n : St) (es : List Nat) (tp : ThreadPool Exp), ⌜tp[i]? = some .count⌝ →
      stateInterp n es tp ={E,∅}=∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗
          (thCarriers i G -∗ |={∅,E}=> stateInterp (n + 1) (es ++ stepEvents n) tp ∗
            |={E}=>m lWP⟨g, g⟩ Exp.count @ s; i; E {{ Φ }}))
      ⊢ lWP⟨r, g⟩ Exp.count @ s; i; E {{ Φ }} := by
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
  · iapply Wit.layers_empty
  iintro %es' %e₂ %n₂ %efs %hstep
  obtain ⟨hst, rfl⟩ := primStep_iff.mp hstep
  cases hst
  imodintro
  isplitr
  · ipureintro
    exact nofun
  iintro HG - -
  simp only [fill_eq, List.append_nil, List.set_eq_of_getElem? hi]
  ispecialize H $$ HG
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
  iintro HG
  lwp_coind as IH
  iapply lwp_step
  iintro %n %es %tp %_ Hs
  rw [stateInterp_eq]
  icases Hs with %hes
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  iexists ∅
  iframe HG
  isplitr
  · iapply Obl.fuels_empty
  iintro HG
  imod Hcl with -
  imodintro
  rw [stateInterp_eq]
  isplitr
  · ipureintro
    rw [hes, eventsUpTo_succ]
  imodintro
  iapply IH $$ HG

end Lifting

end LantanaTest.Events
