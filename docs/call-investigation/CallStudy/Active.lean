import CallStudy.Machine
import CallStudy.Exact

/-! Test which resources the alternating machine semantically needs.
Its active hart alone suffices at every restoration. -/

noncomputable section
namespace NoStepIndex.CallStudy.Active
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Machine Machine.Code Switch
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (WProp)

theorem run (G : Index → WProp) (a : Resume) :
    active a.2.1 ⊢ pwp bound (decode G) ∅ ⊥ ⊤ (start a) post := by
  refine gwp_cofix_map (P := fun t : Resume => active t.2.1) (E := fun _ => ⊤)
    (e := start) (Φ := fun _ => post) ?_ a
  rintro g _ ih ⟨i, h, b⟩
  iintro H
  iapply take_step (Step.first (i, h, b))
  isplitl [H]
  · iexact H
  iintro H
  iapply take_step (Step.second (i, h, b))
  isplitl [H]
  · iexact H
  iintro H
  cases b
  · simp only [next, Bool.false_eq_true, ↓reduceIte]
    iapply gwp_of_pure_step_self (spin_step h)
  · simp only [next, ↓reduceIte]
    iapply gwp_base
    iapply ih (peer i h, h, true) $$ H

theorem issue (q : Index) : ⊢ K q := by
  refine Claims.known_of_plain fun G _ => wand_intro (sep_elim_right.trans ?_)
  iintro ⟨-, -, %j, %b, -, -, -, H⟩
  iapply run G q.2.2 $$ H

theorem exact_known : K = jobs.valid bound ∅ K := by
  apply Exact.licence.fixed.mpr
  exact Std.le_antisymm (fun _ => Claims.known_plain) (fun q => affine.trans (issue q))

theorem accept (i : Party) (m : Unit) :
    ticket S (jobs.plain bound ∅ K) i m ⊢ ticket S K i m := by
  iintro - %a -
  iapply issue

end NoStepIndex.CallStudy.Active
