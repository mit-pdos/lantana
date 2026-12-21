import CallStudy.Direct
import NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

/-! Same-rank tasks. These are direct proofs using just the two client rules
`cofix_step` and `run`, plus the existing generic heap-cell accessor proof. -/

noncomputable section
namespace NoStepIndex.CallStudy.Stored
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation Ordinals
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

variable {N : NSet Name} {r : Ordinal.{0}} {l : Loc} {t : Val}

def task (r : Ordinal.{0}) (t : Val) : WProp := known tasks (.rank (Rank.succ r)) t

theorem task_eq : task r t = isTask r t := congrFun known_eq t

theorem storable : Fits (Rank.succ r) (task r t) :=
  fits_known (tasks_atRank _) t

/-- Run an unknown task from the cell that licenses this very kind of task. -/
theorem knot_task : cellInv N r l ⊢ task r (knot l) :=
  cofix_step tasks (e' := hl((!#l) #())) purePrimStep_beta fun _ _ =>
    wand_intro <| sep_elim_left.trans <| gwp_run_cell_of fun t =>
      sep_true_mpr.trans (run tasks (c := t) rfl)

/-- The coinduction hypothesis supplies the token to close the invariant. -/
theorem store_task : cellInv N r l ⊢ task r (storeSelf l) := by
  refine cofix_step tasks (e' := hl(#l ← &(storeSelf l))) purePrimStep_beta fun G ih => ?_
  iintro #Hinv -
  imod cellInv_acc (D := cellInterp G) (NSet.subset_univ N) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists storeSelf l
    iframe Hl
    imodintro
    iapply ih $$ Hinv
  imodintro
  itrivial

/-- Discharge the tokens. This WP mentions neither an operation nor a free hypothesis. -/
theorem execute :
    task r t ⊢ pwp (.rank (Rank.succ r)) (dec (cellInterp (task r))) ∅ ⊥
      ⊤ hl(&t #()) (fun _ => iprop(True)) := by
  have h : task r = tasks.known (.rank (Rank.succ r)) ∅ := known_eq
  rw [h]
  exact Claims.known_plain.trans <| sep_true_mpr.trans wand_elim_left

end NoStepIndex.CallStudy.Stored
