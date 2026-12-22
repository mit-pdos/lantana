module

public import NoStepIndex.Extensions.ProgramLogic.Knowledge.Retained
public import NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

/-! # Stored tasks at the retained knowledge

The tasks of `Tests/ProgramLogic/Knowledge/StoredTask.lean` at `Claims.retained`: a task that
stores itself is introduced by a group of guarded proofs (`storeSelf_retained`), a wrapper captures
the evidence for the task it runs (`delay_retained`), and both are run at the retained knowledge
(`delay_storeSelf_wp`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.RetainedTask
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation Ordinals
open Lattice (GeneratedRetained retainedWand)
open Tests.ProgramLogic.Knowledge.StoredTask

variable {N : NSet Name} {r : Ordinal.{0}} {l : Loc} {t : Val}

/-- `t` is a retained task of the rank `r`. -/
def retainedTask (r : Ordinal.{0}) (t : Val) : WProp := tasks.retained (.rank (Rank.succ r)) ∅ t

theorem fits_retainedTask : Fits (Rank.succ r) (retainedTask r t) :=
  (tasks_atRank (Rank.succ r)).fits_retained t

theorem isTask_retainedTask : isTask r t ⊢ retainedTask r t := Claims.known_le_retained

/-- The rule holds at every stage, so its token closes the invariant there. -/
theorem storeSelf_introduce {G : Val → WProp}
    (hG : GeneratedRetained (tasks.valid (.rank (Rank.succ r)) ∅) G) :
    cellInv N r l ⊢ G (storeSelf l) := by
  refine tasks.generatedRetained_introduce (fun _ : Unit => storeSelf l)
    (env := fun _ _ => cellInv N r l) (fun _ _ _ _ => .rfl) (fun X _ ih _ => ?_) hG ()
  refine sep_elim_left.trans (.trans ?_ (gwp_pure_step (e₂ := hl(#l ← &(storeSelf l)))
    purePrimStep_beta))
  iintro #Hinv
  imod cellInv_acc (D := cellInterp X) (NSet.subset_univ N) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists storeSelf l
    iframe Hl
    imodintro
    iapply ih () $$ Hinv
  imodintro
  itrivial

theorem storeSelf_retained : cellInv N r l ⊢ retainedTask r (storeSelf l) :=
  storeSelf_introduce Lattice.generatedRetained_retained

/-- The task that runs the task `t`. -/
def delay (t : Val) : Val := hl_val(λ _, &t #())

/-- The evidence for `t` is captured before the first step and used after it. -/
theorem delay_wand :
    ⊢ retainedWand (tasks.valid (.rank (Rank.succ r)) ∅) t (delay t) :=
  tasks.retainedWand_of_guarded fun _ _ =>
    (sep_mono_left sep_elim_right).trans <| (tasks.resume (c := t) rfl).trans <|
      gwp_pure_step (e₂ := hl(&t #())) purePrimStep_beta

theorem delay_retained : retainedTask r t ⊢ retainedTask r (delay t) :=
  emp_sep.2.trans <| (sep_mono_left delay_wand).trans Lattice.retainedWand_retained

theorem delay_storeSelf_wp :
    cellInv N r l ⊢ pwp (.rank (Rank.succ r)) (dec (cellInterp (retainedTask r))) ∅ ⊥
      ⊤ hl(&(delay (storeSelf l)) #()) (fun _ => iprop(True)) :=
  storeSelf_retained.trans <| delay_retained.trans <|
    sep_true_mpr.trans (Claims.retained_wp (A := tasks))

end Tests.ProgramLogic.Knowledge.RetainedTask
end NoStepIndex

end
