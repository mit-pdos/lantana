module

public import NoStepIndex.Tests.ProgramLogic.Knowledge.Callback
public import NoStepIndex.Extensions.Model.Tower.Floor

/-! # A decoder with a floor knows the same tasks

A test of `same_known_of_fitsAll`: the tasks of `Callback.lean` at the least rank, against a
decoder that floors the knowledge at the rank above each label. At a knowledge that fits at
`Rank.succ Rank.zero` the floors disappear, so both know the same tasks (`same_tasks`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.CallbackDecoder
open Knowledge.Callback
open Iris Iris.BI
open Iris.HeapLang (Loc Exp Val)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] [HeapLangIn B]

/-- The interpretation with a floor: the body of the cell `x` at `G` floored at `Rank.succ s`. -/
abbrev flooredInterp (G : Val → WProp B) (s : Ordinal.{0}) (x : LabelAt B CellGF CellU s) :
    WProp B :=
  body (fun t => floor (Rank.succ s) (G t)) x.down

instance flooredInterp_stratified (G : Val → WProp B) : Stratified (flooredInterp G) where
  fits _ _ := Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The claims of the tasks at the decoder with a floor. -/
abbrev flooredTasks : Claims B CellGF (WithNative CellU) Exp Val Val :=
  { tasks with dec := fun G => dec (WithNative.extend (flooredInterp G)) }

theorem flooredInterp_eq_cellInterp (G : Val → WProp B)
    (hG : FitsAll (Rank.succ Rank.zero) G) :
    flooredInterp G = cellInterp G := by
  funext s x
  have e : (fun t => floor (Rank.succ s) (G t)) = G := funext fun t =>
    floor_of_fits ((hG t).mono (Rank.succ_le_succ_iff.mpr (Rank.zero_le s)))
  change body (fun t => floor (Rank.succ s) (G t)) x.down = body G x.down
  rw [e]

theorem same_tasks :
    isTask (B := B) (Rank.zero : Ordinal.{0}) =
      flooredTasks.known (.rank (Rank.succ Rank.zero)) ∅ := by
  refine same_known_of_fitsAll (b := Rank.succ Rank.zero)
    (fun _ h => (tasks_atRank (Rank.succ Rank.zero)).fits_valid h) fun G h => ?_
  have e : tasks.dec G = (flooredTasks (B := B)).dec G :=
    congrArg (fun D => dec (WithNative.extend D)) (flooredInterp_eq_cellInterp G h).symm
  funext c
  rw [Claims.valid_eq, Claims.valid_eq, e]
  rfl

theorem cellInterp_stratified :
    Stratified (cellInterp (B := B) (isTask (Rank.zero : Ordinal.{0}))) := by
  rw [← flooredInterp_eq_cellInterp (isTask Rank.zero)
    (tasks_atRank (Rank.succ Rank.zero)).fits_known]
  infer_instance

end Tests.ProgramLogic.Knowledge.CallbackDecoder
end NoStepIndex

end
