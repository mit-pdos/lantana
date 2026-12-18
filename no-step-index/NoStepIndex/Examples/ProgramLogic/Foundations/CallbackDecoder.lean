module

public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower
public import NoStepIndex.Model.Tower.Floor

/-! # A decoder with a floor selects the same tasks

The layout of rank `0` of `Examples/ProgramLogic/Foundations/CallbackTower.lean` with another
decoder, whose interpretation reads the knowledge floored at the rank above each label and is
stratified at every knowledge (`flooredInterp_stratified`). At a knowledge that fits at
`Rank.succ 0` every floor disappears and the two interpretations are equal
(`flooredInterp_eq_cellInterp`), so the two layouts know the same tasks (`same_tasks`, by
`same_known_of_fitsAll`, `docs/two-foundations.md` §4).

The statement is limited in two ways. One carrier: the layouts differ only by the decoder, and
nothing is said of the flat world, whose propositions are of another type. The first rank: above
`0` a knowledge that fits at `Rank.succ r` need not fit at `Rank.succ s` for `s` below `r`, so the
floors of those labels need not disappear and the interpretations may differ there.

Main statements: `flooredInterp_eq_cellInterp`, `same_tasks`, `cellInterp_stratified`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackDecoder
open Foundations.Callback Foundations.CallbackTower
open Iris Iris.BI
open Iris.HeapLang (Loc Val)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The interpretation with a floor at the knowledge `G`: the label `x` of rank `s` is the body of
the cell `x` at `G` floored at `Rank.succ s`. -/
abbrev flooredInterp (G : Val → WProp B) (s : Nat) (x : LabelAt B CellGF CellU s) : WProp B :=
  Layout.body (fun t => floor (Rank.succ s) (G t)) x

/-- The interpretation with a floor is stratified at every knowledge: the floor fits. -/
instance flooredInterp_stratified (G : Val → WProp B) : Stratified (flooredInterp G) where
  fits _ _ := Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The floored layout: the layout of rank `0`, with the interpretation with a floor extended to
the native labels. -/
abbrev floored : Layout (WProp B) (IName Nat) (Label Nat B CellGF (WithNative CellU)) :=
  { cells 0 with dec := fun G => dec (WithNative.extend (flooredInterp G)) }

/-- At a knowledge that fits at `Rank.succ 0` the two interpretations are equal: it fits at
`Rank.succ s` for every rank `s`, where the floor disappears (`floor_of_fits`). -/
theorem flooredInterp_eq_cellInterp (G : Val → WProp B) (hG : FitsAll (Rank.succ 0) G) :
    flooredInterp G = cellInterp G := by
  funext s x
  have e : (fun t => floor (Rank.succ s) (G t)) = G := funext fun t =>
    floor_of_fits ((hG t).mono (Rank.succ_le_succ_iff.mpr (Nat.zero_le s)))
  change Layout.body (fun t => floor (Rank.succ s) (G t)) x = Layout.body G x
  rw [e]

/-- The two layouts know the same tasks: their validities agree at the knowledges that fit at
`Rank.succ 0`, and the first preserves fitting there (`same_known_of_fitsAll`). -/
theorem same_tasks : (cells (B := B) 0).isTask = floored.isTask := by
  refine same_known_of_fitsAll (b := Rank.succ (0 : Nat)) (fun _ h => (tasks_atRank 0).fits_valid h)
    fun G h => ?_
  have e : (cells 0).tasks.dec G = (floored (B := B)).tasks.dec G :=
    congrArg (fun D => dec (WithNative.extend D)) (flooredInterp_eq_cellInterp G h).symm
  funext c
  unfold Claims.valid
  rw [e]
  rfl

/-- The interpretation with no floor is stratified at the tasks: the tasks fit at `Rank.succ 0`,
where it is the interpretation with a floor. -/
theorem cellInterp_stratified : Stratified (cellInterp (B := B) (cells 0).isTask) := by
  rw [← flooredInterp_eq_cellInterp _ (tasks_atRank 0).fits_known]
  infer_instance

end Foundations.CallbackDecoder
end NoStepIndex

end
