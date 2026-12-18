module

public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower
public import NoStepIndex.Model.Tower.Floor

/-! # A decoder with a floor selects the same tasks

The layout of the least rank `Rank.zero` of `Examples/ProgramLogic/Foundations/CallbackTower.lean`,
at any rank order, with another decoder, whose interpretation reads the knowledge floored at the
rank above each label and is stratified at every knowledge (`flooredInterp_stratified`). At a
knowledge that fits at `Rank.succ Rank.zero` every floor disappears and the two interpretations
are equal (`flooredInterp_eq_cellInterp`), so the two layouts know the same tasks (`same_tasks`,
by `same_known_of_fitsAll`, `docs/two-foundations.md` §4).

The statement is limited in two ways. One carrier: the layouts differ only by the decoder, and
nothing is said of the flat world, whose propositions are of another type. The least rank: above
it a knowledge that fits at `Rank.succ r` need not fit at `Rank.succ s` for `s` below `r`, so the
floors of those labels need not disappear and the interpretations may differ there.

Main statements: `flooredInterp_eq_cellInterp`, `same_tasks`, `cellInterp_stratified`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackDecoder
open Foundations.Callback Foundations.CallbackTower
open Iris Iris.BI
open Iris.HeapLang (Loc Val)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The interpretation with a floor at the knowledge `G`: the label `x` of rank `s` is the body of
the heap cell `x` at `G` floored at `Rank.succ s`. -/
abbrev flooredInterp (G : Val → WProp I B) (s : I) (x : LabelAt B CellGF CellU s) : WProp I B :=
  Layout.body (fun t => floor (Rank.succ s) (G t)) x.down

/-- The interpretation with a floor is stratified at every knowledge: the floor fits. -/
instance flooredInterp_stratified (G : Val → WProp I B) : Stratified (flooredInterp G) where
  fits _ _ := Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The floored layout: the layout of the least rank, with the interpretation with a floor
extended to the native labels. -/
abbrev floored : Layout (WProp I B) (IName I) Name (Label I B CellGF (WithNative CellU)) :=
  { cells Rank.zero with dec := fun G => dec (WithNative.extend (flooredInterp G)) }

/-- At a knowledge that fits at `Rank.succ Rank.zero` the two interpretations are equal: it fits
at `Rank.succ s` for every rank `s`, where the floor disappears (`floor_of_fits`). -/
theorem flooredInterp_eq_cellInterp (G : Val → WProp I B)
    (hG : FitsAll (Rank.succ Rank.zero) G) :
    flooredInterp G = cellInterp G := by
  funext s x
  have e : (fun t => floor (Rank.succ s) (G t)) = G := funext fun t =>
    floor_of_fits ((hG t).mono (Rank.succ_le_succ_iff.mpr (Rank.zero_le s)))
  change Layout.body (fun t => floor (Rank.succ s) (G t)) x.down = Layout.body G x.down
  rw [e]

/-- The two layouts know the same tasks: their validities agree at the knowledges that fit at
`Rank.succ Rank.zero`, and the first preserves fitting there (`same_known_of_fitsAll`). -/
theorem same_tasks : (cells (B := B) (Rank.zero : I)).isTask = floored.isTask := by
  refine same_known_of_fitsAll (b := Rank.succ Rank.zero)
    (fun _ h => (tasks_atRank Rank.zero).fits_valid h) fun G h => ?_
  have e : (cells Rank.zero).tasks.dec G = (floored (B := B)).tasks.dec G :=
    congrArg (fun D => dec (WithNative.extend D)) (flooredInterp_eq_cellInterp G h).symm
  funext c
  rw [Claims.valid_eq, Claims.valid_eq, e]
  rfl

/-- The interpretation with no floor is stratified at the tasks: the tasks fit at
`Rank.succ Rank.zero`, where it is the interpretation with a floor. -/
theorem cellInterp_stratified :
    Stratified (cellInterp (B := B) (cells (Rank.zero : I)).isTask) := by
  rw [← flooredInterp_eq_cellInterp _ (tasks_atRank Rank.zero).fits_known]
  infer_instance

end Foundations.CallbackDecoder
end NoStepIndex

end
