module

public import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower

/-! # A decoder with a floor selects the same tasks

The layout of rank `0` of `Examples/ProgramLogic/Foundations/CallbackTower.lean` with another
decoder, whose interpretation reads the knowledge floored at the rank above each label and is
stratified at every knowledge (`flooredDec_stratified`). At a knowledge that fits at `Rank.succ 0`
every floor disappears and the two interpretations are equal (`flooredDec_eq_cellDec`), so the
two layouts know the same tasks (`same_tasks`, by `same_on_support`, `docs/two-foundations.md`
§4).

The statement is limited in two ways. One carrier: the layouts differ only by the decoder, and
nothing is said of the flat world, whose propositions are of another type. The first rank: above
`0` a knowledge that fits at `Rank.succ r` need not fit at `Rank.succ s` for `s` below `r`, so the
floors of those labels need not disappear and the interpretations may differ there.

Main statements: `flooredDec_eq_cellDec`, `same_tasks`, `plain_stratified`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackDecoder
open Foundations.Callback Foundations.CallbackTower
open Iris Iris.BI
open Iris.HeapLang (Loc Val)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The interpretation with a floor at the knowledge `G`: the label `l` of rank `s` is the body of
the cell `l` at `G` floored at `Rank.succ s`. -/
abbrev flooredDec (G : Val → Logic B) (s : Nat) (l : LabelAt B CellGF CellU s) : Logic B :=
  Layout.body (fun t => floor (Rank.succ s) (G t)) l

/-- The interpretation with a floor is stratified at every knowledge: the floor fits. -/
instance flooredDec_stratified (G : Val → Logic B) : Stratified (flooredDec G) where
  fits _ _ := Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The floored layout: the layout of rank `0`, with the interpretation with a floor extended to
the native labels. -/
abbrev floored : Layout (Logic B) (IName Nat) (Label Nat B CellGF (WithNative CellU)) :=
  { cells 0 with decode := fun G => dec (WithNative.extend (flooredDec G)) }

/-- At a knowledge that fits at `Rank.succ 0` the two interpretations are equal: it fits at
`Rank.succ s` for every rank `s`, where the floor disappears (`floor_of_fits`). -/
theorem flooredDec_eq_cellDec (G : Val → Logic B) (hG : FitsAll (Rank.succ 0) G) :
    flooredDec G = cellDec G := by
  funext s l
  have e : (fun t => floor (Rank.succ s) (G t)) = G := funext fun t =>
    floor_of_fits ((hG t).mono (Rank.succ_le_succ_iff.mpr (Nat.zero_le s)))
  change Layout.body (fun t => floor (Rank.succ s) (G t)) l = Layout.body G l
  rw [e]

/-- The two layouts know the same tasks: their validities agree at the knowledges that fit at
`Rank.succ 0`, and the first preserves fitting there (`same_on_support`). -/
theorem same_tasks : (cells (B := B) 0).task = floored.task := by
  refine same_on_support (b := Rank.succ (0 : Nat)) (fun _ h => (level 0).fits_valid h)
    fun G h => ?_
  have e : (cells 0).tasks.dec G = (floored (B := B)).tasks.dec G :=
    congrArg (fun D => dec (WithNative.extend D)) (flooredDec_eq_cellDec G h).symm
  funext c
  unfold Claims.valid
  rw [e]
  rfl

/-- The interpretation with no floor is stratified at the tasks: the tasks fit at `Rank.succ 0`,
where it is the interpretation with a floor. -/
theorem plain_stratified : Stratified (cellDec (B := B) (cells 0).task) := by
  rw [← flooredDec_eq_cellDec _ (level 0).fits_known]
  infer_instance

end Foundations.CallbackDecoder
end NoStepIndex

end

end
