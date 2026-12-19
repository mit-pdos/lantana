module

public import NoStepIndex.Examples.ProgramLogic.Knowledge.Callback
public import NoStepIndex.Model.Tower.Floor

/-! # A decoder with a floor knows the same tasks

A test of `same_known_of_fitsAll`, by which two decoders that agree where the knowledge fits know
the same claims (`Model/Combined/KnownFits.lean`). The tasks of
`Examples/ProgramLogic/Knowledge/Callback.lean` at the least rank `Rank.zero`, against another
decoder, whose interpretation reads the knowledge floored at the rank above each label and is
stratified at every knowledge (`flooredInterp_stratified`). At a knowledge that fits at
`Rank.succ Rank.zero` every floor disappears and the two interpretations are equal
(`flooredInterp_eq_cellInterp`), so the two decoders know the same tasks (`same_tasks`, by
`same_known_of_fitsAll`, `docs/two-foundations.md` §4).

The statement is limited in two ways. One carrier: the two decoders are at the same labels of the
same world, and differ only in the interpretation of the heap cells. The least rank: above it a
knowledge that fits at `Rank.succ r` need not fit at `Rank.succ s` for `s` below `r`, so the
floors of those labels need not disappear and the interpretations may differ there.

Main statements: `flooredInterp_eq_cellInterp`, `same_tasks`, `cellInterp_stratified`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.CallbackDecoder
open Knowledge.Callback
open Iris Iris.BI
open Iris.HeapLang (Loc Exp Val)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The interpretation with a floor at the knowledge `G`: the label `x` of rank `s` is the body of
the heap cell `x` at `G` floored at `Rank.succ s`. -/
abbrev flooredInterp (G : Val → WProp B) (s : Ordinal.{0}) (x : LabelAt B CellGF CellU s) :
    WProp B :=
  body (fun t => floor (Rank.succ s) (G t)) x.down

/-- The interpretation with a floor is stratified at every knowledge: the floor fits. -/
instance flooredInterp_stratified (G : Val → WProp B) : Stratified (flooredInterp G) where
  fits _ _ := Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The claims of the tasks, at the decoder with a floor: the interpretation with a floor
extended to the native labels. -/
abbrev flooredTasks : Claims B CellGF (WithNative CellU) Exp Val Val :=
  { tasks with dec := fun G => dec (WithNative.extend (flooredInterp G)) }

/-- At a knowledge that fits at `Rank.succ Rank.zero` the two interpretations are equal: it fits
at `Rank.succ s` for every rank `s`, where the floor disappears (`floor_of_fits`). -/
theorem flooredInterp_eq_cellInterp (G : Val → WProp B)
    (hG : FitsAll (Rank.succ Rank.zero) G) :
    flooredInterp G = cellInterp G := by
  funext s x
  have e : (fun t => floor (Rank.succ s) (G t)) = G := funext fun t =>
    floor_of_fits ((hG t).mono (Rank.succ_le_succ_iff.mpr (Rank.zero_le s)))
  change body (fun t => floor (Rank.succ s) (G t)) x.down = body G x.down
  rw [e]

/-- The two decoders know the same tasks under the bound `.rank (Rank.succ Rank.zero)`: their
validities agree at the knowledges that fit at `Rank.succ Rank.zero`, and the first preserves
fitting there (`same_known_of_fitsAll`). -/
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

/-- The interpretation with no floor is stratified at the tasks: the tasks fit at
`Rank.succ Rank.zero`, where it is the interpretation with a floor. -/
theorem cellInterp_stratified :
    Stratified (cellInterp (B := B) (isTask (Rank.zero : Ordinal.{0}))) := by
  rw [← flooredInterp_eq_cellInterp (isTask Rank.zero)
    (tasks_atRank (Rank.succ Rank.zero)).fits_known]
  infer_instance

end Tests.ProgramLogic.Knowledge.CallbackDecoder
end NoStepIndex

end
