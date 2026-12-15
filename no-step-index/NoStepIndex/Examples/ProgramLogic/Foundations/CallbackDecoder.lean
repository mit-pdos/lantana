import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower

/-! # A decoder with a floor selects the same tasks

The layout of rank `0` of `Examples/ProgramLogic/Foundations/CallbackTower.lean`, `cells 0`, with
another decoder: `floored` interprets the name `l` of rank `s` as the body of the cell `l` at the
knowledge floored at `Rank.succ s` (`flooredDec`). The floor makes this decoder stratified at
every knowledge (`flooredDec_stratified`), with no hypothesis on the knowledge. Everything else is
the same, and so is the world. This is `same_on_support` at work (`docs/two-foundations.md` §4).

At rank `0` the choice of the decoder does not change what is known. A knowledge that fits at
`Rank.succ 0` fits at `Rank.succ s` for every rank `s`, so there every floor disappears and the two
decoders are equal (`same_decoder`). So the validities of the claims of the two layouts agree at
the knowledges that fit at `Rank.succ 0`; the first preserves fitting there (`level`); and so they
know the same: the tasks are the same (`same_tasks`, by `same_on_support`). The decoder with no
floor at the tasks is stratified (`plain_stratified`): the tasks fit at `Rank.succ 0`, where the
two decoders are equal.

The statement is limited in two ways.

* *One carrier.* The two layouts are on the same propositions, `Logic B`, and differ only by the
  decoder. Nothing is said of the flat world of
  `Examples/ProgramLogic/Foundations/CallbackFlat.lean`, whose propositions are of another type:
  the flat world and the tower share the proof of the callback, not their tasks.
* *The first rank.* At a rank `r` above `0`, a knowledge that fits at `Rank.succ r` need not fit at
  `Rank.succ s` for a rank `s` below `r`, so the floor of the names of rank `s` need not disappear
  and the decoders may differ at those names. A comparison at a higher rank has to deal with them.

| Statement | Here |
|---|---|
| the decoder with a floor is stratified at every knowledge | `flooredDec_stratified` |
| at a knowledge that fits at `Rank.succ 0`, the decoders are equal | `same_decoder` |
| the two layouts know the same tasks | `same_tasks` |
| the decoder with no floor is stratified at the tasks | `plain_stratified` | -/

noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackDecoder
open Foundations.Callback Foundations.CallbackTower
open Iris Iris.BI
open Iris.HeapLang (Loc Val)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The decoder with a floor at the knowledge `G`: the name `l` of rank `s` is the body of the cell
`l` at `G` floored at `Rank.succ s`. -/
abbrev flooredDec (G : Val → Logic B) (s : Nat) (l : CellU (Carrier B CellGF s)) : Logic B :=
  Layout.body (fun t => floor (Rank.succ s) (G t)) l

/-- The decoder with a floor is stratified at every knowledge: the floor fits. -/
instance flooredDec_stratified (G : Val → Logic B) : Stratified (flooredDec G) where
  fits _ _ := Fits.exists fun _ => (fits_pointsTo _ _ _).sep fits_floor.intuitionistically

/-- The floored layout: the layout of rank `0`, with the decoder with a floor. -/
abbrev floored : Layout (Logic B) (IName Nat) (Label Nat B CellGF CellU) :=
  { cells 0 with decode := fun G => dec (flooredDec G) }

/-- **At a knowledge that fits at `Rank.succ 0`, the two decoders are equal**: it fits at
`Rank.succ s` for every rank `s`, where the floor disappears (`floor_of_fits`). -/
theorem same_decoder (G : Val → Logic B) (hG : FitsAll (Rank.succ 0) G) :
    flooredDec G = cellDec G := by
  funext s l
  have e : (fun t => floor (Rank.succ s) (G t)) = G := funext fun t =>
    floor_of_fits ((hG t).mono (Rank.succ_le_succ_iff.mpr (Nat.zero_le s)))
  change Layout.body (fun t => floor (Rank.succ s) (G t)) l = Layout.body G l
  rw [e]

/-- **The two layouts know the same tasks**: their validities agree at the knowledges that fit at
`Rank.succ 0`, and the first preserves fitting there (`same_on_support`). -/
theorem same_tasks : (cells (B := B) 0).task = floored.task := by
  refine same_on_support (b := Rank.succ (0 : Nat)) (fun _ h => (level 0).fits_valid h)
    fun G h => ?_
  have e : (cells 0).tasks.dec G = (floored (B := B)).tasks.dec G :=
    congrArg dec (same_decoder G h).symm
  funext c
  unfold Claims.valid
  rw [e]
  rfl

/-- **The decoder with no floor is stratified at the tasks**: the tasks fit at `Rank.succ 0`, and
there it is the decoder with a floor (`same_decoder`). -/
theorem plain_stratified : Stratified (cellDec (B := B) (cells 0).task) := by
  rw [← same_decoder _ (level 0).fits_known]
  infer_instance

end Foundations.CallbackDecoder
end NoStepIndex

end
