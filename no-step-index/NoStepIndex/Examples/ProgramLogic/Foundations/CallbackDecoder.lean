import NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower

/-! # The decoder with no floor selects the same tasks

The layout of rank `0` of `Examples/ProgramLogic/Foundations/CallbackTower.lean`, `cells 0`, with
another decoder: `simple` interprets the name `l` of every rank as the body of the cell `l` at the
knowledge itself (`plainDec`), with no floor. Everything else is the same, and so is the world.
This is `same_on_support` at work (`docs/two-foundations.md` §4).

At rank `0` the choice of the decoder does not change what is known. A knowledge that fits at
`Rank.succ 0` fits at `Rank.succ s` for every rank `s`, so there every floor disappears and the two
decoders are equal (`same_decoder`). So the validities of the claims of the two layouts agree at
the knowledges that fit at `Rank.succ 0`; the first preserves fitting there (`level`); and so they
know the same: the tasks are the same (`same_tasks`, by `same_on_support`). The simple layout
realizes the interface by `rfl` (`plain_realizes`), as the flat world does, and its decoder at the
tasks is stratified (`simple_stratified`): the tasks fit at `Rank.succ 0`, where the two decoders
are equal. At a knowledge that does not fit, nothing makes `plainDec G` stratified.

The statement is limited in two ways.

* *One carrier.* The two layouts are on the same propositions, `Logic B`, and differ only by the
  decoder. Nothing is said of the flat world of
  `Examples/ProgramLogic/Foundations/CallbackFlat.lean`, whose propositions are of another type: the flat world and the tower share the proof of the callback, not their tasks.
* *The first rank.* At a rank `r` above `0`, a knowledge that fits at `Rank.succ r` need not fit at
  `Rank.succ s` for a rank `s` below `r`, so the floor of the names of rank `s` need not disappear
  and the decoders may differ at those names. A comparison at a higher rank has to deal with them.

| Statement | Here |
|---|---|
| at a knowledge that fits at `Rank.succ 0`, the decoders are equal | `same_decoder` |
| the simple layout realizes the interface, by `rfl` | `plain_realizes` |
| the two layouts know the same tasks | `same_tasks` |
| the decoder with no floor is stratified at the tasks | `simple_stratified` | -/

noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackDecoder
open Foundations.Callback Foundations.CallbackTower
open Iris Iris.BI
open Iris.HeapLang (Loc Val)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]

/-- The decoder with no floor at the knowledge `G`: the name `l` of any rank is the body of the
cell `l` at `G`. -/
abbrev plainDec (G : Val → Logic B) (s : Nat) (l : CellU (Carrier B CellGF s)) : Logic B :=
  Layout.body G l

/-- The simple layout: the layout of rank `0`, with the decoder with no floor. -/
abbrev simple : Layout (Logic B) (IName Nat) (Label Nat B CellGF CellU) :=
  { cells 0 with decode := fun G => dec (plainDec G) }

/-- **At a knowledge that fits at `Rank.succ 0`, the two decoders are equal**: it fits at
`Rank.succ s` for every rank `s`, where the floor disappears (`read_supported`). -/
theorem same_decoder (G : Val → Logic B) (hG : FitsAll (Rank.succ 0) G) :
    cellDec G = plainDec G := by
  funext s l
  exact read_supported s G (fun t => (hG t).mono (Rank.succ_le_succ_iff.mpr (Nat.zero_le s))) l

/-- **The simple layout realizes the interface**: the equation of the decoder is its
definition. -/
theorem plain_realizes : (simple (B := B)).Realizes where
  subset := (realizes (B := B) 0).subset
  fresh := (realizes (B := B) 0).fresh
  read _ _ _ := rfl

/-- **The two layouts know the same tasks**: their validities agree at the knowledges that fit at
`Rank.succ 0`, and the first preserves fitting there (`same_on_support`). -/
theorem same_tasks : (cells (B := B) 0).task = simple.task := by
  refine same_on_support (b := Rank.succ (0 : Nat)) (fun _ h => (level 0).fits_valid (J := ∅) h)
    fun G h => ?_
  have e : (cells 0).tasks.dec G = (simple (B := B)).tasks.dec G := congrArg dec (same_decoder G h)
  funext c
  unfold Claims.valid
  rw [e]
  rfl

/-- **The decoder with no floor is stratified at the tasks**: the tasks fit at `Rank.succ 0`, and
there it is the decoder of the tower (`same_tasks`, `same_decoder`). -/
theorem simple_stratified : Stratified (plainDec (B := B) simple.task) := by
  rw [← same_tasks, ← same_decoder _ ((level 0).fits_known (J := ∅))]
  infer_instance

end Foundations.CallbackDecoder
end NoStepIndex

end
