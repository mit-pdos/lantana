module

public import NoStepIndex.Tests.ProgramLogic.Formula.World
public import NoStepIndex.ProgramLogic.Formula.Replacement

/-! # A list of cells: a finite separating conjunction of codes

A test of the polarity of a finite separating conjunction of codes (`Moves.bigSepL`). The code of a
list of cells at the world of `Tests/ProgramLogic/Formula/World.lean`, and how it moves
(`docs/two-foundations.md` §5, "Positions and replacement"). `cells ι ls` is the finite separating
conjunction (`Code.bigSepL`) of the cells at the locations of the list, each holding a value `f`
next to the persistent claim `ι f`. Every claim of the list is in a positive position
(`moves_cells`), so the list is withdrawn from what is known with no bridge (`withdraw_cells`,
`Theory.positive`) and is monotone from what is known to every generated knowledge
(`cells_generated`, `Theory.Generated.positive`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Formula.CellList
open NoStepIndex.Formula
open Formula.World
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation

variable (ι : Val → CallClaim)

/-- The code of a list of cells: the finite separating conjunction of the cells `l` of the world,
each holding a value `f` next to the persistent claim `ι f`. -/
def cells (ls : List Loc) : Code level :=
  Code.bigSepL (fun l => makeCell l Unit fun f _ => ι f) ls

theorem cells_nil (G : Know) : (cells ι []).pred G = iprop(emp) :=
  rfl

theorem cells_cons (G : Know) (l : Loc) (ls : List Loc) :
    (cells ι (l :: ls)).pred G =
      iprop((∃ f : Val, l ↦ f ∗ □ (∀ _ : Unit, G (ι f))) ∗ (cells ι ls).pred G) :=
  rfl

theorem cells_read (G : Know) (ls : List Loc) :
    level.eval G (cells ι ls).form = (cells ι ls).pred G :=
  (cells ι ls).read G

/-- The polarity with every claim positive and none negative. -/
def allPositive : Polarity World.Claim := ⟨fun _ => True, fun _ => False⟩

theorem moves_cells (ls : List Loc) : Moves allPositive (cells ι ls).pred :=
  Moves.bigSepL fun _ _ => Moves.exists fun _ =>
    Moves.sep (Moves.const _) (Moves.intuitionistically (Moves.forall fun _ => Moves.claim trivial))

theorem withdraw_cells (ls : List Loc) :
    (cells ι ls).pred World.known ⊢ (cells ι ls).pred World.plainKnown :=
  theory.positive (moves_cells ι ls) fun _ h => h

theorem cells_generated {G : Know} (hG : World.Generated G) (ls : List Loc) :
    (cells ι ls).pred World.known ⊢ (cells ι ls).pred G :=
  hG.positive (moves_cells ι ls) fun _ h => h

end Tests.ProgramLogic.Formula.CellList
end NoStepIndex

end
