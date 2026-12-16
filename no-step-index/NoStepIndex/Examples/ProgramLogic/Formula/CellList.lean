import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.ProgramLogic.Formula.Replacement

/-! # A list of cells: a finite separating conjunction of codes

The code of a list of cells at the world of `Examples/ProgramLogic/Formula/World.lean`, and how it
moves (`docs/two-foundations.md` §5, "Positions and replacement"). `cells c ls` is the finite
separating conjunction (`Encoded.bigSep`) of the cells at the locations of the list, each holding
a value `f` next to the persistent claim `c f`. Every claim of the list is in a positive position
(`moves_cells`), so the list is withdrawn from what is known with no bridge (`withdraw_cells`,
`Theory.positive`) and is monotone from what is known to every global knowledge (`cells_global`,
`Theory.Global.positive`). -/

noncomputable section

namespace NoStepIndex
namespace Formula.CellList
open Formula.World
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation

variable (c : Val → C)

/-- The code of a list of cells: the finite separating conjunction of the cells `l` of the world,
each holding a value `f` next to the persistent claim `c f`. -/
def cells (ls : List Loc) : Encoded level :=
  Encoded.bigSep (fun l => makeCell l Unit fun f _ => c f) ls

theorem cells_nil (G : Know) : (cells c []).pred G = iprop(emp) :=
  rfl

theorem cells_cons (G : Know) (l : Loc) (ls : List Loc) :
    (cells c (l :: ls)).pred G =
      iprop((∃ f : Val, l ↦ f ∗ □ (∀ _ : Unit, G (Claim.inject (c f)))) ∗ (cells c ls).pred G) :=
  rfl

theorem cells_read (G : Know) (ls : List Loc) :
    level.eval G (cells c ls).form = (cells c ls).pred G :=
  (cells c ls).read G

/-- The polarity with every claim positive and none negative. -/
def allPositive : Polarity Key := ⟨fun _ => True, fun _ => False⟩

theorem moves_cells (ls : List Loc) : Moves allPositive (cells c ls).pred :=
  Moves.bigSepL fun _ _ => Moves.exists fun _ =>
    Moves.sep (Moves.const _) (Moves.intuitionistically (Moves.forall fun _ => Moves.claim trivial))

theorem withdraw_cells (ls : List Loc) :
    (cells c ls).pred World.known ⊢ (cells c ls).pred (theory.plainKnown (Expr := Exp) masks ∅) :=
  theory.positive masks ∅ (moves_cells c ls) fun _ h => h

theorem cells_global {G : Know} (hG : Global G) (ls : List Loc) :
    (cells c ls).pred World.known ⊢ (cells c ls).pred G :=
  hG.positive (moves_cells c ls) fun _ h => h

end Formula.CellList
end NoStepIndex

end
