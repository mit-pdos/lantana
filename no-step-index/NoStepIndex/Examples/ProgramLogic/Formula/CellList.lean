import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.ProgramLogic.Formula.Replacement

/-! # A list of cells: a finite separating conjunction of codes

The code of a list of cells at the HeapLang world of the formula language
(`Examples/ProgramLogic/Formula/World.lean`), and how it moves (`docs/two-foundations.md` §5,
"Positions and replacement"). The code `cells c ls` is the finite separating conjunction
(`Encoded.bigSep`, `ProgramLogic/Formula/Logic.lean`) of the cells of the world (`makeCell`) at
the locations of the list, each holding a value `f` next to the persistent claim `c f`:

* the empty list means `emp`, and a cons the cell next to the rest, by computation (`cells_nil`,
  `cells_cons`);
* the reading of the formula at a global knowledge is the meaning, a projection of the code
  (`cells_read`).

Every claim of the list is in a positive position: the code moves along the polarity with every
claim positive (`moves_cells`, by `Encoded.moves_bigSep` and the rules of the constructors of a
cell, `ProgramLogic/Formula/Replacement.lean`). So it is withdrawn from what is known with no
bridge (`withdraw_cells`, `Level.positive`): every claim of the list becomes its plain weakest
precondition at what is known. And it is monotone from what is known to every global knowledge
(`cells_global`, `Claims.Global.positive`).

| Statement | Here |
|---|---|
| the code of a list of cells | `cells` |
| its two equations, by computation | `cells_nil`, `cells_cons` |
| its reading at a global knowledge | `cells_read` |
| the polarity with every claim positive; the code moves along it | `allPositive`, `moves_cells` |
| withdrawn from what is known with no bridge | `withdraw_cells` |
| monotone from what is known to every global knowledge | `cells_global` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace CellList
open Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Val)
open HeapLangNotation

variable (c : Val → C)

/-- **The code of a list of cells**: the finite separating conjunction of the cells `l` of the
world, each holding a value `f` next to the persistent claim `c f`. -/
def cells (ls : List Loc) : Encoded level :=
  Encoded.bigSep (fun l => makeCell l Unit fun f _ => c f) ls

/-- The empty list of cells means `emp`, by computation. -/
theorem cells_nil (G : Know) : (cells c []).pred G = iprop(emp) :=
  rfl

/-- A cons means the cell next to the rest, by computation. -/
theorem cells_cons (G : Know) (l : Loc) (ls : List Loc) :
    (cells c (l :: ls)).pred G =
      iprop((∃ f : Val, l ↦ f ∗ □ (∀ _ : Unit, G (c f))) ∗ (cells c ls).pred G) :=
  rfl

/-- **The reading of a list of cells** at a global knowledge is its meaning: a projection of the
code. -/
theorem cells_read (G : Know) (hG : Global G) (ls : List Loc) :
    level.eval G (cells c ls).form = (cells c ls).pred G :=
  (cells c ls).read G hG

/-- The polarity with every claim positive and none negative. -/
def allPositive : Polarity C := ⟨fun _ => True, fun _ => False⟩

/-- **A list of cells moves along the polarity with every claim positive**: every cell does, a
native leaf next to a call leaf under the persistence modality. -/
theorem moves_cells (ls : List Loc) : Moves allPositive (cells c ls).pred :=
  Encoded.moves_bigSep fun _ _ => Encoded.moves_stated <| Encoded.moves_existsData fun _ =>
    Encoded.moves_sep (Encoded.moves_native _ _)
      (Encoded.moves_box (Encoded.moves_forallData fun _ => Encoded.moves_call trivial))

/-- **A list of cells is withdrawn from what is known with no bridge**: at what is known, it gives
itself at the plain weakest preconditions at what is known (`Level.positive`). -/
theorem withdraw_cells (ls : List Loc) :
    (cells c ls).pred known ⊢ (cells c ls).pred level.plainWp :=
  level.positive (cells c ls) (moves_cells c ls) fun _ h => h

/-- **A list of cells is monotone from what is known to every global knowledge**
(`Claims.Global.positive`). -/
theorem cells_global {G : Know} (hG : Global G) (ls : List Loc) :
    (cells c ls).pred known ⊢ (cells c ls).pred G :=
  Claims.Global.positive hG (moves_cells c ls) fun _ h => h

end CellList
end FormulaWorld
end NoStepIndex

end
