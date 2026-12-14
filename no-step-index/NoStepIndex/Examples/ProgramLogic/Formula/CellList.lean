import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.ProgramLogic.Formula.Replacement

/-! # A list of cells: a structurally recursive code

A code defined by recursion on a list, at the HeapLang world of the formula language
(`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`). A cell `l` of the claims `c` holds a
value `f` next to the persistent claim `c f` about it (`cell`, a code made from the library, as
`makeCell`); the code of a list of cells (`cells c ls`) is the empty resource for the empty list,
and a cell next to the rest for a cons. One definition gives the formula, the meaning and the
correspondence between them (`NoStepIndex/ProgramLogic/Formula/Code.lean`):

* the two equations of the meaning hold by computation (`cells_nil`, `cells_cons`): the empty
  list means `emp`, and a cons the cell next to the rest;
* the reading of the formula at a global knowledge is the meaning, a projection of the code
  (`cells_read`).

Every claim of the list is in a positive position: the code moves along the polarity with every
claim positive (`moves_cells`, by induction on the list, from the rules of
`NoStepIndex/ProgramLogic/Formula/Replacement.lean`). So it is withdrawn from what is known with
no bridge (`withdraw_cells`, `Level.positive`): every claim of the list becomes its plain weakest
precondition at what is known. And it is monotone from what is known to every global knowledge
(`cells_global`, `Claims.Global.positive`).

| Statement | Here |
|---|---|
| a cell of the claims `c`, the code of a list of cells | `cell`, `cells` |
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

/-- **A cell of the claims `c`**: the cell `l` holds a value `f`, next to the persistent claim
`c f`. -/
def cell (l : Loc) : Encoded level :=
  Encoded.existsData fun f : Val => (pt l f).sep (Encoded.call (c f)).box

/-- **The code of a list of cells**, by recursion on the list: the empty resource, or a cell next
to the rest. -/
def cells : List Loc → Encoded level
  | [] => Encoded.native iprop(emp) (fits_emp 0)
  | l :: ls => (cell c l).sep (cells ls)

/-- The empty list of cells means `emp`, by computation. -/
theorem cells_nil (G : Know) : (cells c []).pred G = iprop(emp) :=
  rfl

/-- A cons means the cell next to the rest, by computation. -/
theorem cells_cons (G : Know) (l : Loc) (ls : List Loc) :
    (cells c (l :: ls)).pred G = iprop((∃ f : Val, l ↦ f ∗ □ G (c f)) ∗ (cells c ls).pred G) :=
  rfl

/-- **The reading of a list of cells** at a global knowledge is its meaning: a projection of the
code. -/
theorem cells_read (G : Know) (hG : Global G) (ls : List Loc) :
    level.eval G (cells c ls).form = (cells c ls).pred G :=
  (cells c ls).read G hG

/-- The polarity with every claim positive and none negative. -/
def allPositive : Polarity C := ⟨fun _ => True, fun _ => False⟩

/-- **A list of cells moves along the polarity with every claim positive**, by induction on the
list: a native leaf, and a cell next to the rest. -/
theorem moves_cells (ls : List Loc) : Moves allPositive (cells c ls).pred := by
  induction ls with
  | nil => exact Encoded.moves_native _ _
  | cons l ls ih =>
    exact Encoded.moves_sep (Encoded.moves_existsData fun _ =>
      Encoded.moves_sep (Encoded.moves_native _ _) (Encoded.moves_box (Encoded.moves_call trivial)))
      ih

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
