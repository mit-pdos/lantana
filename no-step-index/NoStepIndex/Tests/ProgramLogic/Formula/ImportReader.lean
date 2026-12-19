module

public import NoStepIndex.Tests.ProgramLogic.Formula.World
public import NoStepIndex.Tests.ProgramLogic.Formula.PrivateReader
public import NoStepIndex.ProgramLogic.Formula.Import

/-! # Importing a library with a private invariant into the level above

A test of the import of a plain weakest precondition into the level above
(`Level.Above.import_plain`). The library of `Tests/ProgramLogic/Formula/PrivateReader.lean`, whose
reader returns `#42` at every interpretation that reads the native labels, as every level does
(`Level.interp_native`), used at the world of `Tests/ProgramLogic/Formula/World.lean` in two ways
(`docs/two-foundations.md` §5, "The level above"): at every generated knowledge, as the plain
weakest precondition there (`known_of_cellInv`); and once, at what is known, imported by the theory
of the calls at the level of the rank `1` above (`level1`, `theory1`), where the invariant of a cell
holds the reader next to its imported claim (`readerCellInv_alloc`, `readerCellInv_wp`). The claim
keeps its mask, the full mask, at the level above (`Level.Above.import_plain`), and the private
invariant is allocated above as below, under the bound of the level above (`cellInv_alloc_above`).
The program `let x := ref #42; let y := ref (λ _, !x); (!y) #()` returns `#42` from every state
(`main_safe`). Within one rank this import is impossible
(`Limits/ProgramLogic/NoSameRankImport.lean`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Formula.ImportReader
open NoStepIndex.Formula
open Formula.World
open Formula.PrivateReader (reader Answer body cellInv)
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-- The postcondition "the value is `#42`". -/
abbrev ok (v : Val) : WProp := iprop(⌜Answer v⌝)

/-- The claim of the reader: the call `f #()` at the full mask returns `#42`. -/
abbrev readClaim (f : Val) : CallClaim :=
  World.callClaim NSet.univ hl(v(&f) #()) fun v => Code.pure (Answer v)

theorem known_of_cellInv (l : Loc) :
    cellInv U l ⊢ World.known (readClaim (reader l)) :=
  theory.known_of_wp fun G _ => PrivateReader.read (level.interp G) l

/-! ## The level above -/

/-- The theory of the calls at `level` against the ambient call specification `J`. -/
abbrev theoryAt (J : CallSpec Base GF Exp Val) : Theory level :=
  callsTheory level J

/-- The level above: the level of the rank `1` above `level` at what is known against `J`, made
from the algebras of the rank `1`. -/
abbrev level1 (J : CallSpec Base GF Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Level nodes asks Base GF (Rank.succ (0 : Ordinal.{0})) :=
  (theoryAt J).above (algebrasAt (Rank.succ 0))

/-- The connectives are installed at the level above, over the type codes `Ty TyOps.none`. -/
instance (J : CallSpec Base GF Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Connectives (level1 J) El :=
  ⟨⟨rfl⟩⟩

theorem above (J : CallSpec Base GF Exp Val) [J.PreservesFits (Rank.succ 0)] :
    level.Above (theoryAt J).known (level1 J) :=
  (theoryAt J).above_above _ (Rank.lt_succ 0)

/-- The theory of the calls at the level above against `J`. -/
abbrev theory1 (J : CallSpec Base GF Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Theory (level1 J) :=
  callsTheory (level1 J) J

/-- The weakest precondition at what is known above, at the full mask. -/
abbrev wp1 (e : Exp) (Φ : Val → WProp) : WProp := (theory1 ∅).wp NSet.univ e Φ

/-! ## The cell of the reader -/

/-- The code of the cell of the reader: the cell `l` holds a value `f`, next to the persistent
imported claim that `f #()` returns `#42`. -/
abbrev readerCellCode (l : Loc) : Code (level1 ∅) :=
  Code.existsData fun f : Val =>
    (Code.native iprop(l ↦ f) (fits_pointsTo _ l (some f))).sep
      (Code.call (level.promoteCall World.known _ (readClaim f))).box

/-- The invariant of the cell of the reader, of the rank `1`. -/
abbrev readerCellInv (l : Loc) : WProp := (readerCellCode l).handle NSet.univ

/-- The cell `l` holding `f`, with a persistent plain weakest precondition at what is known below,
gives the invariant of the cell of the reader above (`Level.Above.import_plain`). -/
theorem readerCellInv_alloc (l : Loc) (f : Val) :
    l ↦ f ∗ □ wp NSet.univ hl(v(&f) #()) ok ⊢
      fupd (level1 ∅).bound ((level1 ∅).dec (theory1 ∅).known) NSet.univ NSet.univ
        (readerCellInv l) := by
  refine Entails.trans ?_ ((readerCellCode l).handle_alloc (theory1 ∅).known NSet.univ)
  iintro ⟨Hy, #Hf⟩
  iexists f
  isplitl [Hy]
  · iexact Hy
  imodintro
  iapply (above ∅).import_plain (theory1 ∅) (CallSpec.le_refl _) _ _ _
  iexact Hf

theorem readerCellInv_wp (l : Loc) : readerCellInv l ⊢ wp1 hl((!#l) #()) ok := by
  iintro #H
  wp_bind
  imod (readerCellCode l).handle_acc (theory1 ∅).known (NSet.subset_univ _) $$ H
    with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  iapply (above ∅).known_wp (theory1 ∅) NSet.univ _ (fun v => Code.pure (Answer v)) $$ Hv

/-- The private invariant, allocated above: the library under the bound of the level above, at
its decoder. -/
theorem cellInv_alloc_above (l : Loc) :
    body U l ⊢
      fupd (level1 ∅).bound ((level1 ∅).dec (theory1 ∅).known) NSet.univ NSet.univ
        (cellInv U l) :=
  PrivateReader.cellInv_alloc ((level1 ∅).interp (theory1 ∅).known) l

/-! ## The program -/

/-- Allocate the cell `x` holding `#42` and the cell `y` holding the reader of `x`, then call the
content of `y`. -/
def main : Exp := hl(let x := ref(#42); let y := ref(λ _, !x); (!y) #())

theorem main_wp : ⊢ wp1 main ok := by
  unfold main
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  iapply gwp_alloc
  iintro %l' Hl'
  wp_pures
  imod cellInv_alloc_above l $$ Hl with #H
  have provider : cellInv U l ⊢ wp NSet.univ hl(v(&hl_val(λ _, !#l)) #()) ok :=
    PrivateReader.read (level.interp World.known) l
  imod readerCellInv_alloc l' hl_val(λ _, !#l) $$ [Hl'] with #Hr
  · iframe Hl'
    imodintro
    iapply provider $$ H
  iapply readerCellInv_wp $$ Hr

/-- From every state no thread gets stuck, and the main thread returns `#42`. -/
theorem main_safe (σ : State) : Adequate main σ Answer :=
  pwp_adequacy_heap main_wp

end Tests.ProgramLogic.Formula.ImportReader
end NoStepIndex

end
