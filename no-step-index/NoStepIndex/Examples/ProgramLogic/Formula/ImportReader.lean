module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
public import NoStepIndex.ProgramLogic.Formula.Import

/-! # Importing a library with a private invariant into the level above

The library of `Examples/ProgramLogic/Formula/PrivateReader.lean`, whose reader returns `#42` at
every interpretation that reads the native labels, as every level does (`Level.interp_native`),
used at the world of `Examples/ProgramLogic/Formula/World.lean` in two ways
(`docs/two-foundations.md` §5, "The level above"): at every generated knowledge, as the plain
weakest precondition there (`known_of_cellInv`); and once, at what is known, imported by the theory
of the calls at the level of the rank `1` above (`level1`, `theory1`), where the invariant of a cell
holds the reader next to its imported claim (`readerCellInv_alloc`, `readerCellInv_wp`). The program
`let x := ref #42; let y := ref (λ _, !x); (!y) #()` returns `#42` from the empty heap
(`main_safe`). Within one rank this import is impossible
(`Examples/ProgramLogic/Formula/NoSameRankImport.lean`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.ImportReader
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
  World.callClaim full hl(v(&f) #()) fun v => Code.pure (Answer v)

theorem known_of_cellInv (l : Loc) :
    cellInv U l ⊢ World.known (readClaim (reader l)) :=
  theory.known_of_plain fun G _ => PrivateReader.read (level.interp G) l

/-! ## The level above -/

/-- The theory of the calls at `level` against the ambient call specification `J`. -/
abbrev theoryAt (J : CallSpec WProp (IName Ordinal.{0}) Exp Val) : Theory level :=
  callsTheory level masks J

/-- The level above: the level of the rank `1` above `level` at what is known against `J`, made
from the algebras of the rank `1`. -/
abbrev level1 (J : CallSpec WProp (IName Ordinal.{0}) Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Level nodes asks Base GF (Rank.succ (0 : Ordinal.{0})) :=
  (theoryAt J).above (algebrasAt (Rank.succ 0))

/-- The connectives are installed at the level above, over the type codes `Ty TyOps.none`. -/
instance (J : CallSpec WProp (IName Ordinal.{0}) Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Connectives (level1 J) El :=
  ⟨⟨rfl⟩⟩

theorem above (J : CallSpec WProp (IName Ordinal.{0}) Exp Val) [J.PreservesFits (Rank.succ 0)] :
    level.Above (theoryAt J).known (level1 J) :=
  (theoryAt J).above_above _ (Rank.lt_succ 0)

/-- The mask map of the rank `1`: a code reads as below, with the names of the rank `1`. -/
abbrev masks1 : MaskMap (Rank.succ (0 : Ordinal.{0})) Mask := masks.above (Rank.le_succ 0)

/-- The theory of the calls at the level above against `J`. -/
abbrev theory1 (J : CallSpec WProp (IName Ordinal.{0}) Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Theory (level1 J) :=
  callsTheory (level1 J) masks1 J

theorem full_above : masks1.read full = below (Rank.succ (Rank.succ (0 : Ordinal.{0}))) :=
  masks.above_read_eq (Rank.le_succ 0) rfl

/-- The weakest precondition at what is known above, at the full mask. -/
abbrev wp1 (e : Exp) (Φ : Val → WProp) : WProp :=
  pwp (level1 ∅).domain ((level1 ∅).dec (theory1 ∅).known) ∅ ⊥ (level1 ∅).domain e Φ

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
gives the invariant of the cell of the reader above (`Level.Above.import_plain_above`). -/
theorem readerCellInv_alloc (l : Loc) (f : Val) :
    l ↦ f ∗ □ wp full hl(v(&f) #()) ok ⊢
      fupd (level1 ∅).domain ((level1 ∅).dec (theory1 ∅).known) (level1 ∅).domain
        (level1 ∅).domain (readerCellInv l) := by
  refine Entails.trans ?_ ((readerCellCode l).handle_alloc (theory1 ∅).known NSet.infinite_univ)
  iintro ⟨Hy, #Hf⟩
  iexists f
  isplitl [Hy]
  · iexact Hy
  imodintro
  iapply (above ∅).import_plain_above (theory1 ∅) (CallSpec.le_refl _) _ _ _
  iexact Hf

theorem readerCellInv_wp (l : Loc) : readerCellInv l ⊢ wp1 hl((!#l) #()) ok := by
  iintro #H
  hl_bind
  imod (readerCellCode l).handle_acc (theory1 ∅).known ((level1 ∅).nspace_subset_domain _) $$ H
    with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  rw [← (theory1 ∅).wp_eq_pwp_domain full_above]
  iapply (above ∅).known_wp (theory1 ∅) full _ fun v => Code.pure (Answer v)
  iexact Hv

theorem cellInv_alloc_above (l : Loc) :
    body U l ⊢
      fupd (level1 ∅).domain ((level1 ∅).dec (theory1 ∅).known) (level1 ∅).domain
        (level1 ∅).domain (cellInv U l) :=
  (PrivateReader.cellInv_alloc (level.interp World.known) l).trans
    (((above ∅).fupdLe (theory1 ∅).known).fupd_mask ((above ∅).fupdLe (theory1 ∅).known).subset)

/-! ## The program -/

/-- Allocate the cell `x` holding `#42` and the cell `y` holding the reader of `x`, then call the
content of `y`. -/
def main : Exp := hl(let x := ref(#42); let y := ref(λ _, !x); (!y) #())

theorem main_wp : ⊢ wp1 main ok := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %l' Hl'
  hl_pures
  imod cellInv_alloc_above l $$ [Hl] with #H
  · iexact Hl
  have provider : cellInv U l ⊢ wp full hl(v(&hl_val(λ _, !#l)) #()) ok :=
    PrivateReader.read (level.interp World.known) l
  imod readerCellInv_alloc l' hl_val(λ _, !#l) $$ [Hl'] with #Hr
  · isplitl [Hl']
    · iexact Hl'
    · imodintro
      iapply provider
      iexact H
  iapply readerCellInv_wp
  iexact Hr

/-- From the empty heap no thread gets stuck, and the main thread returns `#42`. -/
theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ ∀ v, es'.head? = some (ofVal v) → Answer v :=
  pwp_adequacy_heap (S := (level1 ∅).domain) (φ := Answer) main_wp es' σ' hsteps

end Formula.ImportReader
end NoStepIndex

end
