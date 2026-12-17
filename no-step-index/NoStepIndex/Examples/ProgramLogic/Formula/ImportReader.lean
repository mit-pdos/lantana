import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
import NoStepIndex.ProgramLogic.Formula.Import

/-! # Importing a library with a private invariant into the level above

The library of `Examples/ProgramLogic/Formula/PrivateReader.lean`, whose reader returns `#42` at
every interpretation that reads the native labels, as every level does (`Level.interp_native`),
used at the world of `Examples/ProgramLogic/Formula/World.lean` in two ways
(`docs/two-foundations.md` §5, "The level above"): at every global knowledge, as the plain weakest
precondition there (`known_of_cellInv`); and once, at what is known, imported by the theory of the
calls at the level of the rank `1` above (`level1`, `theory1`), where a cell saves a value next to
its imported claim (`save`, `call_saved`). The program
`let x := ref #42; let y := ref (λ _, !x); (!y) #()` returns `#42` from the empty heap
(`main_result`). Within one rank this import is impossible
(`Examples/ProgramLogic/Formula/NoSameRankImport.lean`). -/

noncomputable section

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
abbrev ok (v : Val) : Logic := iprop(⌜Answer v⌝)

/-- The claim of the reader: the call `f #()` at the full mask returns `#42`. -/
abbrev readClaim (f : Val) : C :=
  Encoded.claim (L := level) full hl(v(&f) #()) fun v => Encoded.fact (Answer v)

theorem known_of_cellInv (x : Loc) :
    cellInv U x ⊢ World.known (Claim.inject (readClaim (reader x))) :=
  theory.known_of_plain masks ∅ fun G _ => PrivateReader.read (level.interp G) x

/-! ## The level above -/

/-- The theory of the calls at `level` against the ambient call specification `J`. -/
abbrev theoryAt (J : CallSpec Logic (IName Ordinal.{0}) Exp Val) : Theory level :=
  callsTheory level masks J

/-- The level above: the level of the rank `1` above `level` at what is known against `J`, made
from the algebras of the rank `1`. -/
abbrev level1 (J : CallSpec Logic (IName Ordinal.{0}) Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Level sig asks Base GF (Rank.succ (0 : Ordinal.{0})) :=
  level.above (theoryAt J).known (theoryAt J).fits_known (algebrasAt (Rank.succ 0))

/-- The connectives are installed at the level above, over the binder codes `Ty TyOps.none`. -/
instance instConnectivesLevel1 (J : CallSpec Logic (IName Ordinal.{0}) Exp Val)
    [J.PreservesFits (Rank.succ 0)] : Connectives (level1 J) El :=
  { instFragmentInLogic with installed := ⟨rfl⟩ }

theorem above (J : CallSpec Logic (IName Ordinal.{0}) Exp Val) [J.PreservesFits (Rank.succ 0)] :
    level.Above (theoryAt J).known (level1 J) :=
  level.above_above _ _ _ (Rank.lt_succ 0)

/-- The mask map of the rank `1`: a code reads as below, with the names of the rank `1`. -/
abbrev masks1 : MaskMap (Rank.succ (0 : Ordinal.{0})) Mask := masks.above (Rank.lt_succ 0)

/-- The theory of the calls at the level above against `J`. -/
abbrev theory1 (J : CallSpec Logic (IName Ordinal.{0}) Exp Val) [J.PreservesFits (Rank.succ 0)] :
    Theory (level1 J) :=
  callsTheory (level1 J) masks1 J

/-- What is known at the level above. -/
abbrev known1 : Claim sig asks (Carrier Base GF (Rank.succ (0 : Ordinal.{0}))) → Logic :=
  (theory1 ∅).known

theorem full_above : masks1.read full = below (Rank.succ (Rank.succ (0 : Ordinal.{0}))) :=
  masks.above_read_eq (Rank.lt_succ 0) rfl

/-- The weakest precondition at what is known above, at the full mask. -/
abbrev wp1 (e : Exp) (Q : Val → Logic) : Logic :=
  pwp (level1 ∅).domain ((level1 ∅).dec known1) ∅ ⊥ (level1 ∅).domain e Q

theorem wp_full_above (e : Exp) (Q : Val → Logic) : (theory1 ∅).wp masks1 ∅ full e Q = wp1 e Q := by
  rw [Theory.wp_eq, full_above]

theorem sub1 : NSet.Subset (nspace (Rank.succ (0 : Ordinal.{0})) NSet.univ) (level1 ∅).domain :=
  nspace_subset_below (Rank.lt_succ _)

/-! ## The saved cell -/

/-- The code of the saved cell: the cell `y` holds a value `f`, next to the persistent imported
claim that `f #()` returns `#42`. The meaning is stated. -/
abbrev savedCode (y : Loc) : Encoded (level1 ∅) :=
  (Encoded.existsData fun f : Val =>
    (Encoded.native iprop(y ↦ f) (fits_pointsTo _ y (some f))).sep
      (Encoded.call (level.promoteCall World.known _ (readClaim f))).box).stated
    fun G => iprop(∃ f : Val, y ↦ f ∗
      □ G (Claim.inject (level.promoteCall World.known _ (readClaim f))))

/-- The invariant of the saved cell, of the rank `1`. -/
abbrev saved (y : Loc) : Logic := (savedCode y).handle NSet.univ

/-- Save a value: the cell `y` holding `f`, with a persistent plain weakest precondition at what
is known below, gives the invariant of the saved cell above (`Level.Above.import_plain`). -/
theorem save (y : Loc) (f : Val) :
    y ↦ f ∗ □ wp full hl(v(&f) #()) ok ⊢
      fupd (level1 ∅).domain ((level1 ∅).dec known1) (level1 ∅).domain (level1 ∅).domain
        (saved y) := by
  refine Entails.trans ?_ ((savedCode y).handle_alloc known1 NSet.infinite_univ)
  iintro ⟨Hy, #Hf⟩
  iexists f
  isplitl [Hy]
  · iexact Hy
  imodintro
  have link : wp full hl(v(&f) #()) ok ⊢
      known1 (Claim.inject (level.promoteCall World.known _ (readClaim f))) :=
    (above ∅).import_plain (theory1 ∅) (masks.le_above _) (CallSpec.le_refl _) (readClaim f)
  iapply link
  iexact Hf

theorem call_saved (y : Loc) : saved y ⊢ wp1 hl((!#y) #()) ok := by
  iintro #H
  hl_bind
  imod (savedCode y).handle_acc known1 sub1 $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  have exec : known1 (Claim.inject (level.promoteCall World.known _ (readClaim v))) ⊢
      wp1 hl(v(&v) #()) ok :=
    wp_full_above _ _ ▸ (above ∅).run (theory1 ∅) masks1 ∅ (readClaim v)
  iapply exec
  iexact Hv

theorem cellInv_alloc_above (x : Loc) :
    body U x ⊢
      fupd (level1 ∅).domain ((level1 ∅).dec known1) (level1 ∅).domain (level1 ∅).domain
        (cellInv U x) :=
  (PrivateReader.cellInv_alloc (level.interp World.known) x).trans
    (((above ∅).subWorld known1).fupd_mask ((above ∅).subWorld known1).subset)

/-! ## The program -/

/-- Allocate the cell `x` holding `#42` and the cell `y` holding the reader of `x`, then call the
content of `y`. -/
def main : Exp := hl(let x := ref(#42); let y := ref(λ _, !x); (!y) #())

theorem main_wp : ⊢ wp1 main ok := by
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %y Hy
  hl_pures
  imod cellInv_alloc_above x $$ [Hx] with #H
  · iexact Hx
  have provider : cellInv U x ⊢ wp full hl(v(&hl_val(λ _, !#x)) #()) ok :=
    PrivateReader.read (level.interp World.known) x
  imod save y hl_val(λ _, !#x) $$ [Hy] with #Hsaved
  · isplitl [Hy]
    · iexact Hy
    · imodintro
      iapply provider
      iexact H
  iapply call_saved
  iexact Hsaved

/-- From the empty heap no thread gets stuck, and the main thread returns `#42`. -/
theorem main_result (es : List Exp) (σ : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ t ∈ es, NotStuck (t, σ)) ∧ ∀ v, es.head? = some (ofVal v) → Answer v :=
  pwp_adequacy_heap (S := (level1 ∅).domain) (φ := Answer) main_wp es σ hsteps

end Formula.ImportReader
end NoStepIndex

end
