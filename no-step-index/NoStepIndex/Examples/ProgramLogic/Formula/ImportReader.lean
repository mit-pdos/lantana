import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
import NoStepIndex.ProgramLogic.Formula.Import
import NoStepIndex.HeapLang.Adequacy

/-! # Importing a library with a private invariant into the level above

The library of `NoStepIndex/Examples/ProgramLogic/Formula/PrivateReader.lean` keeps the cell `x`,
which holds `#42`, in a private invariant of the least rank, and proves that its reader returns
`#42`, at every decoder. It is stated at any ranks; a client at the HeapLang world of the formula
language (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`) takes it at the ordinals, where
its private invariant is of the rank `0`, and uses that theorem in two ways.

* **At every global knowledge** (`known_of_cellInv`). The claim of the reader `readClaim f` (the
  call `f #()` at the full mask returns `#42`) is known at the level of the world (`level`) from
  the private invariant: the library's theorem at the decoder of each global knowledge is the
  plain weakest precondition there (`Claims.known_of_plain`).
* **Once, at what is known, imported by the level above.** The level above (`level1`) is the level
  of the rank `1` above `level`, made from the algebras of the same two fragments there
  (`algebras1`; `Level.above`, one line; `above` says it is above `level`;
  `NoStepIndex/ProgramLogic/Formula/Import.lean`), with the same `eval`: there is no second
  evaluation function, and the handles and the connectives are installed there too
  (`instHandlesLevel1`, `instConnectivesLevel1`). A plain weakest precondition at what is known
  at `level` is a known claim of `level1` (`Level.Above.import_plain`): the library's theorem is
  used once, at the decoder of what is known below. The client stores a value `f` in the cell
  `y`, kept by an invariant of the rank `1` next to the imported claim of `f` (`savedCode`,
  `saved`): the cell is saved from `y ↦ f` and a persistent plain weakest precondition at what is
  known below (`save`), and its content is loaded and called at the level above, by the imported
  claim, which runs (`call_saved`, by `Level.Above.run`). The private invariant is allocated in
  the lower world and moved up (`cellInv_alloc_above`, by `Level.Above.subWorld`).

The program `let x := ref #42; let y := ref (λ _, !x); (!y) #()` runs at what is known at the
level above and returns `#42` (`main_wp`); from the empty heap no thread gets stuck and the main
thread returns `#42` (`main_result`). The answer comes from the privately protected cell.

**Comparison with `NoStepIndex/Examples/ProgramLogic/Knowledge/TwoLevels.lean`.** There the
level above imports *known claims* of the level below (`Claims.known_le_known`), and a task of the
level below runs above with no licence. Here a *plain weakest precondition* of the world at what
is known below is imported (`Claims.known_of_subWorld`): a closed result of the lower world,
proved with no claim of the lower level, and specialized at its final decoder. Within one rank
this import is impossible (`NoStepIndex/Examples/ProgramLogic/Formula/NoSameRankImport.lean`), and
the plain weakest precondition at what is known is not a known claim of the same level in general
(`NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnown.lean`); one rank up, it is.

| Statement | Here |
|---|---|
| the claim of the reader; known at every global knowledge | `readClaim`, `known_of_cellInv` |
| the algebras of the rank `1`, the level above | `algebras1`, `level1`, `above` |
| the fragments installed at the level above | `instHandlesLevel1`, `instConnectivesLevel1` |
| its claims, what is known there | `C1`, `known1` |
| the full mask above is the domain above; the weakest precondition there | `full_above`, `wp1` |
| the saved cell: its code and its invariant | `savedCode`, `saved` |
| save a value with a plain weakest precondition below | `save` |
| load and call the saved value | `call_saved` |
| allocate the private invariant, moved up | `cellInv_alloc_above` |
| **the program returns `#42`, from the empty heap** | `main_wp`, `main_result` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace ImportReader
open Formula PrivateReader
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-- The postcondition "the value is `#42`". -/
abbrev ok (v : Val) : Logic := iprop(⌜answer v⌝)

/-- **The claim of the reader**: the call `f #()` at the full mask returns `#42`. -/
abbrev readClaim (f : Val) : C :=
  Encoded.claim (L := level) full hl(v(&f) #()) fun v => Encoded.fact (answer v)

/-- **The reader is known at the level of the world** from the private invariant: the library's
theorem at the decoder of every global knowledge (`Claims.known_of_plain`). -/
theorem known_of_cellInv (x : Loc) : cellInv U x ⊢ known (readClaim (reader x)) :=
  claims.known_of_plain fun G _ => PrivateReader.read (level.interp G) x

/-! ## The level above -/

/-- The algebras of the rank `1`: the handles and the connectives. -/
def algebras1 :
    (i : Bool) → Algebra Mask Exp Val sig Base GF (Rank.succ (0 : Ordinal.{0})) (sig.part i)
  | false => handlesAlgebra
  | true => logicAlgebra El

/-- **The level above**: the level of the rank `1` above `level`, made from `algebras1`. -/
abbrev level1 : Level Mask Exp Val sig Base GF (Rank.succ (0 : Ordinal.{0})) :=
  level.above algebras1 (Rank.lt_succ 0)

/-- The handles are installed at the level above. -/
instance instHandlesLevel1 : Handles level1 := { instFragmentInHandles with installed := ⟨rfl⟩ }

/-- The connectives are installed at the level above, over the binder codes `Ty TyOps.none`. -/
instance instConnectivesLevel1 : Connectives level1 El :=
  { instFragmentInLogic with installed := ⟨rfl⟩ }

/-- The level `level1` is above `level`. -/
theorem above : level.Above level1 := level.above_above _ _

/-- The claims of the rank `1`. -/
abbrev C1 : Type 1 := Claim Mask Exp Val sig (Carrier Base GF (Rank.succ (0 : Ordinal.{0})))

/-- What is known at the level above. -/
abbrev known1 : C1 → Logic := level1.known

/-- The full mask is read above as the domain above. -/
theorem full_above : level1.mask full = level1.domain :=
  level.above_mask_eq algebras1 (Rank.lt_succ 0) rfl

/-- The weakest precondition at what is known above, at the full mask. -/
abbrev wp1 (e : Exp) (Q : Val → Logic) : Logic :=
  pwp level1.domain (level1.claims.dec known1) ∅ ⊥ level1.domain e Q

/-- At the full mask, the weakest precondition at what is known above is `wp1`. -/
theorem wp_full_above (e : Exp) (Q : Val → Logic) : level1.wp full e Q = wp1 e Q := by
  show pwp level1.domain (level1.claims.dec known1) ∅ ⊥ (level1.mask full) e Q = _
  rw [full_above]

/-- The names of the rank `1` are in the domain above. -/
theorem sub1 : NSet.Subset (nspace (Rank.succ (0 : Ordinal.{0})) NSet.univ) level1.domain :=
  nspace_subset_below (Rank.lt_succ _)

/-! ## The saved cell -/

/-- **The code of the saved cell**: the cell `y` holds a value `f`, next to the persistent
imported claim that `f #()` returns `#42`. The meaning is stated. -/
abbrev savedCode (y : Loc) : Encoded level1 :=
  (Encoded.existsData fun f : Val =>
    (Encoded.native iprop(y ↦ f) (fits_pointsTo _ y (some f))).sep
      (Encoded.call (level.promote _ (readClaim f))).box).stated
    fun G => iprop(∃ f : Val, y ↦ f ∗ □ G (level.promote _ (readClaim f)))

/-- The invariant of the saved cell, of the rank `1`. -/
abbrev saved (y : Loc) : Logic := (savedCode y).handle NSet.univ

/-- **Save a value**: the cell `y` holding `f`, with a persistent plain weakest precondition at
what is known below that `f #()` returns `#42`, gives the invariant of the saved cell, at what is
known above. The weakest precondition is imported (`Level.Above.import_plain`). -/
theorem save (y : Loc) (f : Val) :
    y ↦ f ∗ □ level.wp full hl(v(&f) #()) ok ⊢
      fupd level1.domain (level1.claims.dec known1) level1.domain level1.domain (saved y) := by
  refine Entails.trans ?_ ((savedCode y).inv_alloc level1.global_known NSet.infinite_univ)
  iintro ⟨Hy, #Hf⟩
  iexists f
  isplitl [Hy]
  · iexact Hy
  imodintro
  have link : level.wp full hl(v(&f) #()) ok ⊢ known1 (level.promote _ (readClaim f)) :=
    above.import_plain (readClaim f)
  iapply link
  iexact Hf

/-- **Load and call the saved value**, at what is known above: open the saved cell, load, close,
and run the imported claim of the value (`Level.Above.run`). -/
theorem call_saved (y : Loc) : saved y ⊢ wp1 hl((!#y) #()) ok := by
  iintro #H
  hl_bind
  imod (savedCode y).inv_acc level1.global_known sub1 $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  have exec : known1 (level.promote _ (readClaim v)) ⊢ wp1 hl(v(&v) #()) ok :=
    wp_full_above _ _ ▸ above.run (readClaim v)
  iapply exec
  iexact Hv

/-- **Allocate the private invariant in the lower world**, at the decoder of what is known below,
and move the update up (`Level.Above.subWorld`). -/
theorem cellInv_alloc_above (x : Loc) :
    body U x ⊢
      fupd level1.domain (level1.claims.dec known1) level1.domain level1.domain (cellInv U x) :=
  (PrivateReader.cellInv_alloc (level.interp known) x).trans
    ((above.subWorld known1).fupd_mask (above.subWorld known1).subset)

/-! ## The program -/

/-- Allocate the cell `x` holding `#42` and the cell `y` holding the reader of `x`, then call the
content of `y`. -/
def main : Exp := hl(let x := ref(#42); let y := ref(λ _, !x); (!y) #())

/-- **The program returns `#42`**, as a weakest precondition at what is known above: the private
invariant is allocated below and moved up; the library's theorem at what is known below is saved
with the reader; the saved reader is loaded and called. -/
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
  have provider : cellInv U x ⊢ level.wp full hl(v(&hl_val(λ _, !#x)) #()) ok :=
    PrivateReader.read (level.interp known) x
  imod save y hl_val(λ _, !#x) $$ [Hy] with #Hsaved
  · isplitl [Hy]
    · iexact Hy
    · imodintro
      iapply provider
      iexact H
  iapply call_saved
  iexact Hsaved

/-- **From the empty heap, no thread gets stuck, and the main thread returns `#42`.** -/
theorem main_result (es : List Exp) (σ : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ t ∈ es, NotStuck (t, σ)) ∧ ∀ v, es.head? = some (ofVal v) → answer v :=
  pwp_adequacy_heap (S := level1.domain) (d := level1.claims.dec known1) (φ := answer) main_wp
    es σ hsteps

end ImportReader
end FormulaWorld
end NoStepIndex

end
