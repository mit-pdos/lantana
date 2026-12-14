import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.Examples.ProgramLogic.Formula.PrivateReader
import NoStepIndex.ProgramLogic.Formula.Import
import NoStepIndex.HeapLang.Adequacy

/-! # Importing a library with a private invariant into the level above

The library of `NoStepIndex/Examples/ProgramLogic/Formula/PrivateReader.lean` keeps the cell `x`,
which holds `#42`, in a private invariant of the rank `0`, and proves that its reader returns
`#42`, at every decoder. A client at the HeapLang world of the formula language
(`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`) uses that theorem in two ways.

* **At every global knowledge** (`known_of_cellInv`). The claim of the reader `readClaim f` (the
  call `f #()` at the full mask returns `#42`) is known at the level `L` from the private
  invariant: the library's theorem at the decoder of each global knowledge is the plain weakest
  precondition there (`Claims.known_of_plain`).
* **Once, at what is known, imported by the level above.** The level above `L1` is the level of
  the invariants of the rank `1` above `L` (`Level.invAbove`, one line; `above` says it is above
  `L`; `NoStepIndex/ProgramLogic/Formula/Import.lean`), with the same `eval`: there is no second
  evaluation function. A plain weakest precondition at what is known at `L` is a known claim of
  `L1` (`Level.Above.import_plain`): the library's theorem is used once, at the decoder of what
  is known below. The client stores a
  value `f` in the cell `y`, kept by an invariant of the rank `1` next to the imported claim of
  `f` (`savedCode`, `saved`): the cell is saved from `y ↦ f` and a persistent plain weakest
  precondition at what is known below (`save`), and its content is loaded and called at the level
  above, by the imported claim, which runs (`call_saved`, by `Level.Above.run`). The private
  invariant is allocated in the lower world and moved up (`cellInv_alloc_above`, by
  `Level.Above.subWorld`).

The program `let x := ref #42; let y := ref (λ _, !x); (!y) #()` runs at what is known at the
level above and returns `#42` (`main_wp`); from the empty heap no thread gets stuck and the main
thread returns `#42` (`main_result`). The answer comes from the privately protected cell.

**Comparison with `NoStepIndex/Examples/ProgramLogic/Knowledge/TwoLevels.lean`.** There the
level above imports *known claims* of the level below (`Claims.known_le_known`), and a task of the
level below runs above with no licence. Here a *plain weakest precondition* of the world at what
is known below is imported (`Claims.known_of_subworld`): a closed result of the lower world,
proved with no claim of the lower level, and specialized at its final decoder. Within one rank
this import is impossible (`NoStepIndex/Examples/ProgramLogic/Formula/NoSameRankImport.lean`), and
the plain weakest precondition at what is known is not a known claim of the same level in general
(`NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnown.lean`); one rank up, it is.

| Statement | Here |
|---|---|
| the claim of the reader; known at every global knowledge | `readClaim`, `known_of_cellInv` |
| the level above, its claims, what is known there | `L1`, `above`, `C1`, `K1` |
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

/-- The postcondition "the value is `#42`". -/
abbrev ok (v : Val) : Logic := iprop(⌜answer v⌝)

/-- **The claim of the reader**: the call `f #()` at the full mask returns `#42`. -/
abbrev readClaim (f : Val) : C :=
  Encoded.claim (L := L) full hl(v(&f) #()) fun v => Encoded.fact (answer v)

/-- **The reader is known at the level `L`** from the private invariant: the library's theorem at
the decoder of every global knowledge (`Claims.known_of_plain`). -/
theorem known_of_cellInv (x : Loc) : cellInv U x ⊢ K (readClaim (reader x)) :=
  claims.known_of_plain fun G _ => PrivateReader.read (L.interp G) x

/-! ## The level above -/

/-- **The level above**: the invariants of the rank `1` above `L`. -/
abbrev L1 : Level Mask Exp Val (Name → Prop) Ty Ty.El Base GF (1 : Nat) :=
  L.invAbove 1 Nat.zero_lt_one

/-- The level `L1` is above `L`. -/
theorem above : L.Above L1 := L.invAbove_above 1 Nat.zero_lt_one

/-- The claims of the rank `1`. -/
abbrev C1 : Type := Claim Mask Exp Val (Name → Prop) Ty Ty.El (Carrier Base GF 1)

/-- What is known at the level above. -/
abbrev K1 : C1 → Logic := L1.known

/-- The full mask is read above as the domain above. -/
theorem full_above : L1.mask full = L1.domain := L.invAbove_mask_eq 1 Nat.zero_lt_one rfl

/-- The weakest precondition at what is known above, at the full mask. -/
abbrev wp1 (e : Exp) (Q : Val → Logic) : Logic := pwp L1.domain (L1.claims.dec K1) ∅ ⊥ L1.domain e Q

/-- At the full mask, the weakest precondition at what is known above is `wp1`. -/
theorem wp_full_above (e : Exp) (Q : Val → Logic) : L1.wp full e Q = wp1 e Q := by
  show pwp L1.domain (L1.claims.dec K1) ∅ ⊥ (L1.mask full) e Q = _
  rw [full_above]

/-- The names of the rank `1` are in the domain above. -/
theorem sub1 : NSet.Subset (nspace 1 NSet.univ) L1.domain := nspace_subset_cut (Rank.lt_succ 1)

/-! ## The saved cell -/

/-- **The code of the saved cell**: the cell `y` holds a value `f`, next to the persistent
imported claim that `f #()` returns `#42`. -/
def savedCode (y : Loc) :
    Encoded L1 (fun G => iprop(∃ f : Val, y ↦ f ∗ □ (∀ _ : Unit, G (L.promote 1 (readClaim f))))) :=
  Encoded.cell (L := L1) .val .unit (fun f => iprop(y ↦ f)) (fun f => fits_pointsTo 1 y (some f))
    (fun f _ => L.promote 1 (readClaim f))

/-- The invariant of the saved cell, of the rank `1`. -/
abbrev saved (y : Loc) : Logic := (savedCode y).handle NSet.univ

/-- **Save a value**: the cell `y` holding `f`, with a persistent plain weakest precondition at
what is known below that `f #()` returns `#42`, gives the invariant of the saved cell, at what is
known above. The weakest precondition is imported (`Level.Above.import_plain`). -/
theorem save (y : Loc) (f : Val) :
    y ↦ f ∗ □ L.wp full hl(v(&f) #()) ok ⊢ fupd L1.domain (L1.claims.dec K1) L1.domain L1.domain
      (saved y) := by
  refine Entails.trans ?_ ((savedCode y).inv_alloc L1.global_known NSet.infinite_univ)
  iintro ⟨Hy, #Hf⟩
  iexists f
  isplitl [Hy]
  · iexact Hy
  imodintro
  iintro %m
  have link : L.wp full hl(v(&f) #()) ok ⊢ K1 (L.promote 1 (readClaim f)) :=
    above.import_plain (readClaim f)
  iapply link
  iexact Hf

/-- **Load and call the saved value**, at what is known above: open the saved cell, load, close,
and run the imported claim of the value (`Level.Above.run`). -/
theorem call_saved (y : Loc) : saved y ⊢ wp1 hl((!#y) #()) ok := by
  iintro #H
  hl_bind
  imod (savedCode y).inv_acc L1.global_known sub1 $$ H with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  have exec : K1 (L.promote 1 (readClaim v)) ⊢ wp1 hl(v(&v) #()) ok :=
    wp_full_above _ _ ▸ above.run (readClaim v)
  iapply exec
  iapply Hv $$ %()

/-- **Allocate the private invariant in the lower world**, at the decoder of what is known below,
and move the update up (`Level.Above.subWorld`). -/
theorem cellInv_alloc_above (x : Loc) :
    body U x ⊢ fupd L1.domain (L1.claims.dec K1) L1.domain L1.domain (cellInv U x) :=
  (PrivateReader.cellInv_alloc (L.interp K) x).trans
    ((above.subWorld K1).fupd_mask (above.subWorld K1).subset)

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
  have provider : cellInv U x ⊢ L.wp full hl(v(&hl_val(λ _, !#x)) #()) ok :=
    PrivateReader.read (L.interp K) x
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
  pwp_adequacy_heap (S := L1.domain) (d := L1.claims.dec K1) (φ := answer) main_wp es σ hsteps

end ImportReader
end FormulaWorld
end NoStepIndex

end
