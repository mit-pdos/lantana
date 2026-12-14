import NoStepIndex.ProgramLogic.Formula.Invariants
import NoStepIndex.HeapLang.Basic
import NoStepIndex.Model.Heap.HeapTower

/-! # The HeapLang world of the formula examples

The formula language (`NoStepIndex/ProgramLogic/Formula/`) at one world, shared by the examples
of `NoStepIndex/Examples/ProgramLogic/Formula/` and those that build on them: the ranks `Nat`,
HeapLang, the level of the invariants of the rank `0` (`Level.inv 0`), and the base of the heap
with no further first-order ghost state. Every name of every rank is a formula, and every
contract of the examples is a code at this level.

**The program parameters.** HeapLang's state interpretation is the heap interpretation and its
forked threads have the postcondition `True`; both live in the base, so they fit at the least
rank (`heapLangProgramRank`, at any ranks and any ghost state). This is the instance that the
claims of a level ask for (`Level.atLevel`); at the rank `0` its comparison
`RankLe Rank.zero (Rank.succ 0)` is found by instance search. The package has no such instance
in `NoStepIndex/HeapLang/` (`NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean`).

**The binder codes** (`Ty`): the naturals, the values, the carrier of the rank (a proposition of
rank `0` stored natively), the unit, lists and functions; `Ty.El X t` decodes them at the
carrier `X`.

**The short names.** `Mask` and `full`: the masks below the rank `1` and the full one; `U`: the
signature, the formulas; `GF`: the ghost state, invariants whose names are formulas; `Logic`: the
propositions; `Raw`: the carrier of the rank `0`; `F`: the formulas of the rank `0`; `C`: the
claims; `Know`: the knowledges; `L`: the level; `domain`: its domain, the names below the rank
`1`; `claims`: its claims; `Global`: a global knowledge; `K`: what is known; `wp`: the weakest
precondition at what is known; `sub N`: a namespace of the rank `0` is in the domain.

**The codes of the heap.** `pt x v` codes the points-to `x ↦ v`, a native leaf (it fits at every
rank). `makeCell l t c` codes a cell `l` that holds a value `f` next to the persistent family of
the claims `c f a` over the elements `a` of the code `t` (`Encoded.cell`). These are the only
codes that mention HeapLang; every other code of the examples is built from the library.

| Statement | Here |
|---|---|
| HeapLang's program parameters fit at the least rank | `heapLangProgramRank` |
| the binder codes and their decoding | `Ty`, `Ty.El` |
| the world, its level and its claims | `Base`, `U`, `GF`, `Logic`, `F`, `C`, `L`, `claims` |
| what is known, and the weakest precondition at what is known | `K`, `wp` |
| the code of a points-to, the code of a cell | `pt`, `makeCell` | -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

universe u

/-- **HeapLang's program parameters fit at the least rank**: the state interpretation is the heap
interpretation, which lives in the base, and the postcondition of forked threads is `True`. -/
instance heapLangProgramRank {I : Type u} [Rank I] {B : Type} [UCMRA B]
    [HeapIn Loc (Option Val) B] {GF : Type u → Type u} [∀ X, UCMRA (GF X)] :
    ProgramRank I B GF State Val Rank.zero where
  fits_stateInterp σ := fits_heapInterp _ (heapOf σ)
  fits_forkPost _ := fits_true _

namespace FormulaWorld
open Formula

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapCam Loc (Option Val) × Unit

/-- The binder codes: the naturals, the values, the carrier, the unit, lists and functions. -/
inductive Ty where
  /-- The naturals. -/
  | nat
  /-- The values of HeapLang. -/
  | val
  /-- The carrier: a proposition of the rank, stored natively. -/
  | raw
  /-- The unit. -/
  | unit
  /-- The lists of the elements of a code. -/
  | list (t : Ty)
  /-- The functions between the elements of two codes. -/
  | arr (t u : Ty)

/-- The elements of a binder code at the carrier `X`. -/
def Ty.El (X : Type) : Ty → Type
  | .nat => Nat
  | .val => Val
  | .raw => X
  | .unit => Unit
  | .list t => List (Ty.El X t)
  | .arr t u => Ty.El X t → Ty.El X u

/-- The masks: the sets of names below the rank `1`. -/
abbrev Mask : Type := MaskAt (0 : Nat)

/-- The full mask: every name below the rank `1`. -/
abbrev full : Mask := MaskAt.full 0

/-- The signature: the names of every rank are formulas. -/
abbrev U : Type → Type := Form Mask Exp Val (Name → Prop) Ty Ty.El

/-- The ghost state: invariants whose names are formulas. -/
abbrev GF : Type → Type := Over U RegF

/-- The propositions. -/
abbrev Logic : Type := IProp Nat Base GF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type := Carrier Base GF 0

/-- The formulas of the rank `0`. -/
abbrev F : Type := U Raw

/-- The claims. -/
abbrev C : Type := Claim Mask Exp Val (Name → Prop) Ty Ty.El Raw

/-- The knowledges. -/
abbrev Know : Type := C → Logic

/-- The level: the invariants of the rank `0`. -/
abbrev L : Level Mask Exp Val (Name → Prop) Ty Ty.El Base GF (0 : Nat) := Level.inv 0

/-- The domain of the level: the names below the rank `1`. -/
abbrev domain : NSet (IName Nat) := L.domain

/-- The claims of the level. -/
abbrev claims := L.claims

/-- A global knowledge. -/
abbrev Global (G : Know) : Prop := L.Global G

/-- What is known. -/
abbrev K : Know := L.known

/-- The weakest precondition at what is known. -/
abbrev wp (E : Mask) (e : Exp) (Q : Val → Logic) : Logic := L.wp E e Q

/-- A namespace of the rank `0` is in the domain. -/
theorem sub (N : Name → Prop) : NSet.Subset (nspace 0 N) domain :=
  nspace_subset_cut (Rank.lt_succ 0)

/-- **The code of a points-to**: a native leaf. -/
def pt (x : Loc) (v : Val) : Encoded L (fun _ => iprop(x ↦ v)) :=
  Encoded.native _ (fits_pointsTo 0 x (some v))

/-- **The code of a cell**: the cell `l` holds a value `f`, next to the persistent family of the
claims `c f a` over the elements `a` of the code `t`. -/
def makeCell (l : Loc) (t : Ty) (c : Val → Ty.El Raw t → C) :
    Encoded L (fun G => iprop(∃ f : Val, l ↦ f ∗ □ (∀ a, G (c f a)))) :=
  Encoded.cell (L := L) .val t (fun f => iprop(l ↦ f)) (fun f => fits_pointsTo 0 l (some f)) c

end FormulaWorld
end NoStepIndex

end
