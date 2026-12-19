module

public import NoStepIndex.ProgramLogic.WeakestPre.Fits
public import NoStepIndex.Lib.Heap.Heap
public import Iris.HeapLang.Instances

/-! # HeapLang: the state interpretation and the notation

HeapLang's heap is a finite map from locations to `Option Val` (`none` for a freed location), of
Iris-Lean's type `HeapF (Option Val)`. A base has HeapLang's heap when it has the heap of these
locations, values and finite maps (`HeapLangIn B`, which abbreviates
`HeapIn Loc (Option Val) HeapF B`, `Lib/Heap/Heap.lean`). The program parameters
`heapLangProgramG` take the heap interpretation of the state's heap, `heapInterp σ.heap`, as the
state interpretation and `True` as the postcondition of forked threads. Both live in the base, so
they fit at the least rank (`heapLangProgramRank`), the instance that the rank of a weakest
precondition asks for (`ProgramRank`, `ProgramLogic/WeakestPre/Fits.lean`). The notation of the
points-to assertions `pointsTo l dq (some v)`, Iris's, is scoped in `NoStepIndex.HeapLangNotation`:
`l ↦{dq} v` at a fraction `dq : DFrac`, `l ↦ v` at the whole fraction `DFrac.own 1`, `l ↦□ v` at
the discarded fraction `DFrac.discard`, which is persistent, and `l ↦# n` for a literal. The
namespace also exports the names of HeapLang's operators and unit literal that Iris-Lean's printing
of HeapLang reads. The pure step of a β-redex is `purePrimStep_beta`. -/

@[expose] public section

namespace NoStepIndex
open Iris
open Iris.ProgramLogic Language.Notation
open Iris.HeapLang (Loc Exp Val State Binder HeapF)

/-! ## The state interpretation -/

/-- The base `B` has HeapLang's heap: the heap of the locations `Loc`, the values `Option Val` and
the finite maps `HeapF` of Iris-Lean's HeapLang (Iris-Lean's `HeapLangGS`, a class of the ghost names
of HeapLang's resources). -/
abbrev HeapLangIn (B : Type) [UCMRA B] : Type := HeapIn Loc (Option Val) HeapF B

section programG

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [HeapLangIn B]

/-- HeapLang's program parameters: the state interpretation is the heap interpretation of the
state's heap, and forked threads have the postcondition `True`. -/
noncomputable instance heapLangProgramG : ProgramG B GF State Val where
  stateInterp σ := heapInterp (H := HeapF) σ.heap
  forkPost _ := iprop(True)

theorem stateInterp_eq (σ : State) :
    stateInterp (B := B) (GF := GF) σ = heapInterp (H := HeapF) σ.heap := rfl

/-- HeapLang's program parameters fit at the least rank, at any ghost state. -/
instance heapLangProgramRank : ProgramRank B GF State Val Rank.zero where
  fits_stateInterp σ := fits_heapInterp (H := HeapF) _ σ.heap
  fits_forkPost _ := fits_true _

end programG

/-! ## The β-step -/

/-- The pure step of a β-redex: a recursive function applied to a value steps to its body, with
the function and the value substituted. -/
theorem purePrimStep_beta {f x : Binder} {e : Exp} {v : Val} :
    hl(v(rec &f &x := &e) &v) -ᵖ-> (e.subst f (.rec_ f x e)).subst x v :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-! ### Points-to notation and the names of the printing: `NoStepIndex.HeapLangNotation` -/

namespace HeapLangNotation

/-- `l ↦{dq} v`: the fraction `dq` of the location `l`, which holds the value `v`. -/
scoped notation:50 l:50 " ↦{" dq "} " v:50 => pointsTo l dq (some v)
/-- `l ↦ v`: the location `l` holds the value `v`, at the whole fraction. -/
scoped notation:50 l:50 " ↦ " v:50 => pointsTo l (DFrac.own 1) (some v)
/-- `l ↦□ v`: the location `l` holds the value `v` for ever, at the discarded fraction; it is
persistent. -/
scoped notation:50 l:50 " ↦□ " v:50 => pointsTo l DFrac.discard (some v)
/-- `l ↦# n`: the location `l` holds the literal `n` (an integer, a boolean, a location, …), at
the whole fraction. -/
scoped notation:50 l:50 " ↦# " n:50 => pointsTo l (DFrac.own 1) (some (HeapLang.Val.lit n))

/-! Iris-Lean's printing of HeapLang (`Iris/HeapLang/Notation.lean`) matches the operators and the
unit literal by their short names, `BinOp.plus` and `BaseLit.unit`, which the printer writes only
where they resolve. Exported here, they resolve in every file that opens the namespace, and
`n + #1`, `~b`, `#()` and `injl(#())` print in the notation, as in Iris-Lean's own files. -/

export Iris.HeapLang (BinOp.plus BinOp.offset BinOp.minus BinOp.mult BinOp.tdiv BinOp.tmod
  BinOp.and BinOp.or BinOp.xor BinOp.shiftl BinOp.shiftr BinOp.le BinOp.lt BinOp.eq
  UnOp.neg UnOp.minus BaseLit.unit)

end HeapLangNotation

end NoStepIndex

end
