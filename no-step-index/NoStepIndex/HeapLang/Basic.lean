module

public import NoStepIndex.ProgramLogic.WeakestPre.Fits
public import NoStepIndex.Lib.Heap.Heap
public import Iris.HeapLang.Instances

/-! # HeapLang: the state interpretation and the notation

HeapLang's program parameters, over a base that has HeapLang's heap (`HeapLangIn B`), and Iris's
points-to notation, scoped in `NoStepIndex.HeapLangNotation`: `l ↦{dq} v`, `l ↦ v`, `l ↦□ v`,
`l ↦# n`. The parameters live in the base, so they fit at the least rank (`heapLangProgramRank`),
which the rank of a weakest precondition asks (`ProgramRank`). -/

@[expose] public section

namespace NoStepIndex
open Iris
open Iris.ProgramLogic Language.Notation
open Iris.HeapLang (Loc Exp Val State Binder HeapF)

/-! ## The state interpretation -/

/-- The base `B` has HeapLang's heap, whose values are `Option Val` (`none` for a freed location);
Iris-Lean's `HeapLangGS`. -/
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

instance heapLangProgramRank : ProgramRank B GF State Val Rank.zero where
  fits_stateInterp σ := fits_heapInterp (H := HeapF) _ σ.heap
  fits_forkPost _ := fits_true _

end programG

/-! ## The β-step -/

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

/-! Iris-Lean's printing of HeapLang matches the operators and the unit literal by short names
(`BinOp.plus`, `BaseLit.unit`), which resolve where this namespace, exporting them, is open. -/

export Iris.HeapLang (BinOp.plus BinOp.offset BinOp.minus BinOp.mult BinOp.tdiv BinOp.tmod
  BinOp.and BinOp.or BinOp.xor BinOp.shiftl BinOp.shiftr BinOp.le BinOp.lt BinOp.eq
  UnOp.neg UnOp.minus BaseLit.unit)

end HeapLangNotation

end NoStepIndex

end
