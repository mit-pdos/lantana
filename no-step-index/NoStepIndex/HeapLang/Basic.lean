module

public import NoStepIndex.ProgramLogic.WeakestPre.Fits
public import NoStepIndex.Lib.Heap.Heap
public import Iris.HeapLang.Instances

/-! # HeapLang: the state interpretation and the notation

HeapLang's heap is a finite map from locations to `Option Val` (`none` for a freed location);
`heapOf` reads it as a function. The program parameters `heapLangProgramG` take
`heapInterp (heapOf σ)` as the state interpretation and `True` as the postcondition of forked
threads, at every base that has HeapLang's heap (`HeapIn Loc (Option Val) B`). Both live in the
base, so they fit at the least rank (`heapLangProgramRank`), the instance that the rank of a
weakest precondition asks for (`ProgramRank`, `ProgramLogic/WeakestPre/Fits.lean`). The notation
`l ↦ v`, `l ↦{q} v` and `l ↦# n` (for `pointsTo` and `pointsToFrac`, `Lib/Heap/Heap.lean`) is
scoped in `NoStepIndex.HeapLangNotation`, which also exports the names of HeapLang's operators and
unit literal that Iris-Lean's printing of HeapLang reads. The pure step of a β-redex is
`purePrimStep_beta`. -/

@[expose] public section

namespace NoStepIndex
open Iris
open Iris.ProgramLogic Language.Notation
open Iris.HeapLang (Loc Exp Val State Binder)

/-! ## The state interpretation -/

/-- The heap of a HeapLang state, as a function from locations to optional contents. -/
def heapOf (σ : State) : Heap Loc (Option Val) := fun l => σ.get? l

theorem heapOf_initHeap_one (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) = (heapOf σ).set l (some o) := by
  funext l'
  rw [HeapLang.State.initHeap_singleton]
  simp only [heapOf, HeapLang.State.get?, Heap.set]
  rw [Std.LawfulPartialMap.get?_insert]
  by_cases h : l' = l
  · subst h; simp
  · simp [h, Ne.symm h]

theorem heapOf_initHeap_one_self (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) l = some o := by
  rw [heapOf_initHeap_one, Heap.set_self]

section programG

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [HeapIn Loc (Option Val) B]

/-- HeapLang's program parameters: the state interpretation is the heap interpretation of the
heap, and forked threads have the postcondition `True`. -/
noncomputable instance heapLangProgramG : ProgramG B GF State Val where
  stateInterp σ := heapInterp (heapOf σ)
  forkPost _ := iprop(True)

theorem stateInterp_eq (σ : State) :
    stateInterp (B := B) (GF := GF) σ = heapInterp (heapOf σ) := rfl

/-- HeapLang's program parameters fit at the least rank, at any ghost state. -/
instance heapLangProgramRank : ProgramRank B GF State Val Rank.zero where
  fits_stateInterp σ := fits_heapInterp _ (heapOf σ)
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

/-- `l ↦ v`: the location `l` holds the value `v`. -/
scoped notation:50 l:50 " ↦ " v:50 => pointsTo l (some v)
/-- `l ↦{q} v`: the fraction `q` of the location `l`, which holds the value `v`. -/
scoped notation:50 l:50 " ↦{" q "} " v:50 => pointsToFrac l q (some v)
/-- `l ↦# n`: the location `l` holds the literal `n` (an integer, a boolean, a location, …). -/
scoped notation:50 l:50 " ↦# " n:50 => pointsTo l (some (HeapLang.Val.lit n))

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
