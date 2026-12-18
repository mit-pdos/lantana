module

public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
public import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy
public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
public import NoStepIndex.Lib.Heap.HeapTower

/-! # Adequacy of HeapLang programs from the empty heap, and the rank of the program parameters

The closed-world statements of the HeapLang examples, stated once, under the top `⊤`, the bound of
a closed proof: a closed weakest precondition at the full mask run from the empty heap leaves no
thread stuck and a value returned by the main thread satisfies a pure `φ` (`pwp_adequacy_heap`),
and a closed total weakest precondition at the full mask terminates (`twp_total_heap`), over the
base `HeapBase M` (the heap and any first-order ghost state `M`), at any ranks and any ghost state
with invariants; `pwp_adequacy_nativeOnly` is the first at the world with native labels only. A
specification proved under every bound is applied at the top with no argument; one stated under
another bound is brought to the top by `pwp_mono_bound` (`twp_mono_bound`,
`ProgramLogic/WeakestPre/Simulation.lean`). The adequacy of the program logic holds under every
bound (`pwp_adequacy`, `ProgramLogic/WeakestPre/Adequacy.lean`). HeapLang's state interpretation
and the postcondition of its forked threads live in the base, so they fit at the least rank
(`heapLangProgramRank`), the instance that the rank of a weakest precondition asks for
(`ProgramRank`, `ProgramLogic/Ranks/WeakestPre.lean`).

## Main statements
`pwp_adequacy_heap`, `pwp_adequacy_nativeOnly`, `twp_total_heap` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)

universe u

/-! ## The program parameters -/

/-- HeapLang's program parameters fit at the least rank, at any ranks and any ghost state. -/
instance heapLangProgramRank {I : Type u} [Rank I] {B : Type} [UCMRA B]
    [HeapIn Loc (Option Val) B] {GF : Type u → Type u} [∀ X, UCMRA (GF X)] :
    ProgramRank I B GF State Val Rank.zero where
  fits_stateInterp σ := fits_heapInterp _ (heapOf σ)
  fits_forkPost _ := fits_true _

/-! ## From the empty heap -/

/-- The base of a world with HeapLang's heap: the heap, and the first-order ghost state `M`. -/
abbrev HeapBase (M : Type) : Type := HeapCam Loc (Option Val) × M

/-- The algebra of the base, given once: the type of every carrier of a world over it mentions
it, and instance search would build it from its parts at each mention. -/
instance (priority := high) HeapBase.instUCMRA {M : Type} [UCMRA M] : UCMRA (HeapBase M) :=
  inferInstance

variable {I : Type u} [Rank I] {M : Type} [UCMRA M] {GF : Type u → Type u}
  [∀ X, UCMRA (GF X)] {e : Exp} {φ : Val → Prop}

variable {U : Type u → Type u} [InvIn GF U]

/-- Adequacy from the empty heap: a closed weakest precondition under the top at the full mask
with a pure postcondition `φ` is adequate for `φ` from the empty heap. -/
theorem pwp_adequacy_heap {d : Label I (HeapBase M) GF U → IProp I (HeapBase M) GF}
    (h : ⊢ pwp ⊤ d ∅ ⊥ NSet.univ e fun v => iprop(⌜φ v⌝)) : Adequate e default φ :=
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : HeapBase M) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  pwp_adequacy (initial_ownBase hx)
    (bupd_exists_intro_trans d (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro)))

/-- Adequacy at the world with native labels only (`nativeOnlyInterp`), under the top and with no
first-order ghost state. -/
theorem pwp_adequacy_nativeOnly
    (h : ⊢ (pwp ⊤ (dec nativeOnlyInterp) ∅ ⊥ NSet.univ e fun v => iprop(⌜φ v⌝) :
      IProp I (HeapBase Unit) (Over NativeOnly RegF))) : Adequate e default φ :=
  pwp_adequacy_heap h

/-- Termination from the empty heap: for a closed total weakest precondition under the top at the
full mask, the thread pool `[e]` is strongly normalizing. -/
theorem twp_total_heap {d : Label I (HeapBase M) GF U → IProp I (HeapBase M) GF}
    {Φ : Val → IProp I (HeapBase M) GF} (h : ⊢ twp ⊤ d NSet.univ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], (default : State)) :=
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : HeapBase M) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  twp_total (initial_ownBase hx)
    (bupd_exists_intro_trans d (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro)))

end NoStepIndex

end
