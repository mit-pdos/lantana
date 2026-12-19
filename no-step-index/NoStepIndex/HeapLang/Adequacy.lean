module

public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
public import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy

/-! # Adequacy of HeapLang programs

The adequacy of the program logic (`pwp_adequacy`) at HeapLang's state interpretation, over the
base `HeapBase M` of the heap and a first-order ghost state `M`, under every bound: from every
initial state, a weakest precondition at the full mask leaves no thread stuck and a value returned
by the main thread satisfies its pure postcondition, and a total one terminates. The proof may
start from the whole points-to of distinct allocated locations of the initial state; the initial
resource is `heapInit` (`Lib/Heap/Heap.lean`), the whole authority of the heap at the initial heap,
which is the state interpretation, and the whole fragments of those locations.

## Main statements
`pwp_adequacy_heap_pointsTo`, `twp_total_heap_pointsTo`, `pwp_adequacy_heap`, `twp_total_heap` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State HeapF)
open Ordinals (Ordinal)

/-! ## From any state -/

/-- The base of a world with HeapLang's heap and the first-order ghost state `M`: the product
itself, so that instance search finds in it the heap and every component of `M`. -/
abbrev HeapBase (M : Type) : Type := HeapR Loc (Option Val) HeapF × M

/-- Given once: the type of every carrier of a world over the base mentions it, and instance
search otherwise builds it from the product at each mention. -/
instance (priority := high) HeapBase.instUCMRA {M : Type} [UCMRA M] : UCMRA (HeapBase M) :=
  inferInstance

variable {M : Type} [UCMRA M] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] {β : Bound Ordinal.{0}} {e : Exp} {σ : State}
  {ls : List Loc}

theorem ownBase_heapInit_stateInterp (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none) :
    (ownBase (heapInit σ.heap ls (unit : M)) : iProp (HeapBase M) GF) ⊢
      stateInterp σ ∗ [∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v :=
  (ownBase_heapInit hnd hls).trans (sep_mono_right sep_elim_left)

theorem pwp_adequacy_heap_pointsTo {φ : Val → Prop}
    {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      pwp β d ∅ ⊥ ⊤ e fun v => iprop(⌜φ v⌝)) :
    Adequate e σ φ :=
  pwp_adequacy (initial_ownBase (heapInit_valid (H := HeapF) σ.heap ls (unit_valid (α := M))))
    (bupd_exists_intro_trans d
      ((ownBase_heapInit_stateInterp hnd hls).trans ((sep_mono_right h).trans fupd_intro)))

theorem pwp_adequacy_heap {φ : Val → Prop}
    {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    (h : ⊢ pwp β d ∅ ⊥ ⊤ e fun v => iprop(⌜φ v⌝)) : Adequate e σ φ :=
  pwp_adequacy_heap_pointsTo (ls := []) List.nodup_nil (fun _ h => nomatch h)
    (BigSepL.bigSepL_nil.1.trans h)

theorem twp_total_heap_pointsTo {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    {Φ : Val → iProp (HeapBase M) GF} (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      twp β d ⊤ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total (initial_ownBase (heapInit_valid (H := HeapF) σ.heap ls (unit_valid (α := M))))
    (bupd_exists_intro_trans d
      ((ownBase_heapInit_stateInterp hnd hls).trans ((sep_mono_right h).trans fupd_intro)))

theorem twp_total_heap {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    {Φ : Val → iProp (HeapBase M) GF} (h : ⊢ twp β d ⊤ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap_pointsTo (ls := []) List.nodup_nil (fun _ h => nomatch h)
    (BigSepL.bigSepL_nil.1.trans h)

end NoStepIndex

end
