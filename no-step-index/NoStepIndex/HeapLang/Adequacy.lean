module

public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
public import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy

/-! # Adequacy of HeapLang programs

The closed-world statements of the HeapLang examples, stated once, under every bound and from
every initial state `σ`: a weakest precondition at the full mask leaves no thread stuck and a
value returned by the main thread satisfies a pure `φ` (`pwp_adequacy_heap_pointsTo`), and a
total weakest precondition at the full mask terminates (`twp_total_heap_pointsTo`), over the base
`HeapBase M` (the heap and any first-order ghost state `M`), at any ghost state with invariants.
The proof is given the whole points-to assertions of a list of distinct allocated locations of `σ`
at their contents. The initial resource is one construction, `heapInit` of `Lib/Heap/Heap.lean`:
the whole authority of the heap algebra at the heap of `σ`, which is the state interpretation of
`σ`, and the whole fragments of the locations. A closed proof takes no location
(`pwp_adequacy_heap`, `twp_total_heap`). The bound is that of the proof given: the top `⊤` for a
closed proof, the bound of its level for a closed program of a theory of the formula layer. A
specification proved under every bound names the one it is applied at, `(β := ⊤)`. These are the
adequacy of the program logic (`pwp_adequacy`, `ProgramLogic/WeakestPre/Adequacy.lean`) at
HeapLang's state interpretation.

## Main statements
`pwp_adequacy_heap_pointsTo`, `twp_total_heap_pointsTo`, `pwp_adequacy_heap`, `twp_total_heap` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State HeapF)
open Ordinals (Ordinal)

/-! ## From any state -/

/-- The base of a world with HeapLang's heap: the heap, and the first-order ghost state `M`. It
is the product itself, so that instance search finds in it the heap (`HeapIn.left`) and every
component of `M` (`Component.right`). -/
abbrev HeapBase (M : Type) : Type := HeapR Loc (Option Val) HeapF × M

/-- The algebra of the base, given once: the type of every carrier of a world over it mentions
it, and instance search otherwise builds it from the product at each mention. Measured by the
time of instance search that Lean's profiler reports, the instance saves two thirds of it where
a world over the base is declared (`Tests/ProgramLogic/Formula/World.lean`) and a third in
this file, and 4 to 8 per cent in the proofs over such a world (`Modules/Mailbox.lean`,
`Knowledge/StoredTask.lean`, `WeakestPre/HiddenLibrary.lean` of `Tests/ProgramLogic/`). -/
instance (priority := high) HeapBase.instUCMRA {M : Type} [UCMRA M] : UCMRA (HeapBase M) :=
  inferInstance

variable {M : Type} [UCMRA M] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] {β : Bound Ordinal.{0}} {e : Exp} {σ : State}
  {ls : List Loc}

/-- The initial base resource of a run from `σ` gives the state interpretation of `σ` and the
whole points-to assertions of the locations of `ls` at their contents in `σ`: the whole authority
of the heap algebra at the heap of `σ`, the whole fragments of `ls`, and the unit of `M`
(`heapInit`). -/
theorem ownBase_heapInit_stateInterp (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none) :
    (ownBase (heapInit σ.heap ls (unit : M)) : iProp (HeapBase M) GF) ⊢
      stateInterp σ ∗ [∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v :=
  (ownBase_heapInit hnd hls).trans (sep_mono_right sep_elim_left)

/-- Adequacy from any state, with the points-to assertions of the initial heap: a weakest
precondition at the full mask with a pure postcondition `φ`, proved from the whole points-to
assertions of the distinct allocated locations `ls` at their contents in `σ`, is adequate for `φ`
from `σ`, under every bound. -/
theorem pwp_adequacy_heap_pointsTo {φ : Val → Prop}
    {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      pwp β d ∅ ⊥ NSet.univ e fun v => iprop(⌜φ v⌝)) :
    Adequate e σ φ :=
  pwp_adequacy (initial_ownBase (heapInit_valid (H := HeapF) σ.heap ls (unit_valid (α := M))))
    (bupd_exists_intro_trans d
      ((ownBase_heapInit_stateInterp hnd hls).trans ((sep_mono_right h).trans fupd_intro)))

/-- Adequacy from any state: a closed weakest precondition at the full mask with a pure
postcondition `φ` is adequate for `φ` from every state `σ`, under every bound. It is
`pwp_adequacy_heap_pointsTo` at no location. -/
theorem pwp_adequacy_heap {φ : Val → Prop}
    {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    (h : ⊢ pwp β d ∅ ⊥ NSet.univ e fun v => iprop(⌜φ v⌝)) : Adequate e σ φ :=
  pwp_adequacy_heap_pointsTo (ls := []) List.nodup_nil (fun _ h => nomatch h)
    (BigSepL.bigSepL_nil.1.trans h)

/-- Termination from any state, with the points-to assertions of the initial heap: for a total
weakest precondition at the full mask, proved from the whole points-to assertions of the distinct
allocated locations `ls` at their contents in `σ`, under every bound, the thread pool `[e]` is
strongly normalizing from `σ`. -/
theorem twp_total_heap_pointsTo {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    {Φ : Val → iProp (HeapBase M) GF} (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (h : ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (DFrac.own 1) v) ⊢
      twp β d NSet.univ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total (initial_ownBase (heapInit_valid (H := HeapF) σ.heap ls (unit_valid (α := M))))
    (bupd_exists_intro_trans d
      ((ownBase_heapInit_stateInterp hnd hls).trans ((sep_mono_right h).trans fupd_intro)))

/-- Termination from any state: for a closed total weakest precondition at the full mask,
under every bound, the thread pool `[e]` is strongly normalizing from every state `σ`. It is
`twp_total_heap_pointsTo` at no location. -/
theorem twp_total_heap {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    {Φ : Val → iProp (HeapBase M) GF} (h : ⊢ twp β d NSet.univ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total_heap_pointsTo (ls := []) List.nodup_nil (fun _ h => nomatch h)
    (BigSepL.bigSepL_nil.1.trans h)

end NoStepIndex

end
