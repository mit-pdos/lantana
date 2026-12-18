module

public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
public import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy
public import NoStepIndex.ProgramLogic.WeakestPre.Fits

/-! # Adequacy of HeapLang programs, and the rank of the program parameters

The closed-world statements of the HeapLang examples, stated once, under every bound and from
every initial state `σ`: a closed weakest precondition at the full mask leaves no thread stuck
and a value returned by the main thread satisfies a pure `φ` (`pwp_adequacy_heap`), and a closed
total weakest precondition at the full mask terminates (`twp_total_heap`), over the base
`HeapBase M` (the heap and any first-order ghost state `M`), at any ghost state with invariants.
The initial resource is the authority of the heap algebra at the heap of `σ`, which is the state
interpretation of `σ`. The bound is that of the proof given: the top `⊤` for a closed proof, the
bound of its level for a closed program of a theory of the formula layer. A specification proved
under every bound names the one it is applied at, `(β := ⊤)`. These are the adequacy of the
program logic (`pwp_adequacy`, `ProgramLogic/WeakestPre/Adequacy.lean`) at HeapLang's state
interpretation. That state interpretation and the postcondition of forked threads live in the
base, so they fit at the least rank (`heapLangProgramRank`), the instance that the rank of a
weakest precondition asks for (`ProgramRank`, `ProgramLogic/WeakestPre/Fits.lean`).

## Main statements
`pwp_adequacy_heap`, `twp_total_heap` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open Ordinals (Ordinal)

/-! ## The program parameters -/

/-- HeapLang's program parameters fit at the least rank, at any ghost state. -/
instance heapLangProgramRank {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
    {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] : ProgramRank B GF State Val Rank.zero where
  fits_stateInterp σ := fits_heapInterp _ (heapOf σ)
  fits_forkPost _ := fits_true _

/-! ## From any state -/

/-- The base of a world with HeapLang's heap: the heap, and the first-order ghost state `M`. -/
abbrev HeapBase (M : Type) : Type := HeapCam Loc (Option Val) × M

/-- The algebra of the base, given once: the type of every carrier of a world over it mentions
it, and instance search would build it from its parts at each mention. -/
instance (priority := high) HeapBase.instUCMRA {M : Type} [UCMRA M] : UCMRA (HeapBase M) :=
  inferInstance

variable {M : Type} [UCMRA M] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] {β : Bound Ordinal.{0}} {e : Exp} {σ : State}

/-- The initial base resource of a run from `σ`: the authority of the heap algebra at the heap
of `σ`, and the unit of `M`. It is valid. -/
theorem heapBase_auth_valid (σ : State) :
    ✓ ((HeapCam.auth (heapOf σ), unit) : HeapBase M) :=
  ⟨HeapCam.auth_valid _, unit_valid⟩

/-- Adequacy from any state: a closed weakest precondition at the full mask with a pure
postcondition `φ` is adequate for `φ` from every state `σ`, under every bound. -/
theorem pwp_adequacy_heap {φ : Val → Prop}
    {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    (h : ⊢ pwp β d ∅ ⊥ NSet.univ e fun v => iprop(⌜φ v⌝)) : Adequate e σ φ :=
  pwp_adequacy (initial_ownBase (heapBase_auth_valid σ))
    (bupd_exists_intro_trans d (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro)))

/-- Termination from any state: for a closed total weakest precondition at the full mask,
under every bound, the thread pool `[e]` is strongly normalizing from every state `σ`. -/
theorem twp_total_heap {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    {Φ : Val → iProp (HeapBase M) GF} (h : ⊢ twp β d NSet.univ e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  twp_total (initial_ownBase (heapBase_auth_valid σ))
    (bupd_exists_intro_trans d (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro)))

end NoStepIndex

end
