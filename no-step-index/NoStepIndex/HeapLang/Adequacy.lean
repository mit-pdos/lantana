import NoStepIndex.HeapLang.Basic
import NoStepIndex.ProgramLogic.Judgment.Adequacy
import NoStepIndex.ProgramLogic.Judgment.Total.Adequacy
import NoStepIndex.ProgramLogic.Ranks.WeakestPre
import NoStepIndex.Model.Heap.HeapTower

/-! # Adequacy of HeapLang programs from the empty heap, and the rank of the program parameters

The closed-world statements of the HeapLang examples all start a program `e` from the empty heap
(`default : State`) and conclude that no thread of a reachable configuration is stuck and that a
value returned by the main thread satisfies a pure `φ`. This file states that once, from a closed
judgment, over the base algebra `HeapCam Loc (Option Val) × G` (the heap of
`Model/Heap/HeapTower.lean`, and any further first-order ghost state `G`), at any rank type `I`
and any ghost state `GF` that has invariants over a signature `U` (`InvIn GF U`):

* `pwp_adequacy_heap`: a judgment over any domain `S`, at any decoder `d`, at the mask `S`; the
  initial base is the authority of the empty heap, `(HeapCam.auth (heapOf default), unit)`
  (`pwp_adequacy`, at the initial world of the tower, `initial_ownBase`);
* `twp_total_heap`: the same for the total weakest precondition: the run of `e` from the empty
  heap terminates (`twp_total`).

**The program parameters.** HeapLang's state interpretation is the heap interpretation and its
forked threads have the postcondition `True`; both live in the base, so they fit at the least
rank, at any ranks and any ghost state (`heapLangProgramRank`). This is the instance that the
rank of a weakest precondition asks for (`ProgramRank`,
`ProgramLogic/Ranks/WeakestPre.lean`), for instance at the claims of a level of
formulas (`Level.atLevel`, `ProgramLogic/Formula/Formula.lean`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)

universe u

/-! ## The program parameters -/

/-- **HeapLang's program parameters fit at the least rank**, at any ranks and any ghost state:
the state interpretation is the heap interpretation, which lives in the base, and the
postcondition of forked threads is `True`. -/
instance heapLangProgramRank {I : Type u} [Rank I] {B : Type} [UCMRA B]
    [HeapIn Loc (Option Val) B] {GF : Type u → Type u} [∀ X, UCMRA (GF X)] :
    ProgramRank I B GF State Val Rank.zero where
  fits_stateInterp σ := fits_heapInterp _ (heapOf σ)
  fits_forkPost _ := fits_true _

/-! ## From the empty heap -/

variable {I : Type u} [Rank I] {G : Type} [UCMRA G] {GF : Type u → Type u}
  [∀ X, UCMRA (GF X)] {e : Exp} {φ : Val → Prop}

section
variable {U : Type u → Type u} [InvIn GF U]

/-- **Adequacy from the empty heap, over any domain.** A closed judgment over the domain `S`, at
the decoder `d`, at the mask `S`, with a pure postcondition `φ`, is adequate for the run of `e`
from the empty heap: no thread of any reachable configuration is stuck, and a value returned by
the main thread satisfies `φ` (`pwp_adequacy` from the authority of the empty heap). -/
theorem pwp_adequacy_heap {S : NSet (IName I)}
    {d : Label I (HeapCam Loc (Option Val) × G) GF U → IProp I (HeapCam Loc (Option Val) × G) GF}
    (h : ⊢ pwp S d ∅ ⊥ S e fun v => iprop(⌜φ v⌝)) (es' : List Exp) (σ' : State)
    (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : HeapCam Loc (Option Val) × G) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  pwp_adequacy (initial_ownBase hx) (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro))
    es' σ' hsteps

/-- **Termination from the empty heap, over any domain.** A closed total weakest precondition
over the domain `S`, at the decoder `d`, at the mask `S`, terminates from the empty heap: the
thread pool `[e]` is strongly normalizing (`twp_total` from the authority of the empty heap). -/
theorem twp_total_heap {S : NSet (IName I)}
    {d : Label I (HeapCam Loc (Option Val) × G) GF U → IProp I (HeapCam Loc (Option Val) × G) GF}
    {Φ : Val → IProp I (HeapCam Loc (Option Val) × G) GF} (h : ⊢ twp S d S e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], (default : State)) :=
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : HeapCam Loc (Option Val) × G) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  twp_total (initial_ownBase hx) (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro))

end

end NoStepIndex

end
