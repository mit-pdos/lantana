import NoStepIndex.HeapLang.Basic
import NoStepIndex.ProgramLogic.Level.Level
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
  (`pwp_adequacy`);
* `twp_total_heap`: the same for the total weakest precondition: the run of `e` from the empty
  heap terminates (`twp_total`);
* `pwpAt_adequacy_heap`: a judgment at a level `b`, at the decoder of the instance `LabelGS`
  (`pwpAt_adequacy`).

The same from the free registries of the token library is in `HeapLang/TokensAdequacy.lean`.

**No names.** A closed program whose invariants are all native uses no name: `NoLabels` (no name
at any carrier), whose decoder `noLabelDec` is stratified by the instance for no names
(`stratified_pEmpty`, both in `Model/Ghost/Labels.lean`). In the style of a development's
adequacy theorem, a client proved for every instance `LabelGS` at no names, in a world whose
invariants have no names (`InvIn GF NoLabels`), is safe: `pwpAt_adequacy_noLabels` (the instance
`⟨noLabelDec⟩`).

**The program parameters.** HeapLang's state interpretation is the heap interpretation and its
forked threads have the postcondition `True`; both live in the base, so they fit at the least
rank, at any ranks and any ghost state (`heapLangProgramRank`). This is the instance that the
rank of a weakest precondition asks for (`ProgramRank`,
`NoStepIndex/ProgramLogic/Level/WeakestPre.lean`), for instance at the claims of a level of
formulas (`Level.atLevel`, `NoStepIndex/ProgramLogic/Formula/Formula.lean`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)

universe u v

/-- The decoder with no names gives an instance of the decoder of a development. -/
example {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
    [∀ X, UCMRA (GF X)] : LabelGS I B GF NoLabels := ⟨noLabelDec⟩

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
  pwp_adequacy hx (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro)) es' σ' hsteps

/-- **Termination from the empty heap, over any domain.** A closed total weakest precondition
over the domain `S`, at the decoder `d`, at the mask `S`, terminates from the empty heap: the
thread pool `[e]` is strongly normalizing (`twp_total` from the authority of the empty heap). -/
theorem twp_total_heap {S : NSet (IName I)}
    {d : Label I (HeapCam Loc (Option Val) × G) GF U → IProp I (HeapCam Loc (Option Val) × G) GF}
    {Φ : Val → IProp I (HeapCam Loc (Option Val) × G) GF} (h : ⊢ twp S d S e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], (default : State)) :=
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : HeapCam Loc (Option Val) × G) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  twp_total hx (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro))

/-- **Adequacy from the empty heap, at a level.** A closed judgment at the level `b` (against the
empty interface, at the empty hypothesis, at the mask `cut b`), at the decoder of the instance
`LabelGS`, with a pure postcondition `φ`, is adequate for the run of `e` from the empty heap
(`pwp_adequacy_heap` over the cut at `b`). -/
theorem pwpAt_adequacy_heap [LabelGS I (HeapCam Loc (Option Val) × G) GF U] {b : I}
    (h : ⊢ (pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝) :
      IProp I (HeapCam Loc (Option Val) × G) GF))
    (es' : List Exp) (σ' : State)
    (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  pwp_adequacy_heap h es' σ' hsteps

end

section NoLabels
variable [InvIn GF NoLabels]

/-- **Adequacy from the empty heap, with no names.** A closed judgment at the level `b`, proved
for every instance `LabelGS` at no names, with a pure postcondition `φ`, is adequate for the run
of `e` from the empty heap (`pwpAt_adequacy_heap` at the instance `⟨noLabelDec⟩`). -/
theorem pwpAt_adequacy_noLabels {b : I}
    (h : ∀ [LabelGS I (HeapCam Loc (Option Val) × G) GF NoLabels],
      ⊢ (pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝) :
        IProp I (HeapCam Loc (Option Val) × G) GF))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : LabelGS I (HeapCam Loc (Option Val) × G) GF NoLabels := ⟨noLabelDec⟩
  pwpAt_adequacy_heap h es' σ' hsteps

end NoLabels

end NoStepIndex

end
