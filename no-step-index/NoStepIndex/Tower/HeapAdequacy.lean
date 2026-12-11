import NoStepIndex.Program.HeapLang.Basic
import NoStepIndex.Tower.Level
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Tokens

/-! # Adequacy of HeapLang programs from the empty heap

The closed-world statements of the HeapLang examples all start a program `e` from the empty heap
(`default : State`) and conclude that no thread of a reachable configuration is stuck and that a
value returned by the main thread satisfies a pure `φ`. This file states that once, from a closed
judgment, over the base algebra `HeapCam Loc (Option Val) × G` of `Tower/Heap.lean` (any further
ghost state `G`), at any rank type `I` and any application labels `U`:

* `pwp_adequacy_heap`: a judgment over any domain `S`, at any decoder `d`, at the mask `S`; the
  initial base is the authority of the empty heap, `(HeapCam.auth (heapOf default), unit)`
  (`pwp_adequacy`);
* `twp_total_heap`: the same for the total weakest precondition: the run of `e` from the empty
  heap terminates (`twp_total`);
* `pwpAt_adequacy_heap`: a judgment at a level `b`, at the decoder of the instance `InvGS`
  (`pwpAt_adequacy`);
* `pwpAt_adequacy_tokFree`: the same from the free registries `tokFree []`, when `G` contains the
  registry algebra (`RegCamIn`): the initial base is
  `heapInit (heapOf default) [] (RegCamIn.inj (RegCam.free []))` (`pwpAt_adequacy_init`,
  `ownM_heapInit_tokFree`), from which a program takes the authorities of the registries its
  libraries need (`TokenG.tokFree_take`); `pwpAt_adequacy_tokAuth` takes the registry `0`.

**No application labels.** A closed program whose invariants are all native uses no application
label: `NoLabels` (no label at any carrier), whose decoder `noLabelDec` is stratified by the
library's instance for no labels (`stratified_pEmpty`, both in `Tower/Decoder.lean`). In the style
of a development's adequacy theorem, a client proved for every instance `InvGS` at no labels is
safe: `pwpAt_adequacy_noLabels`, `pwpAt_adequacy_tokFree_noLabels`,
`pwpAt_adequacy_tokAuth_noLabels` (the instance `⟨noLabelDec⟩`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)

universe u v

/-- The decoder with no application labels gives an instance of the decoder of a development. -/
example {I : Type u} [Rank I] {B : Type v} [UCMRA B] : InvGS I B NoLabels := ⟨noLabelDec⟩

/-! ## From the empty heap -/

variable {I : Type u} [Rank I] {G : Type} [UCMRA G] {U : Type u → Type u} {e : Exp}
  {φ : Val → Prop}

/-- **Adequacy from the empty heap, over any domain.** A closed judgment over the domain `S`, at
the decoder `d`, at the mask `S`, with a pure postcondition `φ`, is adequate for the run of `e`
from the empty heap: no thread of any reachable configuration is stuck, and a value returned by
the main thread satisfies `φ` (`pwp_adequacy` from the authority of the empty heap). -/
theorem pwp_adequacy_heap {S : NSet (IName I)}
    {d : Label I (HeapCam Loc (Option Val) × G) U → IProp I (HeapCam Loc (Option Val) × G) U}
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
    {d : Label I (HeapCam Loc (Option Val) × G) U → IProp I (HeapCam Loc (Option Val) × G) U}
    {Φ : Val → IProp I (HeapCam Loc (Option Val) × G) U} (h : ⊢ twp S d S e Φ) :
    Relation.StronglyNormalizing ErasedStep ([e], (default : State)) :=
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : HeapCam Loc (Option Val) × G) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  twp_total hx (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro))

/-- **Adequacy from the empty heap, at a level.** A closed judgment at the level `b` (against the
empty interface, at the empty hypothesis, at the mask `cut b`), at the decoder of the instance
`InvGS`, with a pure postcondition `φ`, is adequate for the run of `e` from the empty heap
(`pwp_adequacy_heap` over the cut at `b`). -/
theorem pwpAt_adequacy_heap [InvGS I (HeapCam Loc (Option Val) × G) U] {b : I}
    (h : ⊢ (pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝) :
      IProp I (HeapCam Loc (Option Val) × G) U))
    (es' : List Exp) (σ' : State)
    (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  pwp_adequacy_heap h es' σ' hsteps

/-- **Adequacy from the empty heap, with no application labels.** A closed judgment at the level
`b`, proved for every instance `InvGS` at no application labels, with a pure postcondition `φ`,
is adequate for the run of `e` from the empty heap (`pwpAt_adequacy_heap` at the instance
`⟨noLabelDec⟩`). -/
theorem pwpAt_adequacy_noLabels {b : I}
    (h : ∀ [InvGS I (HeapCam Loc (Option Val) × G) NoLabels],
      ⊢ (pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝) :
        IProp I (HeapCam Loc (Option Val) × G) NoLabels))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : InvGS I (HeapCam Loc (Option Val) × G) NoLabels := ⟨noLabelDec⟩
  pwpAt_adequacy_heap h es' σ' hsteps

/-! ## From the empty heap and the free registries -/

variable {H : Type} [RegCamIn H G]

/-- **Adequacy from the empty heap and the free registries.** When the ghost state `G` contains
the registry algebra, a closed judgment at the level `b` proved from the free registries
`tokFree []`, at the decoder of the instance `InvGS`, with a pure postcondition `φ`, is adequate
for the run of `e` from the empty heap: the initial base
`heapInit (heapOf default) [] (RegCamIn.inj (RegCam.free []))` owns the authority of the empty
heap and the free registries (`ownM_heapInit_tokFree`, `pwpAt_adequacy_init`). -/
theorem pwpAt_adequacy_tokFree [InvGS I (HeapCam Loc (Option Val) × G) U] {b : I}
    (h : (tokFree [] : IProp I (HeapCam Loc (Option Val) × G) U) ⊢
      pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  refine pwpAt_adequacy_init (I := I) (B := HeapCam Loc (Option Val) × G) (U := U) (b := b)
    (heapInit_tokFree_valid (H := H) (heapOf default) []) ?_ es' σ' hsteps
  refine (ownM_heapInit_tokFree List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -, Hfree⟩
  imodintro
  isplitl [Hσ]
  · iexact Hσ
  · iapply h $$ Hfree

/-- **Adequacy from the empty heap and the authority of the registry `0`**: `pwpAt_adequacy_tokFree`
with the registry `0` taken from the free ones (`TokenG.tokFree_take`), for a program with one
library of tokens. -/
theorem pwpAt_adequacy_tokAuth [InvGS I (HeapCam Loc (Option Val) × G) U] {b : I}
    (h : (tokAuth 0 [] : IProp I (HeapCam Loc (Option Val) × G) U) ⊢
      pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  pwpAt_adequacy_tokFree (H := H)
    ((TokenG.tokFree_take (H := H) List.not_mem_nil).trans (sep_elim_right.trans h)) es' σ' hsteps

/-- **Adequacy from the empty heap and the free registries, with no application labels**:
`pwpAt_adequacy_tokFree` for a judgment proved for every instance `InvGS` at no application
labels (at the instance `⟨noLabelDec⟩`). -/
theorem pwpAt_adequacy_tokFree_noLabels {b : I}
    (h : ∀ [InvGS I (HeapCam Loc (Option Val) × G) NoLabels],
      (tokFree [] : IProp I (HeapCam Loc (Option Val) × G) NoLabels) ⊢
        pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : InvGS I (HeapCam Loc (Option Val) × G) NoLabels := ⟨noLabelDec⟩
  pwpAt_adequacy_tokFree (H := H) h es' σ' hsteps

/-- **Adequacy from the empty heap and the authority of the registry `0`, with no application
labels**: `pwpAt_adequacy_tokAuth` for a judgment proved for every instance `InvGS` at no
application labels (at the instance `⟨noLabelDec⟩`). -/
theorem pwpAt_adequacy_tokAuth_noLabels {b : I}
    (h : ∀ [InvGS I (HeapCam Loc (Option Val) × G) NoLabels],
      (tokAuth 0 [] : IProp I (HeapCam Loc (Option Val) × G) NoLabels) ⊢
        pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : InvGS I (HeapCam Loc (Option Val) × G) NoLabels := ⟨noLabelDec⟩
  pwpAt_adequacy_tokAuth (H := H) h es' σ' hsteps

end NoStepIndex

end
