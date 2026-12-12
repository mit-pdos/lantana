module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Tokens.TokensTower

/-! # Adequacy of HeapLang programs from the free registries

The adequacy statements of `HeapLang/Adequacy.lean` for programs whose libraries use tokens
(`NoStepIndex/Model/Tokens/Tokens.lean`): the run starts from the empty heap and the free registries
`tokFree []`, when the further first-order ghost state `G` next to the heap has the registry
algebra as a component (`TokenIn`, `NoStepIndex/Model/Tokens/TokensTower.lean`).

* `pwpAt_adequacy_tokFree`: a judgment at a level `b`, at the decoder of the instance `LabelGS`,
  proved from `tokFree []`. The initial base is
  `heapInit (heapOf default) [] (BaseIn.inj (RegCam.free []))` (`pwpAt_adequacy_init`,
  `ownBase_heapInit_tokFree`), from which a program takes the authorities of the registries its
  libraries need (`TokenG.tokFree_take`);
* `pwpAt_adequacy_tokAuth`: the same with the registry `0` taken, for a program with one library
  of tokens;
* `pwpAt_adequacy_tokFree_noLabels`, `pwpAt_adequacy_tokAuth_noLabels`: for a judgment proved for
  every instance `LabelGS` at no names. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)

universe u v

variable {I : Type u} [Rank I] {G : Type} [UCMRA G] {GF : Type u → Type u}
  [∀ X, UCMRA (GF X)] {e : Exp} {φ : Val → Prop}

/-! ## From the empty heap and the free registries -/

variable {H : Type} [TokenIn H G]

section
variable {U : Type u → Type u} [InvIn GF U]

/-- **Adequacy from the empty heap and the free registries.** When the first-order ghost state
`G` has the registry algebra as a component, a closed judgment at the level `b` proved from the
free registries `tokFree []`, at the decoder of the instance `LabelGS`, with a pure postcondition
`φ`, is adequate for the run of `e` from the empty heap: the initial base
`heapInit (heapOf default) [] (BaseIn.inj (RegCam.free []))` owns the authority of the empty
heap and the free registries (`ownBase_heapInit_tokFree`, `pwpAt_adequacy_init`). -/
theorem pwpAt_adequacy_tokFree [LabelGS I (HeapCam Loc (Option Val) × G) GF U] {b : I}
    (h : (tokFree [] : IProp I (HeapCam Loc (Option Val) × G) GF) ⊢
      pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  refine pwpAt_adequacy_init (I := I) (B := HeapCam Loc (Option Val) × G) (GF := GF) (b := b)
    (heapInit_tokFree_valid (H := H) (heapOf default) []) ?_ es' σ' hsteps
  refine (ownBase_heapInit_tokFree List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -, Hfree⟩
  imodintro
  isplitl [Hσ]
  · iexact Hσ
  · iapply h $$ Hfree

/-- **Adequacy from the empty heap and the authority of the registry `0`**: `pwpAt_adequacy_tokFree`
with the registry `0` taken from the free ones (`TokenG.tokFree_take`), for a program with one
library of tokens. -/
theorem pwpAt_adequacy_tokAuth [LabelGS I (HeapCam Loc (Option Val) × G) GF U] {b : I}
    (h : (tokAuth 0 [] : IProp I (HeapCam Loc (Option Val) × G) GF) ⊢
      pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  pwpAt_adequacy_tokFree (H := H)
    ((TokenG.tokFree_take (H := H) List.not_mem_nil).trans (sep_elim_right.trans h)) es' σ' hsteps

end

section NoLabels
variable [InvIn GF NoLabels]

/-- **Adequacy from the empty heap and the free registries, with no names**:
`pwpAt_adequacy_tokFree` for a judgment proved for every instance `LabelGS` at no names (at the
instance `⟨noLabelDec⟩`). -/
theorem pwpAt_adequacy_tokFree_noLabels {b : I}
    (h : ∀ [LabelGS I (HeapCam Loc (Option Val) × G) GF NoLabels],
      (tokFree [] : IProp I (HeapCam Loc (Option Val) × G) GF) ⊢
        pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : LabelGS I (HeapCam Loc (Option Val) × G) GF NoLabels := ⟨noLabelDec⟩
  pwpAt_adequacy_tokFree (H := H) h es' σ' hsteps

/-- **Adequacy from the empty heap and the authority of the registry `0`, with no names**:
`pwpAt_adequacy_tokAuth` for a judgment proved for every instance `LabelGS` at no names (at the
instance `⟨noLabelDec⟩`). -/
theorem pwpAt_adequacy_tokAuth_noLabels {b : I}
    (h : ∀ [LabelGS I (HeapCam Loc (Option Val) × G) GF NoLabels],
      (tokAuth 0 [] : IProp I (HeapCam Loc (Option Val) × G) GF) ⊢
        pwpAt b ∅ ⊥ (cut b) e fun v => iprop(⌜φ v⌝))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : LabelGS I (HeapCam Loc (Option Val) × G) GF NoLabels := ⟨noLabelDec⟩
  pwpAt_adequacy_tokAuth (H := H) h es' σ' hsteps

end NoLabels

end NoStepIndex

end

end
