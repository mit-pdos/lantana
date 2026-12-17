/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic
public import Lantana.Trace
public import Lantana.Trace.Cameras

/-! # The closed world of the tests

`modelSig Idx Expr State Event` is the closed world (`WorldSig.closed`) of the cameras of the
temporal layer of the language `Expr State Event` (`temporalG`, `Lantana/Trace/Cameras.lean`)
and of `modelG`, the lock levels and the tokens of cancelable invariants, with every `ElemG` and
the ghost-state classes of the model and of the registry. The tests that need a concrete world
import this file. -/

@[expose] public noncomputable section

namespace LantanaTest.Trace.Cameras

open Iris Iris.BI Iris.ProofMode Lantana Lantana.Model

/-- The cameras of the tests after those of the temporal layer: the lock levels (slot 14) and
the tokens of cancelable invariants (15), lifted to `Type 2`, the universe of fuel. -/
def modelG : GSig.{2} := fun
  | 14 => ⟨ULift.{2} LockLevelR⟩
  | 15 => ⟨ULift.{2} Qp⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The closed world of the cameras. -/
abbrev modelSig (Idx Expr State Event : Type) : WorldSig.{1} :=
  WorldSig.closed (temporalG Idx Expr State Event modelG)

variable {Idx Expr State Event : Type}

/-- The world signature, abbreviated in the instances. -/
local notation "W" => modelSig Idx Expr State Event

instance : LockLevelG W := ⟨ElemG.ofEqLift 14 rfl⟩
instance : CInvG W := ⟨ElemG.ofEqLift 15 rfl⟩

/-! ## The interpretation is the closed world's -/

example : InvGS W := inferInstance

/-- The obligations, the witnesses, the forest and the model history are allocated from nothing
at the closed world. -/
example (n : Nat) (crashed : ThreadId → Prop) :
    ⊢@{IProp W} |==> ∃ _ : OSatGS W, osat ∅ ∗
      (∃ _ : OWitGS W, owit ∅) ∗
      (∃ _ : OForestGS W, oforest ∅ 0 crashed) ∗
      ∃ _ : MHistGS W, modelHistoryInterp [(n, ∅)] 0 n ∅ := by
  imod osat_alloc with ⟨%hO, Ho⟩
  imod owit_alloc with ⟨%hW, Hw⟩
  imod oforest_alloc crashed with ⟨%hF, Hf⟩
  imod modelHistoryInterp_init n ∅ with ⟨%hH, Hh⟩
  imodintro
  iexists hO
  iframe Ho
  isplitl [Hw]
  · iexists hW
    iexact Hw
  isplitl [Hf]
  · iexists hF
    iexact Hf
  iexists hH
  iexact Hh

/-! ## The classes of the temporal layer and each camera are found by instance search -/

example : OSatGpreS W := inferInstance
example : OWitGpreS W := inferInstance
example : MHistGpreS W := inferInstance
example : OForestGpreS W := inferInstance
example : OFairGpreS Idx W := inferInstance
example : ModelGpreS Idx W := inferInstance
example : RegGpreS Expr State Event W := inferInstance
example : TemporalGpreS Idx Expr State Event W := inferInstance
example : GhostMapG W OblId Bool OblMap := inferInstance
example : GhostMapG W OblId OblNames OblMap := inferInstance
example : ElemG W (Agree (DiscreteO Fuel)) := inferInstance
example : ElemG W (Bank Fuel) := inferInstance
example : GhostMapG W OblId GName OblMap := inferInstance
example : ElemG W (BCred Fuel) := inferInstance
example : GhostMapG W Parent OblIds ParentMap := inferInstance
example : GhostMapG W ThreadId ThreadStatus ThreadMap := inferInstance
example : GhostMapG W ThreadId OblIds ThreadMap := inferInstance
example : MonoListG W MEvent := inferInstance
example : GhostMapG W FairWitId (Idx × Nat) FairWitMap := inferInstance
example : ElemG W (Idx → MonoNat) := inferInstance
example : MonoListG W (Nat × RegEntry (W).I (EventCfg Expr State Event)) := inferInstance
example : MonoListG W (HistEntry Expr State Event) := inferInstance
example : ElemG W LockLevelR := inferInstance
example : ElemG W Qp := inferInstance

/-! ## Ownership at the closed world -/

/-- A ghost map of obligations, the history, a lock level and an agreement on fuel are
allocated in `IProp W`. -/
example (f : Fuel) (ℓ : Layer) :
    ⊢@{IProp W} |==> ∃ γs γh γl γf,
      (γs ↪●MAP (∅ : OblMap Bool)) ∗ (γh ↪●ML ([] : List MEvent)) ∗ lockLevel γl (.own 1) ℓ ∗
        iOwn γf (toAgree (⟨f⟩ : DiscreteO Fuel)) := by
  imod ghost_map_alloc_empty (K := OblId) (V := Bool) with ⟨%γs, Hs⟩
  imod MonoList.own_alloc ([] : List MEvent) with ⟨%γh, Hh, -⟩
  imod lockLevel_alloc ℓ with ⟨%γl, Hl⟩
  imod iOwn_alloc (toAgree (⟨f⟩ : DiscreteO Fuel)) Agree.toAgree_valid with ⟨%γf, Hf⟩
  imodintro
  iexists γs, γh, γl, γf
  iframe

/-- They have the least rank. -/
example (γs γh γl γf : GName) (ℓ : Layer) (f : Fuel) :
    HasRank (iprop((γs ↪●MAP (∅ : OblMap Bool)) ∗ (γh ↪●ML ([] : List MEvent)) ∗
      lockLevel γl (.own 1) ℓ ∗ iOwn γf (toAgree (⟨f⟩ : DiscreteO Fuel))) : IProp W) Rank.zero :=
  inferInstance

/-- Two agreements on fuel at one name agree. -/
example (γ : GName) (f g : Fuel) :
    iOwn γ (toAgree (⟨f⟩ : DiscreteO Fuel)) ∗ iOwn γ (toAgree (⟨g⟩ : DiscreteO Fuel))
      ⊢@{IProp W} ⌜f = g⌝ := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  ipureintro
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h)

/-- An instance of a class over the world signature, found at the closed world. -/
example (γ : GName) (l : List MEvent) : Persistent (γ ↪◯ML l : IProp W) :=
  inferInstance

/-! ## Ranks at the closed world

The ranks are those of every closed world (`WorldSig.closed`): the ordinals, with numerals
compared by `rank_decide`. -/

example : (Rank.succ 2 : (modelSig Empty Empty Empty Empty).I) < 4 ∧
    ¬(5 : (modelSig Empty Empty Empty Empty).I) ≤ 4 := by
  rank_decide

/-- A maximum of numerals is computed by instance search, and compared by `rank_decide`. -/
example (P Q : IProp W) [HasRank P 1] [HasRank Q 3] : HasRank iprop(P ∗ Q) 3 :=
  inferInstance

example (P Q : IProp (modelSig Empty Empty Empty Empty)) [HasRank P 1] [HasRank Q 3] :
    Fits 5 iprop(P ∗ Q) :=
  HasRank.fits_of_le (by rank_decide)

end LantanaTest.Trace.Cameras

end
