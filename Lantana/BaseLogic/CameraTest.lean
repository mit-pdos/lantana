/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Algebra.Bank
public import Lantana.Algebra.BCred
public import Lantana.BaseLogic.Obligation
public import Lantana.BaseLogic.GhostMapP
public import Lantana.BaseLogic.MonoListP
public import Lantana.BaseLogic.LockLevel
public import Lantana.BaseLogic.Model.ModelHistory
public import Lantana.BaseLogic.Model.OWit
public import Lantana.BaseLogic.Model.OForest
public import NoStepIndex.Ghost.Lib.GhostMap
public import NoStepIndex.Ghost.Lib.MonoNat

/-! # The cameras of the obligation model in one ghost signature

`ModelG Idx` holds every camera that the obligation model places in the ghost state (the ghost
maps of obligations, witnesses, the forest and the fairness records, the bound and the bank of
fuel, the credits, the model history, the counts of the fairness assumptions) and the lock
levels; `modelSig Idx` is the closed world signature over it, at the rank order `ULift.{2} Nat`.
It is a definition and its instances are stated at `(modelSig Idx).G` and `modelSig Idx`, so
that the instances over a world signature `GF` apply at it; every `ElemG` is found by instance
search, and the ghost-state classes of the model (`OSatGpreS`, `OWitGpreS`, `MHistGpreS`,
`OForestGpreS`) are built from them. A test, imported by no aggregator. -/

@[expose] public noncomputable section

namespace Lantana.CameraTest

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana.Model
open scoped Lantana.MonoListP

/-- The ghost map from `K` to `V` over the finite maps `H`, as a camera. -/
abbrev MapR (K V : Type) (H : Type → Type) [Std.LawfulFiniteMap H K] :=
  HeapView K (Agree (DiscreteO V)) H

/-- The cameras of the obligation model and the lock levels. The cameras in `Type` and
`Type 1` are lifted to `Type 2`, the universe of fuel. -/
def ModelG (Idx : Type) : GSig.{2} := fun
  | 0 => ⟨ULift.{2} (MapR OblId Bool OblMap)⟩
  | 1 => ⟨ULift.{2} (MapR OblId OblNames OblMap)⟩
  | 2 => ⟨Agree (DiscreteO Fuel)⟩
  | 3 => ⟨Bank Fuel⟩
  | 4 => ⟨ULift.{2} (MapR OblId GName OblMap)⟩
  | 5 => ⟨BCred Fuel⟩
  | 6 => ⟨ULift.{2} (MapR Parent OblIds ParentMap)⟩
  | 7 => ⟨ULift.{2} (MapR ThreadId ThreadStatus ThreadMap)⟩
  | 8 => ⟨ULift.{2} (MapR ThreadId OblIds ThreadMap)⟩
  | 9 => ⟨MonoList (DiscreteO MEvent)⟩
  | 10 => ⟨ULift.{2} (MapR FairWitId (Idx × Nat) FairWitMap)⟩
  | 11 => ⟨ULift.{2} (Idx → MonoNat)⟩
  | 12 => ⟨ULift.{2} LockLevelR⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The closed world signature of the cameras, with the rank order `ULift.{2} Nat` and no
application labels. -/
def modelSig (Idx : Type) : WorldSig.{2} where
  I := ULift.{2} Nat
  G := ModelG Idx
  U := fun _ => PEmpty

variable {Idx : Type}

instance : GhostMapG (modelSig Idx).G OblId Bool OblMap := ⟨ElemG.ofEqLift 0 rfl⟩
instance : GhostMapG (modelSig Idx).G OblId OblNames OblMap := ⟨ElemG.ofEqLift 1 rfl⟩
instance : NoStepIndex.ElemG (modelSig Idx).G (Agree (DiscreteO Fuel)) := ElemG.ofEq 2 rfl
instance : NoStepIndex.ElemG (modelSig Idx).G (Bank Fuel) := ElemG.ofEq 3 rfl
instance : GhostMapG (modelSig Idx).G OblId GName OblMap := ⟨ElemG.ofEqLift 4 rfl⟩
instance : NoStepIndex.ElemG (modelSig Idx).G (BCred Fuel) := ElemG.ofEq 5 rfl
instance : GhostMapG (modelSig Idx).G Parent OblIds ParentMap := ⟨ElemG.ofEqLift 6 rfl⟩
instance : GhostMapG (modelSig Idx).G ThreadId ThreadStatus ThreadMap := ⟨ElemG.ofEqLift 7 rfl⟩
instance : GhostMapG (modelSig Idx).G ThreadId OblIds ThreadMap := ⟨ElemG.ofEqLift 8 rfl⟩
instance : MonoListPG (modelSig Idx) MEvent := ⟨ElemG.ofEq 9 rfl⟩
instance : GhostMapG (modelSig Idx).G FairWitId (Idx × Nat) FairWitMap := ⟨ElemG.ofEqLift 10 rfl⟩
instance : NoStepIndex.ElemG (modelSig Idx).G (Idx → MonoNat) := ElemG.ofEqLift 11 rfl
instance : LockLevelG (modelSig Idx) := ⟨ElemG.ofEqLift 12 rfl⟩

/-! ## The ghost-state classes of the model, from the instances above -/

instance : OSatGpreS (modelSig Idx) where
  boundG := inferInstance
  bankG := inferInstance

instance : OWitGpreS (modelSig Idx) where
  credG := inferInstance

instance : MHistGpreS (modelSig Idx) := inferInstance

instance : OForestGpreS (modelSig Idx) := {}

/-- The obligations, the witnesses, the forest and the model history are allocated from nothing
at the closed world. -/
example (n : Nat) (crashed : ThreadId → Prop) :
    ⊢@{IProp (modelSig Idx)} |==> ∃ _ : OSatGS (modelSig Idx), osat ∅ ∗
      (∃ _ : OWitGS (modelSig Idx), owit ∅) ∗
      (∃ _ : OForestGS (modelSig Idx), oforest ∅ 0 crashed) ∗
      ∃ _ : MHistGS (modelSig Idx), modelHistoryInterp [(n, ∅)] 0 n ∅ := by
  imod osat_alloc (GF := modelSig Idx) with ⟨%hO, Ho⟩
  imod owit_alloc (GF := modelSig Idx) with ⟨%hW, Hw⟩
  imod oforest_alloc (GF := modelSig Idx) crashed with ⟨%hF, Hf⟩
  imod modelHistoryInterp_init (GF := modelSig Idx) n ∅ with ⟨%hH, Hh⟩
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

/-! ## Each camera is found by instance search -/

example : ElemG (modelSig Idx) (MapR OblId Bool OblMap) := inferInstance
example : ElemG (modelSig Idx) (MapR OblId OblNames OblMap) := inferInstance
example : ElemG (modelSig Idx) (Agree (DiscreteO Fuel)) := inferInstance
example : ElemG (modelSig Idx) (Bank Fuel) := inferInstance
example : ElemG (modelSig Idx) (MapR OblId GName OblMap) := inferInstance
example : ElemG (modelSig Idx) (BCred Fuel) := inferInstance
example : ElemG (modelSig Idx) (MapR Parent OblIds ParentMap) := inferInstance
example : ElemG (modelSig Idx) (MapR ThreadId ThreadStatus ThreadMap) := inferInstance
example : ElemG (modelSig Idx) (MapR ThreadId OblIds ThreadMap) := inferInstance
example : ElemG (modelSig Idx) (MonoList (DiscreteO MEvent)) := inferInstance
example : ElemG (modelSig Idx) (MapR FairWitId (Idx × Nat) FairWitMap) := inferInstance
example : ElemG (modelSig Idx) (Idx → MonoNat) := inferInstance
example : ElemG (modelSig Idx) LockLevelR := inferInstance

/-! ## Ownership at the closed world -/

/-- A ghost map of obligations, the history, a lock level and an agreement on fuel are
allocated in `IProp (modelSig Idx)`. -/
example (f : Fuel) (ℓ : Layer) :
    ⊢@{IProp (modelSig Idx)} |==> ∃ γs γh γl γf,
      (γs ↪●MAP (∅ : OblMap Bool)) ∗ (γh ↪●MLP ([] : List MEvent)) ∗ lockLevel γl (.own 1) ℓ ∗
        iOwn γf (toAgree (⟨f⟩ : DiscreteO Fuel)) := by
  imod ghost_map_alloc_empty (K := OblId) (V := Bool) with ⟨%γs, Hs⟩
  imod MonoListP.own_alloc ([] : List MEvent) with ⟨%γh, Hh, -⟩
  imod lockLevel_alloc ℓ with ⟨%γl, Hl⟩
  imod iOwn_alloc (toAgree (⟨f⟩ : DiscreteO Fuel)) Agree.toAgree_valid with ⟨%γf, Hf⟩
  imodintro
  iexists γs, γh, γl, γf
  iframe

/-- They have the least rank. -/
example (γs γh γl γf : GName) (ℓ : Layer) (f : Fuel) :
    HasRank (iprop((γs ↪●MAP (∅ : OblMap Bool)) ∗ (γh ↪●MLP ([] : List MEvent)) ∗
      lockLevel γl (.own 1) ℓ ∗ iOwn γf (toAgree (⟨f⟩ : DiscreteO Fuel))) :
        IProp (modelSig Idx)) Rank.zero :=
  inferInstance

/-- Two agreements on fuel at one name agree. -/
example (γ : GName) (f g : Fuel) :
    iOwn γ (toAgree (⟨f⟩ : DiscreteO Fuel)) ∗ iOwn γ (toAgree (⟨g⟩ : DiscreteO Fuel))
      ⊢@{IProp (modelSig Idx)} ⌜f = g⌝ := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  ipureintro
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h)

/-- An instance of a class over the world signature, found at the closed world. -/
example (γ : GName) (l : List MEvent) : Persistent (γ ↪◯MLP l : IProp (modelSig Idx)) :=
  inferInstance

/-! ## Ranks at the closed world

The rank order of `modelSig Idx` is `ULift.{2} Nat` behind the definition `modelSig`, so the
instances of `ULift Nat` for numerals, comparisons and maxima are restated at it. -/

instance (n : Nat) : OfNat (modelSig Idx).I n := instOfNatULiftNat n

instance (a b : (modelSig Idx).I) : Decidable (a < b) := instDecidableLtULiftNat a b

instance (a b : (modelSig Idx).I) : Decidable (a ≤ b) := instDecidableLeULiftNat a b

/-- The maximum computed has the type `(modelSig Idx).I`, not `ULift Nat`: instance search does
not unfold `modelSig` when it assigns the output. -/
instance (priority := default + 1) (a b : (modelSig Idx).I) :
    RankEq (Rank.max a b)
      (OfNat.ofNat (Nat.max (ULift.down a) (ULift.down b)) : (modelSig Idx).I) :=
  RankEq.max_ulift_nat a b

example : (Rank.succ 2 : (modelSig Empty).I) < 4 ∧ ¬(5 : (modelSig Empty).I) ≤ 4 := by decide

/-- A maximum of ranks is computed and compared by `decide`. -/
example (P Q : IProp (modelSig Empty)) [HasRank P 1] [HasRank Q 3] :
    HasRank iprop(P ∗ Q) 3 :=
  inferInstance

example (P Q : IProp (modelSig Empty)) [HasRank P 1] [HasRank Q 3] : Fits 5 iprop(P ∗ Q) :=
  HasRank.fits_of_le (by decide)

end Lantana.CameraTest

end
