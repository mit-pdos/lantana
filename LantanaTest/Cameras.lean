/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! # The closed world of the tests

`modelG Idx Expr State Event` holds every camera of the obligation model, the lock levels, the
tokens of cancelable invariants and the registry and history of the language `Expr State Event`;
`modelSig` is the closed world signature over it, at the rank order `ULift.{2} Nat`, with every
`ElemG`, the ghost-state classes of the model and of the registry, and the full invariant state
`invGS`. The tests that need a concrete world import this file. -/

@[expose] public noncomputable section

namespace LantanaTest.Cameras

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open scoped Lantana.MonoListP

/-- The ghost map from `K` to `V` over the finite maps `H`, as a camera. -/
abbrev MapR (K V : Type) (H : Type → Type) [Std.LawfulFiniteMap H K] :=
  HeapView K (Agree (DiscreteO V)) H

/-- The cameras of the obligation model, the lock levels, the tokens of cancelable invariants
and the registry and history of a language. The cameras in `Type` and `Type 1` are lifted to
`Type 2`, the universe of fuel. -/
def modelG (Idx Expr State Event : Type) : GSig.{2} := fun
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
  | 13 => ⟨ULift.{2} Qp⟩
  | 14 => ⟨MonoList (DiscreteO (Nat × RegEntry (ULift.{2} Nat) (EventCfg Expr State Event)))⟩
  | 15 => ⟨ULift.{2} (MonoList (DiscreteO (HistEntry Expr State Event)))⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The closed world signature of the cameras, with the rank order `ULift.{2} Nat` and no
application labels. -/
def modelSig (Idx Expr State Event : Type) : WorldSig.{2} where
  I := ULift.{2} Nat
  G := modelG Idx Expr State Event
  U := fun _ => PEmpty

variable {Idx Expr State Event : Type}

/-- The world signature, abbreviated in the instances. -/
local notation "W" => modelSig Idx Expr State Event

instance : GhostMapG (W).G OblId Bool OblMap := ⟨ElemG.ofEqLift 0 rfl⟩
instance : GhostMapG (W).G OblId OblNames OblMap := ⟨ElemG.ofEqLift 1 rfl⟩
instance : NoStepIndex.ElemG (W).G (Agree (DiscreteO Fuel)) := ElemG.ofEq 2 rfl
instance : NoStepIndex.ElemG (W).G (Bank Fuel) := ElemG.ofEq 3 rfl
instance : GhostMapG (W).G OblId GName OblMap := ⟨ElemG.ofEqLift 4 rfl⟩
instance : NoStepIndex.ElemG (W).G (BCred Fuel) := ElemG.ofEq 5 rfl
instance : GhostMapG (W).G Parent OblIds ParentMap := ⟨ElemG.ofEqLift 6 rfl⟩
instance : GhostMapG (W).G ThreadId ThreadStatus ThreadMap := ⟨ElemG.ofEqLift 7 rfl⟩
instance : GhostMapG (W).G ThreadId OblIds ThreadMap := ⟨ElemG.ofEqLift 8 rfl⟩
instance : MonoListPG W MEvent := ⟨ElemG.ofEq 9 rfl⟩
instance : GhostMapG (W).G FairWitId (Idx × Nat) FairWitMap := ⟨ElemG.ofEqLift 10 rfl⟩
instance : NoStepIndex.ElemG (W).G (Idx → MonoNat) := ElemG.ofEqLift 11 rfl
instance : LockLevelG W := ⟨ElemG.ofEqLift 12 rfl⟩
instance : CInvG W := ⟨ElemG.ofEqLift 13 rfl⟩
instance : MonoListG (W).G (Nat × RegEntry (W).I (EventCfg Expr State Event)) := ⟨ElemG.ofEq 14 rfl⟩
instance : MonoListG (W).G (HistEntry Expr State Event) := ⟨ElemG.ofEqLift 15 rfl⟩

/-! ## The ghost-state classes of the model and of the registry, from the instances above -/

instance : OSatGpreS W where
  boundG := inferInstance
  bankG := inferInstance

instance : OWitGpreS W where
  credG := inferInstance

instance : MHistGpreS W := inferInstance

instance : OForestGpreS W := {}

instance : OFairGpreS Idx W where
  witG := inferInstance
  recordG := inferInstance
  countsG := inferInstance

instance : ModelGpreS Idx W := {}

instance : RegGpreS Expr State Event W := {}

/-! ## The invariant state -/

/-- No application labels: the empty interpretation. -/
def interp₀ : (r : (W).I) → (W).U (Carrier (GRes (W).G) (W).U r) → IProp W :=
  fun _ u => nomatch u

instance : Stratified (interp₀ (Idx := Idx) (Expr := Expr) (State := State) (Event := Event)) :=
  ⟨fun _ u => nomatch u⟩

/-- The full invariant state. At a low priority, so that the invariant state of a `ModelGS` in
context is found first. -/
@[reducible] instance (priority := low) invGS : InvGS W := InvGS.full interp₀

example : FullDomain W := inferInstance

/-- The obligations, the witnesses, the forest and the model history are allocated from nothing
at the closed world. -/
example (n : Nat) (crashed : ThreadId → Prop) :
    ⊢@{IProp W} |==> ∃ _ : OSatGS W, osat ∅ ∗
      (∃ _ : OWitGS W, owit ∅) ∗
      (∃ _ : OForestGS W, oforest ∅ 0 crashed) ∗
      ∃ _ : MHistGS W, modelHistoryInterp [(n, ∅)] 0 n ∅ := by
  imod osat_alloc (GF := W) with ⟨%hO, Ho⟩
  imod owit_alloc (GF := W) with ⟨%hW, Hw⟩
  imod oforest_alloc (GF := W) crashed with ⟨%hF, Hf⟩
  imod modelHistoryInterp_init (GF := W) n ∅ with ⟨%hH, Hh⟩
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

example : ElemG W (MapR OblId Bool OblMap) := inferInstance
example : ElemG W (MapR OblId OblNames OblMap) := inferInstance
example : ElemG W (Agree (DiscreteO Fuel)) := inferInstance
example : ElemG W (Bank Fuel) := inferInstance
example : ElemG W (MapR OblId GName OblMap) := inferInstance
example : ElemG W (BCred Fuel) := inferInstance
example : ElemG W (MapR Parent OblIds ParentMap) := inferInstance
example : ElemG W (MapR ThreadId ThreadStatus ThreadMap) := inferInstance
example : ElemG W (MapR ThreadId OblIds ThreadMap) := inferInstance
example : ElemG W (MonoList (DiscreteO MEvent)) := inferInstance
example : ElemG W (MapR FairWitId (Idx × Nat) FairWitMap) := inferInstance
example : ElemG W (Idx → MonoNat) := inferInstance
example : ElemG W LockLevelR := inferInstance
example : ElemG W Qp := inferInstance
example : ElemG W (MonoList (DiscreteO (Nat × RegEntry (W).I (EventCfg Expr State Event)))) :=
  inferInstance
example : ElemG W (MonoList (DiscreteO (HistEntry Expr State Event))) := inferInstance

/-! ## Ownership at the closed world -/

/-- A ghost map of obligations, the history, a lock level and an agreement on fuel are
allocated in `IProp W`. -/
example (f : Fuel) (ℓ : Layer) :
    ⊢@{IProp W} |==> ∃ γs γh γl γf,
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
example (γ : GName) (l : List MEvent) : Persistent (γ ↪◯MLP l : IProp W) :=
  inferInstance

/-! ## Ranks at the closed world

The rank order of `modelSig` is `ULift.{2} Nat` behind the definition `modelSig`, so the
instances of `ULift Nat` for numerals, comparisons and maxima are restated at it. -/

instance (n : Nat) : OfNat (W).I n := instOfNatULiftNat n

instance (a b : (W).I) : Decidable (a < b) := instDecidableLtULiftNat a b

instance (a b : (W).I) : Decidable (a ≤ b) := instDecidableLeULiftNat a b

/-- The maximum computed has the rank type of the world, not `ULift Nat`: instance search does
not unfold `modelSig` when it assigns the output. -/
instance (priority := default + 1) (a b : (W).I) :
    RankEq (Rank.max a b) (OfNat.ofNat (Nat.max (ULift.down a) (ULift.down b)) : (W).I) :=
  RankEq.max_ulift_nat a b

example : (Rank.succ 2 : (modelSig Empty Empty Empty Empty).I) < 4 ∧
    ¬(5 : (modelSig Empty Empty Empty Empty).I) ≤ 4 := by
  decide

/-- A maximum of ranks is computed and compared by `decide`. -/
example (P Q : IProp W) [HasRank P 1] [HasRank Q 3] : HasRank iprop(P ∗ Q) 3 :=
  inferInstance

example (P Q : IProp (modelSig Empty Empty Empty Empty)) [HasRank P 1] [HasRank Q 3] :
    Fits 5 iprop(P ∗ Q) :=
  HasRank.fits_of_le (by decide)

end LantanaTest.Cameras

end
