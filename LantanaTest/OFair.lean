/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the ghost state of fairness witnesses: a closed world with the ghost state of
obligations (slots 0–3), of witnesses (slots 4–5, shared with fairness witnesses), the map of
assumptions (slot 6, assumptions indexed by `Nat`) and the map of granted witnesses (slot 7); the
allocation of `ofair`, a round that adds a witness, a move of each kind, and one round of the
induction package. -/

namespace LantanaTest.OFair

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model
open Fairness.FairnessAssumption (CounterMove)
open scoped Lantana.Measure

noncomputable def TestGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨ULiftOF (constOF (HeapView Oid (Agree (DiscreteO Bool)) OidMap))⟩
  | 1 => ⟨ULiftOF (constOF (HeapView Oid (Agree (DiscreteO OblNames)) OidMap))⟩
  | 2 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 3 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 4 => ⟨ULiftOF (constOF (HeapView Oid (Agree (DiscreteO GName)) OidMap))⟩
  | 5 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 6 => ⟨ULiftOF (constOF (HeapView Oid (Agree (DiscreteO Nat)) OidMap))⟩
  | 7 => ⟨ULiftOF (constOF (HeapView Oid (Agree (DiscreteO Unit)) OidMap))⟩
  | _ => ⟨constOFU Unit⟩

noncomputable instance : OSatGpreS TestGF where
  stateG := ⟨ElemG.ofEqLift 0 (by unfold TestGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 1 (by unfold TestGF; rfl)⟩
  boundG := (ElemG.ofEq 2 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 3 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

noncomputable instance : OWitGpreS TestGF where
  namesG := ⟨ElemG.ofEqLift 4 (by unfold TestGF; rfl)⟩
  credG := (ElemG.ofEq 5 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

noncomputable instance : OFairGpreS Nat TestGF where
  witG := inferInstance
  idxG := ⟨ElemG.ofEqLift 6 (by unfold TestGF; rfl)⟩
  grantedG := ⟨ElemG.ofEqLift 7 (by unfold TestGF; rfl)⟩

example : ⊢@{IProp TestGF} |==> ∃ _ : OFairGS Nat TestGF,
    ofair (∅ : OidMap (Nat × FairWitness)) :=
  ofair_alloc

/-- A step of a map with one witness at id `0`. -/
theorem move_single {mv : Nat → CounterMove} {f : Nat} {w₁ w₂ : FairWitness}
    (h : w₁.Move (mv f) w₂) :
    FairWitnesses.Move mv (insert ∅ 0 (f, w₁)) (insert ∅ 0 (f, w₂)) := by
  refine mapForall2_intro fun k => ?_
  by_cases hk : 0 = k
  · subst hk
    exact .inr ⟨_, _, get?_insert_eq rfl, get?_insert_eq rfl, rfl, h⟩
  · exact .inl ⟨by rw [get?_insert_ne hk, get?_empty], by rw [get?_insert_ne hk, get?_empty]⟩

section

variable [OFairGS Nat TestGF]

/-- A user round adds a witness of the assumption `2` at id `0`, with bound `3`. -/
example : ofair (∅ : OidMap (Nat × FairWitness)) ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (2, .waiting 3)) ∗ OFair.wit 0 2 ∗ ∃ b : Nat, OFair.bound 0 b) := by
  have hext : FairWitnesses.Extends (insert ∅ 0 2) ∅
      (insert ∅ 0 (2, .waiting 3) : OidMap (Nat × FairWitness)) := by
    refine ⟨fun k hk => ?_, fun k f hk => ?_⟩
    · have hk0 : 0 ≠ k := by rintro rfl; rw [get?_insert_eq rfl] at hk; cases hk
      rw [get?_insert_ne hk0, get?_empty]
    · by_cases hk0 : 0 = k
      · subst hk0
        rw [get?_insert_eq rfl] at hk
        cases hk
        exact ⟨get?_empty 0, 3, get?_insert_eq rfl⟩
      · rw [get?_insert_ne hk0, get?_empty] at hk
        cases hk
  iintro H
  imod ofair_extends hext $$ H with ⟨H, HB⟩
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HB with ⟨⟨#Hw, #Hb⟩, -⟩
  imodintro
  iframe H Hw Hb

/-- A drop gives a credit and lowers the bound. -/
example : ofair (insert ∅ 0 (0, .waiting 3) : OidMap (Nat × FairWitness)) ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (0, .waiting 2)) ∗ OFair.cred 0 1) := by
  iintro H
  imod ofair_move (mv := fun _ => .drop)
    (move_single (w₁ := .waiting 3) (w₂ := .waiting 2) (show 2 < 3 by omega)) $$ H
    with ⟨H, HO⟩
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HO with ⟨HO, -⟩
  imodintro
  iframe H
  iexact HO

/-- A reset grants the witness. -/
example : ofair (insert ∅ 0 (0, .waiting 3) : OidMap (Nat × FairWitness)) ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (0, .granted)) ∗ OFair.granted 0) := by
  iintro H
  imod ofair_move (mv := fun _ => .reset)
    (move_single (w₁ := .waiting 3) (w₂ := .granted) trivial) $$ H with ⟨H, HO⟩
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HO with ⟨#HO, -⟩
  imodintro
  iframe H
  iexact HO

/-- A stay keeps the witness. -/
example : ofair (insert ∅ 0 (0, .waiting 3) : OidMap (Nat × FairWitness)) ⊢@{IProp TestGF}
    |==> ofair (insert ∅ 0 (0, .waiting 3)) := by
  iintro H
  imod ofair_move (mv := fun _ => .stay)
    (move_single (w₁ := .waiting 3) (w₂ := .waiting 3) (Nat.le_refl 3)) $$ H with ⟨H, -⟩
  imodintro
  iexact H

/-- A granted witness stays granted, whatever the move. -/
example : ofair (insert ∅ 0 (0, .granted) : OidMap (Nat × FairWitness)) ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (0, .granted)) ∗ OFair.granted 0) := by
  iintro H
  imod ofair_move (mv := fun _ => .drop)
    (move_single (w₁ := .granted) (w₂ := .granted) trivial) $$ H with ⟨H, HO⟩
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HO with ⟨#HO, -⟩
  imodintro
  iframe H
  iexact HO

/-- One round of the induction package: deposit a fuel at any layer, spend a credit, get the
fuel back. -/
example [OSatGS TestGF] (k g : Oid) (ℓ : Layer) (μ : Measure) :
    (∃ b : Nat, OFair.bound k b) ∗ OPreds.oblFuel g ℓ (μ * ▽) ∗ OFair.cred k 1 ⊢@{IProp TestGF}
      |==> ∃ α, OFair.fuels k α (insert ∅ g (ℓ, μ)) ∗ OPreds.oblFuel g ℓ μ := by
  iintro ⟨Hb, Hf, Hc⟩
  icases OFair.fuels_init k $$ Hb with ⟨%α, HF⟩
  imod OFair.fuels_add k α ∅ g ℓ μ $$ HF Hf with HF
  imod OFair.fuels_decr k α _ $$ HF Hc with ⟨%α₀, -, HF, HC⟩
  icases (BigSepM.bigSepM_insert (get?_empty g)).1 $$ HC with ⟨HC, -⟩
  imodintro
  iexists α₀
  iframe HF
  iexact HC

end

/-! The main theorems depend only on the standard axioms. -/

/--
info: 'Lantana.Model.ofair_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofair_extends

/--
info: 'Lantana.Model.ofair_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofair_move

/--
info: 'Lantana.Model.ofair_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofair_alloc

/--
info: 'Lantana.Model.OFair.fuels_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OFair.fuels_add

/--
info: 'Lantana.Model.OFair.fuels_decr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OFair.fuels_decr

/--
info: 'Lantana.Model.FairInvLb.exists_move' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairInvLb.exists_move

/--
info: 'Lantana.Model.FairInvLb.exists_extends' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FairInvLb.exists_extends

end LantanaTest.OFair
