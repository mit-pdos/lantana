/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the ghost state of fairness witnesses: a closed world with the ghost state of
obligations (slots 0–3), of witnesses (slots 4–5, shared with fairness witnesses), the records of
the fairness witnesses (slot 6, assumptions indexed by `Nat`) and the counts of the assumptions
(slot 7); the allocation of `ofair` with the initial counts, a round that adds a witness at the
count its allocator holds, one count out of the initial counts and back, a drop whose outcome is
a credit for a thread that holds the count, a reset that increments the presented count, and one
round of the induction package. -/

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
  | 6 => ⟨ULiftOF (constOF (HeapView FairWitnessId (Agree (DiscreteO (Nat × Nat))) FairWitnessMap))⟩
  | 7 => ⟨ULiftOF (constOF (Nat → MonoNat))⟩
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
  recordG := ⟨ElemG.ofEqLift 6 (by unfold TestGF; rfl)⟩
  countsG := ElemG.ofEqLift 7 (by unfold TestGF; rfl)

/-- Allocation: no witness, and the counts of all assumptions at `0`. -/
example : ⊢@{IProp TestGF} |==> ∃ _ : OFairGS Nat TestGF,
    ofair (∅ : FairWitnessMap (Nat × FairWitness)) ∗ OFair.counts fun _ => some 0 :=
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

/-- A user round that adds one witness of `f` at id `0`, with bound `b`. -/
theorem extends_single (f b : Nat) :
    FairWitnesses.Extends (insert ∅ 0 f) ∅
      (insert ∅ 0 (f, .waiting b) : FairWitnessMap (Nat × FairWitness)) := by
  refine ⟨fun k hk => ?_, fun k f' hk => ?_⟩
  · have hk0 : 0 ≠ k := by rintro rfl; rw [get?_insert_eq rfl] at hk; cases hk
    rw [get?_insert_ne hk0, get?_empty]
  · by_cases hk0 : 0 = k
    · subst hk0
      rw [get?_insert_eq rfl] at hk
      cases hk
      exact ⟨get?_empty 0, b, get?_insert_eq rfl⟩
    · rw [get?_insert_ne hk0, get?_empty] at hk
      cases hk

section

variable [OFairGS Nat TestGF]

/-- A thread that holds the count `e` of the assumption `2` allocates a witness of `2` at id `0`:
the witness is at exactly `e`. -/
example {c : FunMap Nat Nat} {e : Nat} (hc : c 2 = some e) :
    ofair (∅ : FairWitnessMap (Nat × FairWitness)) ∗ OFair.counts c ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (2, .waiting 3)) ∗ OFair.counts c ∗ OFair.wit 0 2 e) := by
  iintro ⟨H, Hc⟩
  ihave #Hg := OFair.counts_granted hc $$ Hc
  ihave HG : [∗map] k ↦ f ∈ (insert ∅ 0 2 : FairWitnessMap Nat), OFair.granted f e $$ [Hg]
  · iapply (BigSepM.bigSepM_insert (get?_empty 0)).mpr
    iframe Hg
    iapply BigSepM.bigSepM_empty.mpr
    iempintro
  imod ofair_extends (extends_single 2 3) (fun _ => e) $$ H HG with ⟨H, HB⟩
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HB with ⟨⟨%e', %he', #Hw⟩, -⟩
  icases OFair.wit_counts_le hc $$ [$Hw $Hc] with %hle
  obtain rfl : e' = e := Nat.le_antisymm hle he'
  imodintro
  iframe H Hc Hw

/-- The count of the assumption `3` out of the initial counts, and back. -/
example : OFair.counts (fun (_ : Nat) => some 0) ⊣⊢@{IProp TestGF}
    OFair.count 3 0 ∗ OFair.counts (delete (fun (_ : Nat) => some 0 : FunMap Nat Nat) 3) :=
  OFair.counts_take rfl

example : OFair.count 3 0 ∗ OFair.counts (delete (fun (_ : Nat) => some 0 : FunMap Nat Nat) 3)
    ⊢@{IProp TestGF} OFair.counts (fun (_ : Nat) => some 0) := by
  refine (OFair.counts_insert (by simp [FunMap.delete_apply])).2.trans (OFair.counts_congr ?_)
  intro f
  by_cases hf : 3 = f <;> simp [FunMap.insert_apply, FunMap.delete_apply, hf]

/-- A drop gives every waiting witness a credit or the next grant of its assumption. -/
example : ofair (insert ∅ 0 (0, .waiting 3) : FairWitnessMap (Nat × FairWitness)) ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (0, .waiting 2)) ∗
      ∃ e, OFair.wit 0 0 e ∗ (OFair.cred 0 1 ∨ OFair.granted 0 (e + 1))) := by
  iintro H
  imod OFair.counts_none (Idx := Nat) with Hc
  imod ofair_move (mv := fun _ => .drop)
    (move_single (w₁ := .waiting 3) (w₂ := .waiting 2) (show 2 < 3 by omega)) (fun _ => none)
    (fun _ h => by cases h) $$ [$H $Hc] with ⟨H, -, HO⟩
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HO with ⟨HO, -⟩
  imodintro
  iframe H
  iexact HO

/-- The key property: a thread that holds the count `e` of the assumption `0` and a witness of
`0` at `e` presents the count at a drop; the outcome is a credit, the other branch contradicts
the count. -/
example (e : Nat) :
    ofair (insert ∅ 0 (0, .waiting 3) : FairWitnessMap (Nat × FairWitness)) ∗
      OFair.counts (fun _ => some e) ∗ OFair.wit 0 0 e ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (0, .waiting 2)) ∗ OFair.counts (fun _ => some e) ∗
      OFair.cred 0 1) := by
  iintro ⟨H, Hc, #Hw⟩
  imod ofair_move (mv := fun _ => .drop)
    (move_single (w₁ := .waiting 3) (w₂ := .waiting 2) (show 2 < 3 by omega)) (fun _ => some e)
    (fun _ h => by cases h) $$ [$H $Hc] with ⟨H, Hc, HO⟩
  icases OFair.counts_congr (c' := fun _ => some e) (fun _ => by simp) $$ Hc with Hc
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HO with ⟨⟨%e', #Hw', HO⟩, -⟩
  icases OFair.wit_agree 0 0 0 e e' $$ Hw Hw' with %⟨-, rfl⟩
  icases HO with (H1 | #Hg)
  · imodintro
    iframe H Hc H1
  · icases OFair.counts_granted_le (c := fun _ => some e) rfl $$ [$Hc $Hg] with %hle
    exact absurd hle (Nat.not_succ_le_self e)

/-- A reset with the count `e` presented returns the count `e + 1`, and the witness of the
assumption at `e` learns `OFair.granted 0 (e + 1)`. -/
example (e : Nat) :
    ofair (insert ∅ 0 (0, .waiting 3) : FairWitnessMap (Nat × FairWitness)) ∗
      OFair.counts (fun _ => some e) ∗ OFair.wit 0 0 e ⊢@{IProp TestGF}
    |==> (ofair (insert ∅ 0 (0, .granted)) ∗ OFair.counts (fun _ => some (e + 1)) ∗
      OFair.granted 0 (e + 1)) := by
  iintro ⟨H, Hc, #Hw⟩
  imod ofair_move (mv := fun _ => .reset)
    (move_single (w₁ := .waiting 3) (w₂ := .granted) trivial) (fun _ => some e)
    (fun _ _ => rfl) $$ [$H $Hc] with ⟨H, Hc, HO⟩
  icases (BigSepM.bigSepM_insert (get?_empty 0)).1 $$ HO with ⟨⟨%e', #Hw', #Hg⟩, -⟩
  icases OFair.wit_agree 0 0 0 e e' $$ Hw Hw' with %⟨-, rfl⟩
  icases OFair.counts_congr (c' := fun _ => some (e + 1)) (fun _ => by simp) $$ Hc with Hc
  imodintro
  iframe H Hc Hg

/-- A stay keeps the witness. -/
example : ofair (insert ∅ 0 (0, .waiting 3) : FairWitnessMap (Nat × FairWitness)) ⊢@{IProp TestGF}
    |==> ofair (insert ∅ 0 (0, .waiting 3)) := by
  iintro H
  imod OFair.counts_none (Idx := Nat) with Hc
  imod ofair_move (mv := fun _ => .stay)
    (move_single (w₁ := .waiting 3) (w₂ := .waiting 3) (Nat.le_refl 3)) (fun _ => none)
    (fun _ h => by cases h) $$ [$H $Hc] with ⟨H, -, -⟩
  imodintro
  iexact H

/-- One round of the induction package: deposit a fuel at any layer, spend a credit, get the
fuel back. -/
example [OSatGS TestGF] (k : FairWitnessId) (f : Nat) (e : Nat) (g : Oid) (ℓ : Layer)
    (μ : Measure) :
    OFair.wit k f e ∗ OPreds.oblFuel g ℓ (μ * ▽) ∗ OFair.cred k 1 ⊢@{IProp TestGF}
      |==> ∃ α, OFair.fuels k α (insert ∅ g (ℓ, μ)) ∗ OPreds.oblFuel g ℓ μ := by
  iintro ⟨Hw, Hf, Hc⟩
  icases OFair.fuels_init k f e $$ Hw with ⟨%α, HF⟩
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
