/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligation
public import Lantana.Temporal.Fairness.FairnessAssumption

/-! # Fairness witnesses

A fairness witness waits with a natural bound above the counter of its assumption, or is
granted.  `FairWitnesses.Move` is a step, where every witness follows the move of its
assumption, `FairWitnesses.Extends` a user round that adds waiting witnesses, and `FairInvLb` the
lower bound kept by adequacy (`FairInvLb.exists_move`, `FairInvLb.exists_extends`).
See `docs/fairness.md`. -/

@[expose] public section

namespace Lantana.Fairness.FairnessAssumption.CounterMove

/-- What a move says of the counter, before and after. -/
def Rel : CounterMove → Nat → Nat → Prop
  | .drop, a, b => b < a
  | .stay, a, b => b ≤ a
  | .reset, _, _ => True

end Lantana.Fairness.FairnessAssumption.CounterMove

namespace Lantana.Model

open Iris.Std LawfulPartialMap
open Fairness.FairnessAssumption (CounterMove)

/-- A fairness witness: waiting, with a bound above the counter of its assumption, or granted. -/
inductive FairWitness where
  | waiting (bound : Nat)
  | granted

/-- What a move does to one witness. -/
def FairWitness.Move : CounterMove → FairWitness → FairWitness → Prop
  | .drop, .waiting b, .waiting b' => b' < b
  | .stay, .waiting b, .waiting b' => b' ≤ b
  | .reset, .waiting _, .granted => True
  | _, .granted, .granted => True
  | _, _, _ => False

namespace FairWitnesses

variable {Idx : Type}

/-- A step: the ids and the indices stay, and every witness moves by the move of its
assumption. -/
def Move (mv : Idx → CounterMove) (FW₁ FW₂ : OidMap (Idx × FairWitness)) : Prop :=
  MapForall2 (fun _ fw₁ fw₂ => fw₂.1 = fw₁.1 ∧ fw₁.2.Move (mv fw₁.1) fw₂.2) FW₁ FW₂

/-- A user round: the witnesses of `FW₁` stay, and the ids of `new`, fresh for `FW₁`, are added,
waiting, at their index, with any bound. -/
def Extends (new : OidMap Idx) (FW₁ FW₂ : OidMap (Idx × FairWitness)) : Prop :=
  (∀ k, get? new k = none → get? FW₂ k = get? FW₁ k) ∧
  ∀ k f, get? new k = some f → get? FW₁ k = none ∧ ∃ b, get? FW₂ k = some (f, .waiting b)

/-- A fresh id: not in `FW`. -/
def fresh (FW : OidMap (Idx × FairWitness)) : Oid :=
  freshOid FW

theorem get?_fresh (FW : OidMap (Idx × FairWitness)) : get? FW (fresh FW) = none :=
  get?_freshOid FW

theorem Move.lookup_left {mv : Idx → CounterMove} {FW₁ FW₂ : OidMap (Idx × FairWitness)}
    (h : Move mv FW₁ FW₂) {k : Oid} {f : Idx} {w₁ : FairWitness}
    (hk : get? FW₁ k = some (f, w₁)) :
    ∃ w₂, get? FW₂ k = some (f, w₂) ∧ w₁.Move (mv f) w₂ := by
  obtain ⟨⟨f₂, w₂⟩, e₂, hf, hw⟩ := MapForall2.lookup_left h hk
  cases hf
  exact ⟨w₂, e₂, hw⟩

theorem Move.lookup_right {mv : Idx → CounterMove} {FW₁ FW₂ : OidMap (Idx × FairWitness)}
    (h : Move mv FW₁ FW₂) {k : Oid} {f : Idx} {w₂ : FairWitness}
    (hk : get? FW₂ k = some (f, w₂)) :
    ∃ w₁, get? FW₁ k = some (f, w₁) ∧ w₁.Move (mv f) w₂ := by
  obtain ⟨⟨f₁, w₁⟩, e₁, hf, hw⟩ := MapForall2.lookup_right h hk
  cases hf
  exact ⟨w₁, e₁, hw⟩

theorem extends_empty_iff {FW₁ FW₂ : OidMap (Idx × FairWitness)} :
    Extends ∅ FW₁ FW₂ ↔ FW₂ = FW₁ := by
  constructor
  · intro h
    exact equiv_iff_eq.mp fun k => h.1 k (get?_empty k)
  · rintro rfl
    refine ⟨fun _ _ => rfl, fun k f hk => ?_⟩
    rw [get?_empty] at hk
    cases hk

end FairWitnesses

variable {Idx : Type}

/-- Every waiting witness is above the counter of its assumption. -/
def FairInvLb (δ : Idx → Nat) (FW : OidMap (Idx × FairWitness)) : Prop :=
  ∀ k f b, get? FW k = some (f, .waiting b) → δ f ≤ b

theorem fairInvLb_empty (δ : Idx → Nat) : FairInvLb δ (∅ : OidMap (Idx × FairWitness)) := by
  intro k f b hk
  rw [get?_empty] at hk
  cases hk

/-- A step of the counters lets every witness move: the new bound of a waiting witness is the
new counter. -/
theorem FairInvLb.exists_move {δ₁ δ₂ : Idx → Nat} {mv : Idx → CounterMove}
    {FW₁ : OidMap (Idx × FairWitness)} (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f))
    (h : FairInvLb δ₁ FW₁) :
    ∃ FW₂, FairWitnesses.Move mv FW₁ FW₂ ∧ FairInvLb δ₂ FW₂ := by
  let next : Idx × FairWitness → Idx × FairWitness := fun fw =>
    (fw.1, match mv fw.1, fw.2 with
      | .reset, .waiting _ => .granted
      | _, .waiting _ => .waiting (δ₂ fw.1)
      | _, .granted => .granted)
  refine ⟨PartialMap.map next FW₁, mapForall2_intro fun k => ?_, fun k f b hk => ?_⟩
  · rw [get?_map]
    cases e : get? FW₁ k with
    | none => exact .inl ⟨rfl, rfl⟩
    | some fw =>
      obtain ⟨f, w⟩ := fw
      refine .inr ⟨(f, w), next (f, w), rfl, rfl, rfl, ?_⟩
      have hδf := hδ f
      cases w with
      | granted => cases hm : mv f <;> simp [next, hm, FairWitness.Move]
      | waiting b =>
        have hb := h k f b e
        cases hm : mv f <;>
          simp only [hm, CounterMove.Rel] at hδf <;>
          simp [next, hm, FairWitness.Move] <;>
          omega
  · rw [get?_map] at hk
    cases e : get? FW₁ k with
    | none => rw [e] at hk; cases hk
    | some fw =>
      obtain ⟨f', w⟩ := fw
      rw [e] at hk
      cases w with
      | granted => cases hm : mv f' <;> simp [next, hm] at hk
      | waiting b' =>
        cases hm : mv f' <;> simp [next, hm] at hk
        all_goals
          obtain ⟨rfl, rfl⟩ := hk
          exact Nat.le_refl _

/-- A user round adds fresh waiting witnesses at the counters of their assumptions. -/
theorem FairInvLb.exists_extends {δ : Idx → Nat} {new : OidMap Idx}
    {FW₁ : OidMap (Idx × FairWitness)} (h : FairInvLb δ FW₁)
    (hnew : ∀ k, (get? new k).isSome → get? FW₁ k = none) :
    ∃ FW₂, FairWitnesses.Extends new FW₁ FW₂ ∧ FairInvLb δ FW₂ := by
  refine ⟨PartialMap.union (PartialMap.map (fun f => (f, .waiting (δ f))) new) FW₁,
    ⟨fun k hk => ?_, fun k f hk => ?_⟩, fun k f b hk => ?_⟩
  · simp only [PartialMap.union, get?_merge, get?_map, hk]
    cases get? FW₁ k <;> rfl
  · refine ⟨hnew k (by simp [hk]), δ f, ?_⟩
    simp only [PartialMap.union, get?_merge, get?_map, hk, hnew k (by simp [hk])]
    rfl
  · simp only [PartialMap.union, get?_merge, get?_map] at hk
    cases e : get? new k with
    | none =>
      rw [e] at hk
      cases e' : get? FW₁ k with
      | none => rw [e'] at hk; cases hk
      | some fw => rw [e'] at hk; cases hk; exact h k f b e'
    | some f' =>
      rw [e, hnew k (by simp [e])] at hk
      cases hk
      exact Nat.le_refl _

end Lantana.Model
