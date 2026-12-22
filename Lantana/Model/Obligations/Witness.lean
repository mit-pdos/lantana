/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.Obligation

/-! # Witnesses

A witness of an obligation is assigned, with a bound, or discharged. As for obligations, the file
defines the steps of a witness, its order `Witness.le` seen by adequacy, the conditional relations
on witness maps, which are the generic `CondRel` of `Lantana.Prelude.NatMap`, and
`Witnesses.Mono`, the relation "witnesses do not increase" in which the witness invariant is
monotone. See `docs/model.md`, §8.

## Main statements
`Witness.le`, `Witnesses.Mono`, `Witnesses.condProgress_mono` -/

@[expose] public section

namespace Lantana.Model

open Iris.Std LawfulPartialMap
open Ordinals

/-- A witness: assigned with a bound, or discharged. -/
inductive Witness where
  | assigned (bound : Fuel)
  | discharged

namespace Witness

/-- Progress: the bound decreases strictly. -/
def Progress : Witness → Witness → Prop
  | assigned f₁, assigned f₂ => f₂ < f₁
  | _, _ => False

/-- Discharge: an assigned witness becomes discharged. -/
def Discharge : Witness → Witness → Prop
  | assigned _, discharged => True
  | _, _ => False

/-- A step of a witness: progress or discharge. -/
def Step (w₁ w₂ : Witness) : Prop :=
  Progress w₁ w₂ ∨ Discharge w₁ w₂

/-- Same status (both assigned or both discharged). -/
def Keep : Witness → Witness → Prop
  | assigned _, assigned _ => True
  | discharged, discharged => True
  | _, _ => False

/-- The assigned witnesses. -/
def CondAssigned : OblId → Witness → Prop
  | _, assigned _ => True
  | _, discharged => False

instance condAssigned_decidable (k : OblId) : (w : Witness) → Decidable (CondAssigned k w)
  | assigned _ => inferInstanceAs (Decidable True)
  | discharged => inferInstanceAs (Decidable False)

/-- The bound does not increase and the status is kept: the pointwise relation of
`Witnesses.Mono` and of the no-discharge rounds `Witnesses.NoDischarge`. -/
def NoDischargeLe : Witness → Witness → Prop
  | assigned a₁, assigned a₂ => a₂ ≤ a₁
  | discharged, discharged => True
  | _, _ => False

@[simp] theorem progress_assigned {f₁ f₂ : Fuel} :
    Progress (assigned f₁) (assigned f₂) ↔ f₂ < f₁ := Iff.rfl

@[simp] theorem condAssigned_assigned {k : OblId} {f : Fuel} : CondAssigned k (assigned f) :=
  trivial

@[simp] theorem not_condAssigned_discharged {k : OblId} : ¬CondAssigned k discharged := id

theorem keep_refl (w : Witness) : Keep w w := by
  cases w <;> trivial

theorem keep_trans {w₁ w₂ w₃ : Witness} (h₁₂ : Keep w₁ w₂) (h₂₃ : Keep w₂ w₃) : Keep w₁ w₃ := by
  cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all [Keep]

theorem keep_symm {w₁ w₂ : Witness} (h : Keep w₁ w₂) : Keep w₂ w₁ := by
  cases w₁ <;> cases w₂ <;> simp_all [Keep]

theorem noDischargeLe_refl (w : Witness) : NoDischargeLe w w := by
  cases w
  · exact Ordinal.le_rfl
  · trivial

theorem noDischargeLe_trans {w₁ w₂ w₃ : Witness} (h₁₂ : NoDischargeLe w₁ w₂)
    (h₂₃ : NoDischargeLe w₂ w₃) :
    NoDischargeLe w₁ w₃ := by
  cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all [NoDischargeLe]
  exact Ordinal.le_trans h₂₃ h₁₂

/-- The order on witnesses seen by adequacy: `w₁ ≤ w₂` when `w₂` can follow `w₁`. The bound
does not increase; an assigned witness may become discharged, and a discharged one stays
discharged. -/
def le : Witness → Witness → Prop
  | assigned a₁, assigned a₂ => a₂ ≤ a₁
  | assigned _, discharged => True
  | discharged, discharged => True
  | discharged, assigned _ => False

instance : LE Witness := ⟨le⟩

theorem le_refl (w : Witness) : le w w := by
  cases w
  · exact Ordinal.le_rfl
  · trivial

theorem le_of_noDischargeLe {w₁ w₂ : Witness} (h : NoDischargeLe w₁ w₂) : le w₁ w₂ := by
  cases w₁ <;> cases w₂ <;> simp_all [NoDischargeLe, le]

end Witness

/-! ## Maps of witnesses -/

/-- Witness maps. -/
abbrev Witnesses := OblMap Witness

namespace Witnesses

/-- The witnesses satisfying `C` take a step, the others stay. -/
def CondStep (C : OblId → Witness → Prop) (W₁ W₂ : Witnesses) : Prop :=
  CondRel C Witness.Step W₁ W₂

/-- Same domain and same status everywhere. -/
def Keep (W₁ W₂ : Witnesses) : Prop :=
  MapForall2 (fun _ => Witness.Keep) W₁ W₂

/-- Progress: a conditional step that keeps the status of every witness. -/
def CondProgress (C : OblId → Witness → Prop) (W₁ W₂ : Witnesses) : Prop :=
  CondStep C W₁ W₂ ∧ Keep W₁ W₂

/-- Witnesses do not increase and keep their status. -/
def Mono (W₁ W₂ : Witnesses) : Prop :=
  MapForall2 (fun _ => Witness.NoDischargeLe) W₁ W₂

theorem keep_refl (W : Witnesses) : Keep W W :=
  MapForall2.refl (fun _ => Witness.keep_refl) W

theorem keep_trans {W₁ W₂ W₃ : Witnesses} (h₁₂ : Keep W₁ W₂) (h₂₃ : Keep W₂ W₃) :
    Keep W₁ W₃ :=
  MapForall2.trans (P := fun _ => Witness.Keep) (fun _ _ _ _ => Witness.keep_trans) h₁₂ h₂₃

theorem keep_symm {W₁ W₂ : Witnesses} (h : Keep W₁ W₂) : Keep W₂ W₁ :=
  MapForall2.symm (P := fun _ => Witness.Keep) (fun _ _ _ => Witness.keep_symm) h

theorem mono_refl (W : Witnesses) : Mono W W :=
  MapForall2.refl (fun _ => Witness.noDischargeLe_refl) W

theorem mono_trans {W₁ W₂ W₃ : Witnesses} (h₁₂ : Mono W₁ W₂) (h₂₃ : Mono W₂ W₃) :
    Mono W₁ W₃ :=
  MapForall2.trans (P := fun _ => Witness.NoDischargeLe)
    (fun _ _ _ _ => Witness.noDischargeLe_trans) h₁₂ h₂₃

theorem condStep_dom {C : OblId → Witness → Prop} {W₁ W₂ : Witnesses} (h : CondStep C W₁ W₂)
    (k : OblId) : (get? W₁ k).isSome ↔ (get? W₂ k).isSome :=
  CondRel.dom h k

theorem condProgress_dom {C : OblId → Witness → Prop} {W₁ W₂ : Witnesses}
    (h : CondProgress C W₁ W₂) (k : OblId) : (get? W₁ k).isSome ↔ (get? W₂ k).isSome :=
  CondRel.dom h.1 k

theorem condProgress_mono {C : OblId → Witness → Prop} {W₁ W₂ : Witnesses}
    (h : CondProgress C W₁ W₂) : Mono W₁ W₂ := by
  refine MapForall2.intro fun k => ?_
  rcases MapForall2.inv h.1 k with ⟨e₁, e₂⟩ | ⟨w₁, w₂, e₁, e₂, hw⟩
  · exact .inl ⟨e₁, e₂⟩
  refine .inr ⟨w₁, w₂, e₁, e₂, ?_⟩
  have hkeep : Witness.Keep w₁ w₂ := MapForall2.lookup h.2 e₁ e₂
  rcases hw with ⟨_, hs | hs⟩ | ⟨_, rfl⟩
  · cases w₁ <;> cases w₂ <;> simp_all [Witness.Progress, Witness.NoDischargeLe]
    exact Ordinal.le_of_lt hs
  · cases w₁ <;> cases w₂ <;> simp_all [Witness.Discharge, Witness.Keep]
  · exact Witness.noDischargeLe_refl w₁

end Witnesses

end Lantana.Model
