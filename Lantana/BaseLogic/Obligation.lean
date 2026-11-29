/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Ids
public import Lantana.Prelude.List
public import Lantana.Prelude.Ordinal

/-! # Obligations

An obligation is assigned (with fuel and an owner thread) or discharged (Rocq
`lantana/base_logic/obligation.v`). This file defines the steps of one obligation and the
relations on obligation maps `Obligations` used by the model: allocation, conditional steps and
progress, and the order `Obligations.le` seen by adequacy.

Design: ids are `Nat` (`OblId`), fuel is fixed to `Fuel` (no `obl_class`), owners are
positional thread ids (`ThreadId`), and the unused boolean state flag of Rocq is dropped.

Everything lives in the namespace `Lantana.Model`: the names `Lantana.Obl.assigned`,
`Lantana.Obl.discharged`, … are taken by the predicates of the obligation-forest interface
(`Lantana.Prelude.Ids`).

Maps are `OblMap V = NatMap V`, with the pointwise relations of `Lantana.Prelude.NatMap`
(`MapForall2`, `CondRel`, shared with witnesses where Rocq duplicates them), read through
Iris-Lean's `PartialMap` interface (`get?`, `insert`, `delete`), whose lemmas
(`get?_insert_eq/ne`, `get?_delete_eq/ne`, …) are used throughout. The domain of a map is
described pointwise by `(get? m k).isSome`.
-/

@[expose] public section

namespace Lantana.Model

open Iris.Std LawfulPartialMap
open Ordinals

/-! ## Obligations -/

/-- An obligation: assigned with its fuel and owner thread, or discharged. -/
@[lantana_alias obl]
inductive Obligation where
  | assigned (fuel : Fuel) (owner : ThreadId)
  | discharged

attribute [lantana_alias obl_assigned] Obligation.assigned
attribute [lantana_alias obl_discharged] Obligation.discharged

#lantana_ignore obl_class "fuel is fixed to `Fuel`"
#lantana_ignore obl_owner "owners are thread ids, `ThreadId` (positions in the pool)"
#lantana_ignore obl_cond "the type `OblId → Obligation → Prop` is written out"

namespace Obligation

/-- Progress: the fuel decreases strictly; the owner may change. -/
@[lantana_alias obl_progress]
def Progress : Obligation → Obligation → Prop
  | assigned f₁ _, assigned f₂ _ => f₂ < f₁
  | _, _ => False

/-- Discharge: an assigned obligation becomes discharged. -/
@[lantana_alias obl_discharge]
def Discharge : Obligation → Obligation → Prop
  | assigned _ _, discharged => True
  | _, _ => False

/-- A step of an obligation: progress or discharge. -/
@[lantana_alias obl_step]
def Step (g₁ g₂ : Obligation) : Prop :=
  Progress g₁ g₂ ∨ Discharge g₁ g₂

/-- Same status (both assigned or both discharged). -/
@[lantana_alias obl_keep]
def Keep : Obligation → Obligation → Prop
  | assigned _ _, assigned _ _ => True
  | discharged, discharged => True
  | _, _ => False

/-- The order on obligations seen by adequacy: the fuel does not increase, and it decreases
strictly if the owner changes; discharge is a step down. -/
@[lantana_alias obl_le]
def le : Obligation → Obligation → Prop
  | assigned f₁ o₁, assigned f₂ o₂ => (f₂ ≤ f₁ ∧ o₁ = o₂) ∨ f₂ < f₁
  | assigned _ _, discharged => True
  | discharged, discharged => True
  | discharged, assigned _ _ => False

instance : LE Obligation := ⟨le⟩

/-- The obligations owned by thread `i`. -/
@[lantana_alias obl_cond_owner]
def CondOwner (i : ThreadId) : OblId → Obligation → Prop
  | _, assigned _ j => j = i
  | _, discharged => False

@[lantana_alias obl_cond_owner_dec]
instance condOwner_decidable (i : ThreadId) (k : OblId) :
    (g : Obligation) → Decidable (CondOwner i k g)
  | assigned _ j => inferInstanceAs (Decidable (j = i))
  | discharged => inferInstanceAs (Decidable False)

@[simp] theorem progress_assigned {f₁ f₂ : Fuel} {o₁ o₂ : ThreadId} :
    Progress (assigned f₁ o₁) (assigned f₂ o₂) ↔ f₂ < f₁ := Iff.rfl

@[simp] theorem not_progress_discharged_left (g : Obligation) : ¬Progress discharged g := by
  cases g <;> simp [Progress]

@[simp] theorem not_progress_discharged_right (g : Obligation) : ¬Progress g discharged := by
  cases g <;> simp [Progress]

@[simp] theorem discharge_iff {g₁ g₂ : Obligation} :
    Discharge g₁ g₂ ↔ (∃ f o, g₁ = assigned f o) ∧ g₂ = discharged := by
  cases g₁ <;> cases g₂ <;> simp [Discharge]

@[simp] theorem condOwner_assigned {i : ThreadId} {k : OblId} {f : Fuel} {j : ThreadId} :
    CondOwner i k (assigned f j) ↔ j = i := Iff.rfl

@[simp] theorem not_condOwner_discharged {i : ThreadId} {k : OblId} :
    ¬CondOwner i k discharged := id

@[lantana_alias obl_keep_reflexive]
theorem keep_refl (g : Obligation) : Keep g g := by
  cases g <;> trivial

@[lantana_alias obl_keep_transitive]
theorem keep_trans {g₁ g₂ g₃ : Obligation} (h₁₂ : Keep g₁ g₂) (h₂₃ : Keep g₂ g₃) : Keep g₁ g₃ := by
  cases g₁ <;> cases g₂ <;> cases g₃ <;> simp_all [Keep]

@[lantana_alias obl_keep_symmetric]
theorem keep_symm {g₁ g₂ : Obligation} (h : Keep g₁ g₂) : Keep g₂ g₁ := by
  cases g₁ <;> cases g₂ <;> simp_all [Keep]

#lantana_ignore obl_keep_equivalence "`keep_refl`, `keep_symm`, `keep_trans`"

@[lantana_alias obl_le_reflexive]
theorem le_refl (g : Obligation) : le g g := by
  cases g
  · exact .inl ⟨Ordinal.le_rfl, rfl⟩
  · trivial

@[lantana_alias obl_le_transitive]
theorem le_trans {g₁ g₂ g₃ : Obligation} (h₁₂ : le g₁ g₂) (h₂₃ : le g₂ g₃) : le g₁ g₃ := by
  cases g₁ with
  | discharged => cases g₂ <;> cases g₃ <;> simp_all [le]
  | assigned f₁ o₁ =>
    cases g₂ with
    | discharged => cases g₃ <;> simp_all [le]
    | assigned f₂ o₂ =>
      cases g₃ with
      | discharged => trivial
      | assigned f₃ o₃ =>
        simp only [le] at h₁₂ h₂₃ ⊢
        rcases h₁₂ with ⟨h₁, rfl⟩ | h₁ <;> rcases h₂₃ with ⟨h₂, rfl⟩ | h₂
        · exact .inl ⟨Ordinal.le_trans h₂ h₁, rfl⟩
        · exact .inr (Ordinal.lt_of_lt_of_le h₂ h₁)
        · exact .inr (Ordinal.lt_of_le_of_lt h₂ h₁)
        · exact .inr (Ordinal.lt_trans h₂ h₁)

/-- `le` is antisymmetric up to the status (Rocq `obl_le_antisymmetric`). -/
@[lantana_alias obl_le_antisymmetric]
theorem keep_of_le_of_le {g₁ g₂ : Obligation} (h₁₂ : le g₁ g₂) (h₂₁ : le g₂ g₁) : Keep g₁ g₂ := by
  cases g₁ <;> cases g₂ <;> simp_all [le, Keep]

@[lantana_alias obl_step_le]
theorem step_le {g₁ g₂ : Obligation} (h : Step g₁ g₂) : le g₁ g₂ := by
  rcases h with h | h
  · cases g₁ <;> cases g₂ <;> simp_all [Progress, le]
  · cases g₁ <;> cases g₂ <;> simp_all [Discharge, le]

theorem progress_le {g₁ g₂ : Obligation} (h : Progress g₁ g₂) : le g₁ g₂ :=
  step_le (.inl h)

end Obligation

/-! ## Maps of obligations -/

/-- Obligation maps. -/
@[lantana_alias obls]
abbrev Obligations := OblMap Obligation

namespace Obligations

/-- `Ω₂` is `Ω₁` with one more obligation, at a fresh id. -/
@[lantana_alias obls_alloc]
def Alloc (Ω₁ Ω₂ : Obligations) : Prop :=
  ∃ k, get? Ω₁ k = none ∧ ∃ g, Ω₂ = insert Ω₁ k g

/-- The obligations satisfying `C` take an `R` step, the others stay. -/
@[lantana_alias obls_cond_rel]
abbrev CondRel (C : OblId → Obligation → Prop) (R : Obligation → Obligation → Prop) :
    Obligations → Obligations → Prop :=
  Lantana.CondRel C R

/-- The obligations satisfying `C` take a step, the others stay. -/
@[lantana_alias obls_cond_step]
def CondStep (C : OblId → Obligation → Prop) (Ω₁ Ω₂ : Obligations) : Prop :=
  CondRel C Obligation.Step Ω₁ Ω₂

/-- Same domain and same status everywhere. -/
@[lantana_alias obls_keep]
def Keep (Ω₁ Ω₂ : Obligations) : Prop :=
  MapForall2 (fun _ => Obligation.Keep) Ω₁ Ω₂

/-- Progress: a conditional step that keeps the status of every obligation. -/
@[lantana_alias obls_cond_progress]
def CondProgress (C : OblId → Obligation → Prop) (Ω₁ Ω₂ : Obligations) : Prop :=
  CondStep C Ω₁ Ω₂ ∧ Keep Ω₁ Ω₂

/-- The order on obligation maps seen by adequacy. -/
@[lantana_alias obls_le]
def le (Ω₁ Ω₂ : Obligations) : Prop :=
  (∀ k, (get? Ω₁ k).isSome → (get? Ω₂ k).isSome) ∧
  ∀ k g₁ g₂, get? Ω₁ k = some g₁ → get? Ω₂ k = some g₂ → g₁.le g₂

instance : LE Obligations := ⟨le⟩

@[lantana_alias obls_keep_reflexive]
theorem keep_refl (Ω : Obligations) : Keep Ω Ω :=
  mapForall2_refl (fun _ => Obligation.keep_refl) Ω

@[lantana_alias obls_keep_transitive]
theorem keep_trans {Ω₁ Ω₂ Ω₃ : Obligations} (h₁₂ : Keep Ω₁ Ω₂) (h₂₃ : Keep Ω₂ Ω₃) : Keep Ω₁ Ω₃ :=
  MapForall2.trans (P := fun _ => Obligation.Keep) (fun _ _ _ _ => Obligation.keep_trans) h₁₂ h₂₃

@[lantana_alias obls_keep_symmetric]
theorem keep_symm {Ω₁ Ω₂ : Obligations} (h : Keep Ω₁ Ω₂) : Keep Ω₂ Ω₁ :=
  MapForall2.symm (P := fun _ => Obligation.Keep) (fun _ _ _ => Obligation.keep_symm) h

#lantana_ignore obls_keep_equivalence "`keep_refl`, `keep_symm`, `keep_trans`"

@[lantana_alias obls_le_reflexive]
theorem le_refl (Ω : Obligations) : le Ω Ω :=
  ⟨fun _ h => h, fun k g₁ g₂ h₁ h₂ => by rw [h₁] at h₂; cases h₂; exact Obligation.le_refl g₁⟩

@[lantana_alias obls_le_transitive]
theorem le_trans {Ω₁ Ω₂ Ω₃ : Obligations} (h₁₂ : le Ω₁ Ω₂) (h₂₃ : le Ω₂ Ω₃) : le Ω₁ Ω₃ := by
  refine ⟨fun k h => h₂₃.1 k (h₁₂.1 k h), fun k g₁ g₃ e₁ e₃ => ?_⟩
  have h₂ := h₁₂.1 k (by simp [e₁])
  cases e₂ : get? Ω₂ k with
  | none => simp [e₂] at h₂
  | some g₂ => exact Obligation.le_trans (h₁₂.2 k g₁ g₂ e₁ e₂) (h₂₃.2 k g₂ g₃ e₂ e₃)

/-- `le` is antisymmetric up to the status (Rocq `obls_le_antisymmetric`). -/
@[lantana_alias obls_le_antisymmetric]
theorem keep_of_le_of_le {Ω₁ Ω₂ : Obligations} (h₁₂ : le Ω₁ Ω₂) (h₂₁ : le Ω₂ Ω₁) : Keep Ω₁ Ω₂ := by
  intro k
  cases e₁ : get? Ω₁ k with
  | none =>
    cases e₂ : get? Ω₂ k with
    | none => exact .none
    | some g₂ => have := h₂₁.1 k (by simp [e₂]); simp [e₁] at this
  | some g₁ =>
    cases e₂ : get? Ω₂ k with
    | none => have := h₁₂.1 k (by simp [e₁]); simp [e₂] at this
    | some g₂ =>
      exact .some (Obligation.keep_of_le_of_le (h₁₂.2 k g₁ g₂ e₁ e₂) (h₂₁.2 k g₂ g₁ e₂ e₁))

theorem condRel_le {C : OblId → Obligation → Prop} {R : Obligation → Obligation → Prop}
    {Ω₁ Ω₂ : Obligations}
    (hR : ∀ g₁ g₂, R g₁ g₂ → g₁.le g₂) (h : CondRel C R Ω₁ Ω₂) : le Ω₁ Ω₂ := by
  refine ⟨fun k => (condRel_dom h k).1, fun k g₁ g₂ e₁ e₂ => ?_⟩
  rcases MapForall2.lookup h e₁ e₂ with ⟨_, hr⟩ | ⟨_, rfl⟩
  · exact hR _ _ hr
  · exact Obligation.le_refl g₁

theorem condStep_le {C : OblId → Obligation → Prop} {Ω₁ Ω₂ : Obligations} (h : CondStep C Ω₁ Ω₂) :
    le Ω₁ Ω₂ :=
  condRel_le (fun _ _ => Obligation.step_le) h

@[lantana_alias obls_cond_progress_obls_le]
theorem condProgress_le {C : OblId → Obligation → Prop} {Ω₁ Ω₂ : Obligations}
    (h : CondProgress C Ω₁ Ω₂) :
    le Ω₁ Ω₂ :=
  condStep_le h.1

theorem condStep_dom {C : OblId → Obligation → Prop} {Ω₁ Ω₂ : Obligations} (h : CondStep C Ω₁ Ω₂)
    (k : OblId) :
    (get? Ω₁ k).isSome ↔ (get? Ω₂ k).isSome :=
  condRel_dom h k

theorem condProgress_dom {C : OblId → Obligation → Prop} {Ω₁ Ω₂ : Obligations}
    (h : CondProgress C Ω₁ Ω₂) (k : OblId) : (get? Ω₁ k).isSome ↔ (get? Ω₂ k).isSome :=
  condRel_dom h.1 k

end Obligations

end Lantana.Model
