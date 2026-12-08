/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # One step of the tower: the storage test, and lifting commutes with the connectives

A study for §2 of `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`; not part
of the library, and without imports. Check it with

    lake env lean scripts/no-step-index/proto/LiftCheck.lean

The world is `A × T` (lower part `A`, upper tail `T`) and predicates are lifted along the
projection. The three storage tests agree (`fits_iff`, `fits_repr_up`), and lifting commutes
with `∗`, `-∗`, `→` and the basic update at a valid tail (`lift_sep`, `lift_wand`, `lift_impl`,
`lift_bupd`). -/

universe u v

class PCM (M : Type u) where
  op : M → M → M
  unit : M
  valid : M → Prop
  op_comm : ∀ a b, op a b = op b a
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  unit_op : ∀ a, op unit a = a

open PCM

infixl:70 " ⋅ " => PCM.op

theorem PCM.op_unit {M : Type u} [PCM M] (a : M) : a ⋅ (unit : M) = a := by
  rw [op_comm, unit_op]

instance {A : Type u} {T : Type v} [PCM A] [PCM T] : PCM (A × T) where
  op x y := (x.1 ⋅ y.1, x.2 ⋅ y.2)
  unit := (unit, unit)
  valid x := valid x.1 ∧ valid x.2
  op_comm x y := by simp [op_comm]
  op_assoc x y z := by simp [op_assoc]
  unit_op x := by simp [unit_op]

section
variable {M : Type u} [PCM M]

def Up (P : M → Prop) : Prop := ∀ a c, P a → P (a ⋅ c)
def sep (P Q : M → Prop) : M → Prop := fun h => ∃ h₁ h₂, h = h₁ ⋅ h₂ ∧ P h₁ ∧ Q h₂
def wand (P Q : M → Prop) : M → Prop := fun h => ∀ f, valid (h ⋅ f) → P f → Q (h ⋅ f)
def impl (P Q : M → Prop) : M → Prop := fun h => ∀ c, valid (h ⋅ c) → P (h ⋅ c) → Q (h ⋅ c)
def bupd (P : M → Prop) : M → Prop := fun h => ∀ f, valid (h ⋅ f) → ∃ h', valid (h' ⋅ f) ∧ P h'
end

variable {A : Type u} {T : Type v} [PCM A] [PCM T]

/-- Pullback along the projection that forgets the upper tail. -/
def lift (q : A → Prop) : A × T → Prop := fun h => q h.1

/-- The section that fills the tail with units. -/
def sect (a : A) : A × T := (a, unit)

theorem lift_up {q : A → Prop} (hq : Up q) : Up (lift (T := T) q) :=
  fun a c h => hq a.1 c.1 h

omit [PCM A] in
/-- The three storage tests agree, and the representative is upward closed. -/
theorem fits_iff (P : A × T → Prop) :
    (∃ q : A → Prop, ∀ h, P h ↔ q h.1) ↔ (∀ h h' : A × T, h.1 = h'.1 → (P h ↔ P h')) := by
  constructor
  · rintro ⟨q, hq⟩ h h' e
    rw [hq h, hq h', e]
  · intro hfib
    exact ⟨fun a => P (sect a), fun h => hfib h (sect h.1) rfl⟩

theorem fits_repr_up (P : A × T → Prop) (hP : Up P) : Up (fun a : A => P (sect (T := T) a)) := by
  intro a c h
  have := hP (sect a) (sect c) h
  simpa [sect, PCM.op, unit_op] using this

theorem lift_sep (p q : A → Prop) (h : A × T) :
    lift (T := T) (sep p q) h ↔ sep (lift p) (lift q) h := by
  constructor
  · rintro ⟨a₁, a₂, e, hp, hq⟩
    refine ⟨(a₁, h.2), sect a₂, ?_, hp, hq⟩
    cases h with
    | mk ha ht =>
      simp only [sect, PCM.op, op_unit] at e ⊢
      rw [e]
  · rintro ⟨g₁, g₂, e, hp, hq⟩
    exact ⟨g₁.1, g₂.1, by rw [e]; rfl, hp, hq⟩

theorem lift_wand (p q : A → Prop) (h : A × T) (hv : valid h.2) :
    lift (T := T) (wand p q) h ↔ wand (lift p) (lift q) h := by
  constructor
  · intro H g hg hp
    exact H g.1 hg.1 hp
  · intro H f hf hp
    have := H (sect f) ⟨hf, by simpa [sect, PCM.op, op_unit] using hv⟩ hp
    simpa [lift, sect, PCM.op] using this

theorem lift_impl (p q : A → Prop) (h : A × T) (hv : valid h.2) :
    lift (T := T) (impl p q) h ↔ impl (lift p) (lift q) h := by
  constructor
  · intro H g hg hp
    exact H g.1 hg.1 hp
  · intro H c hc hp
    have := H (sect c) ⟨hc, by simpa [sect, PCM.op, op_unit] using hv⟩ hp
    simpa [lift, sect, PCM.op] using this

theorem lift_bupd (p : A → Prop) (h : A × T) (hv : valid h.2) :
    lift (T := T) (bupd p) h ↔ bupd (lift p) h := by
  constructor
  · intro H g hg
    obtain ⟨a', hv', hp⟩ := H g.1 hg.1
    exact ⟨(a', h.2), ⟨hv', hg.2⟩, hp⟩
  · intro H f hf
    obtain ⟨h', hv', hp⟩ := H (sect f) ⟨hf, by simpa [sect, PCM.op, op_unit] using hv⟩
    exact ⟨h'.1, hv'.1, hp⟩

#print axioms fits_iff
#print axioms fits_repr_up
#print axioms lift_sep
#print axioms lift_wand
#print axioms lift_impl
#print axioms lift_bupd
