/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Algebra.Measure

/-! # The order of measures

`μ₁ < μ₂` and `μ₁ ≤ μ₂` compare two measures at every layer.  The depths of functions and the
sizes of code are compared with this order.
See `docs/budget.md`, §3. -/

@[expose] public noncomputable section

namespace Lantana.Measure

open Ordinals
open scoped Ordinals.Ordinal

/-- `μ₁` is below `μ₂` at every layer. -/
protected def lt (μ₁ μ₂ : Measure) : Prop := ∀ ℓ : Layer, rep ℓ μ₁ < rep ℓ μ₂

/-- `μ₁` is at or below `μ₂` at every layer. -/
protected def le (μ₁ μ₂ : Measure) : Prop := ∀ ℓ : Layer, rep ℓ μ₁ ≤ rep ℓ μ₂

instance : LT Measure := ⟨Measure.lt⟩
instance : LE Measure := ⟨Measure.le⟩

variable {μ₁ μ₂ μ₃ μ₄ : Measure}

protected theorem le_refl (μ : Measure) : μ ≤ μ := fun _ => Ordinal.le_rfl

protected theorem le_of_lt (h : μ₁ < μ₂) : μ₁ ≤ μ₂ := fun ℓ => Ordinal.le_of_lt (h ℓ)

protected theorem le_trans (h₁ : μ₁ ≤ μ₂) (h₂ : μ₂ ≤ μ₃) : μ₁ ≤ μ₃ :=
  fun ℓ => Ordinal.le_trans (h₁ ℓ) (h₂ ℓ)

protected theorem lt_trans (h₁ : μ₁ < μ₂) (h₂ : μ₂ < μ₃) : μ₁ < μ₃ :=
  fun ℓ => Ordinal.lt_trans (h₁ ℓ) (h₂ ℓ)

protected theorem lt_of_lt_of_le (h₁ : μ₁ < μ₂) (h₂ : μ₂ ≤ μ₃) : μ₁ < μ₃ :=
  fun ℓ => Ordinal.lt_of_lt_of_le (h₁ ℓ) (h₂ ℓ)

protected theorem lt_of_le_of_lt (h₁ : μ₁ ≤ μ₂) (h₂ : μ₂ < μ₃) : μ₁ < μ₃ :=
  fun ℓ => Ordinal.lt_of_le_of_lt (h₁ ℓ) (h₂ ℓ)

theorem lt_add_one (μ : Measure) : μ < μ + 1 := fun ℓ => by
  rw [rep_add, rep_ofNat]
  exact Ordinal.lt_nadd_of_pos_right _ Ordinal.zero_lt_one

theorem le_add_left (μ₁ μ₂ : Measure) : μ₂ ≤ μ₁ + μ₂ := fun ℓ => by
  rw [rep_add]
  exact Ordinal.le_nadd_self _ _

theorem le_add_right (μ₁ μ₂ : Measure) : μ₁ ≤ μ₁ + μ₂ := fun ℓ => by
  rw [rep_add]
  exact Ordinal.le_self_nadd _ _

theorem add_le_add (h₁ : μ₁ ≤ μ₂) (h₂ : μ₃ ≤ μ₄) : μ₁ + μ₃ ≤ μ₂ + μ₄ := fun ℓ => by
  rw [rep_add, rep_add]
  exact Ordinal.nadd_le_nadd (h₁ ℓ) (h₂ ℓ)

theorem add_lt_add_left (h : μ₁ < μ₂) (μ : Measure) : μ + μ₁ < μ + μ₂ := fun ℓ => by
  rw [rep_add, rep_add]
  exact Ordinal.nadd_lt_nadd_left (h ℓ) _

theorem mul_le_mul_left (h : μ₁ ≤ μ₂) (μ : Measure) : μ * μ₁ ≤ μ * μ₂ := fun ℓ => by
  rw [rep_mul, rep_mul]
  exact Ordinal.jmul_le_jmul Ordinal.le_rfl (h ℓ)

theorem natCast_lt_natCast {m n : Nat} (h : m < n) : (m : Measure) < (n : Measure) := fun ℓ => by
  rw [rep_nat, rep_nat]
  exact Ordinal.ofNat_lt_ofNat_iff.mpr h

theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : (m : Measure) ≤ (n : Measure) := fun ℓ => by
  rw [rep_nat, rep_nat]
  exact Ordinal.ofNat_le_ofNat_iff.mpr h

theorem natCast_add_one_le (n : Nat) : (n : Measure) + 1 ≤ ((n + 1 : Nat) : Measure) :=
  fun ℓ => by
    rw [rep_add, rep_ofNat, rep_nat, rep_nat]
    exact Ordinal.le_of_eq (Ordinal.nadd_ofNat n 1)

theorem embed_lt_embed {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A}
    (h : r a' a) : (⟪hwf, a'⟫ : Measure) < ⟪hwf, a⟫ :=
  fun ℓ => rep_embed_lt ℓ hwf h

/-- `ℵ` is above every rank. -/
theorem embed_lt_large {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    (⟪hwf, a⟫ : Measure) < ℵ :=
  fun ℓ => rep_large_lt ℓ hwf a

theorem natCast_lt_large (n : Nat) : (n : Measure) < ℵ :=
  embed_lt_large Nat.lt_wfRel.wf n

end Lantana.Measure
