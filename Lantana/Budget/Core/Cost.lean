/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Depth

/-! # Costs

A `Budget.Cost` describes what a piece of code needs: steps, calls, loops and waits.
`Cost.measure` is the measure that pays it, and `Cost.measure_le_unit` shows that the unit of a
depth pays every cost whose calls are of lower depths.
See `docs/budget.md`, §4.

## Main statements
`Budget.Cost`, `Cost.measure`, `Cost.measure_le_unit`, `Cost.gas_below` -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Ordinals
open scoped Lantana.Measure Ordinals.Ordinal

/-- What a piece of code needs. -/
inductive Cost where
  /-- `n` steps. -/
  | steps (n : Nat)
  /-- The measure `ℵ`, for a step rule that asks it. -/
  | large
  /-- A call of a function of the depth `d`. -/
  | call (d : Depth)
  /-- A loop on a variant, with the cost of one pass. -/
  | loop (pass : Cost)
  /-- A loop that waits, on an obligation or a fairness witness, with the cost of one pass. -/
  | wait (pass : Cost)
  /-- Both costs. -/
  | seq (a b : Cost)

namespace Cost

/-- Code of any size whose steps and calls each take a unit of the depth `d`. -/
def gas (d : Depth) : Cost := .loop (.call d)

/-- The measure that pays a cost. -/
def measure : Cost → Measure
  | .steps n => (n : Measure)
  | .large => ℵ
  | .call d => d.unit
  | .loop pass => pass.measure * ℵ
  | .wait pass => pass.measure * ▽ + pass.measure
  | .seq a b => a.measure + b.measure

/-- The calls of the cost are of depths below `d`. -/
def Below (d : Depth) : Cost → Prop
  | .steps _ => True
  | .large => True
  | .call d' => d' < d
  | .loop pass => pass.Below d
  | .wait pass => pass.Below d
  | .seq a b => a.Below d ∧ b.Below d

theorem gas_below {d' d : Depth} (h : d' < d) : (gas d').Below d := h

section Unit
variable (ℓ : Layer)

/-- One factor of a loop, a wait or a sequence, at the layer `ℓ`. -/
private def factor : Fuel := Measure.rep ℓ ▽ +ₕ Measure.rep ℓ ℵ

private theorem rep_unitBase : Measure.rep ℓ Depth.unitBase = factor ℓ ^ⱼ Measure.rep ℓ ℵ := by
  unfold Depth.unitBase factor
  rw [Measure.rep_pow, Measure.rep_add]

private theorem ofNat_lt_rep_large (k : Nat) : Ordinal.ofNat k < Measure.rep ℓ ℵ := by
  have h := Measure.natCast_lt_large k ℓ
  rw [Measure.rep_nat] at h
  exact h

private theorem rep_large_le_factor : Measure.rep ℓ ℵ ≤ factor ℓ := Ordinal.le_nadd_self _ _

private theorem one_le_rep_large : (1 : Fuel) ≤ Measure.rep ℓ ℵ :=
  Ordinal.le_of_lt (ofNat_lt_rep_large ℓ 1)

private theorem one_le_rep_extend : (1 : Fuel) ≤ Measure.rep ℓ ▽ := by
  rw [Measure.rep_extend_eq]
  exact Ordinal.succ_le_of_lt (Ordinal.lt_of_le_of_lt (Ordinal.zero_le _) (lt_fairMeasureUb _))

private theorem factor_pos : 0 < factor ℓ :=
  Ordinal.lt_of_lt_of_le Ordinal.zero_lt_one
    (Ordinal.le_trans (one_le_rep_large ℓ) (rep_large_le_factor ℓ))

private theorem factor_le_rep_unitBase : factor ℓ ≤ Measure.rep ℓ Depth.unitBase := by
  have h : factor ℓ ^ⱼ 1 ≤ factor ℓ ^ⱼ Measure.rep ℓ ℵ :=
    Ordinal.jpow_le_jpow Ordinal.le_rfl (one_le_rep_large ℓ)
  rw [Ordinal.jpow_one (factor_pos ℓ)] at h
  rw [rep_unitBase]
  exact h

private theorem rep_unitBase_pos : 0 < Measure.rep ℓ Depth.unitBase :=
  Ordinal.lt_of_lt_of_le (factor_pos ℓ) (factor_le_rep_unitBase ℓ)

private theorem factor_pow_le_rep_unitBase (n : Nat) :
    factor ℓ ^ⱼ Ordinal.ofNat n ≤ Measure.rep ℓ Depth.unitBase := by
  rw [rep_unitBase]
  exact Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.le_of_lt (ofNat_lt_rep_large ℓ n))

/-- The bound of a cost: a power of the base of units times `n` factors. -/
private def bound (x : Fuel) (n : Nat) : Fuel :=
  Measure.rep ℓ Depth.unitBase ^ⱼ x ×ⱼ factor ℓ ^ⱼ Ordinal.ofNat n

private theorem bound_succ (x : Fuel) (n : Nat) : bound ℓ x n ×ⱼ factor ℓ = bound ℓ x (n + 1) := by
  unfold bound
  rw [Ordinal.jmul_assoc, Ordinal.ofNat_succ, Ordinal.jpow_succ (factor_pos ℓ)]

private theorem bound_mono {x x' : Fuel} {n n' : Nat} (hx : x ≤ x') (hn : n ≤ n') :
    bound ℓ x n ≤ bound ℓ x' n' :=
  Ordinal.jmul_le_jmul (Ordinal.jpow_le_jpow Ordinal.le_rfl hx)
    (Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.ofNat_le_ofNat_iff.mpr hn))

private theorem le_bound_zero_one {p : Fuel} (hp : p ≤ factor ℓ) : p ≤ bound ℓ 0 1 := by
  unfold bound
  rw [Ordinal.jpow_zero, Ordinal.one_jmul, show Ordinal.ofNat 1 = (1 : Fuel) from rfl,
    Ordinal.jpow_one (factor_pos ℓ)]
  exact hp

private theorem wait_le_jmul_factor (y : Fuel) :
    y ×ⱼ Measure.rep ℓ ▽ +ₕ y ≤ y ×ⱼ factor ℓ := by
  have h : y ×ⱼ Measure.rep ℓ ▽ +ₕ y = y ×ⱼ (Measure.rep ℓ ▽ +ₕ 1) := by
    rw [Ordinal.jmul_nadd, Ordinal.jmul_one]
  rw [h]
  exact Ordinal.jmul_le_jmul Ordinal.le_rfl
    (Ordinal.nadd_le_nadd Ordinal.le_rfl (one_le_rep_large ℓ))

private theorem nadd_self_le_jmul_factor (y : Fuel) : y +ₕ y ≤ y ×ⱼ factor ℓ := by
  have h : y +ₕ y = y ×ⱼ (1 +ₕ 1) := by
    rw [Ordinal.jmul_nadd, Ordinal.jmul_one]
  rw [h]
  exact Ordinal.jmul_le_jmul Ordinal.le_rfl
    (Ordinal.nadd_le_nadd (one_le_rep_extend ℓ) (one_le_rep_large ℓ))

private theorem rep_measure_le_bound (d : Depth) : (κ : Cost) → κ.Below d →
    ∃ (x : Fuel) (n : Nat), x ≤ Measure.rep ℓ d ∧ Measure.rep ℓ κ.measure ≤ bound ℓ x n
  | .steps k, _ => by
    refine ⟨0, 1, Ordinal.zero_le _, le_bound_zero_one ℓ ?_⟩
    change Measure.rep ℓ (k : Measure) ≤ factor ℓ
    rw [Measure.rep_nat]
    exact Ordinal.le_trans (Ordinal.le_of_lt (ofNat_lt_rep_large ℓ k)) (rep_large_le_factor ℓ)
  | .large, _ => ⟨0, 1, Ordinal.zero_le _, le_bound_zero_one ℓ (rep_large_le_factor ℓ)⟩
  | .call d', h => by
    refine ⟨Ordinal.succ (Measure.rep ℓ d'), 0, Ordinal.succ_le_of_lt (h ℓ), ?_⟩
    change Measure.rep ℓ d'.unit ≤ _
    unfold bound
    rw [Depth.rep_unit, Ordinal.ofNat_zero, Ordinal.jpow_zero, Ordinal.jmul_one]
  | .loop pass, h => by
    obtain ⟨x, n, hx, hb⟩ := rep_measure_le_bound d pass h
    refine ⟨x, n + 1, hx, ?_⟩
    change Measure.rep ℓ (pass.measure * ℵ) ≤ _
    rw [Measure.rep_mul, ← bound_succ ℓ x n]
    exact Ordinal.jmul_le_jmul hb (rep_large_le_factor ℓ)
  | .wait pass, h => by
    obtain ⟨x, n, hx, hb⟩ := rep_measure_le_bound d pass h
    refine ⟨x, n + 1, hx, ?_⟩
    change Measure.rep ℓ (pass.measure * ▽ + pass.measure) ≤ _
    rw [Measure.rep_add, Measure.rep_mul, ← bound_succ ℓ x n]
    exact Ordinal.le_trans
      (Ordinal.nadd_le_nadd (Ordinal.jmul_le_jmul hb Ordinal.le_rfl) hb)
      (wait_le_jmul_factor ℓ _)
  | .seq a b, h => by
    obtain ⟨xa, na, hxa, ha⟩ := rep_measure_le_bound d a h.1
    obtain ⟨xb, nb, hxb, hb⟩ := rep_measure_le_bound d b h.2
    change ∃ (x : Fuel) (n : Nat), x ≤ Measure.rep ℓ d ∧
      Measure.rep ℓ (a.measure + b.measure) ≤ bound ℓ x n
    rw [Measure.rep_add]
    rcases Ordinal.le_total xa xb with hab | hba
    · refine ⟨xb, max na nb + 1, hxb, ?_⟩
      rw [← bound_succ ℓ xb (max na nb)]
      exact Ordinal.le_trans
        (Ordinal.nadd_le_nadd
          (Ordinal.le_trans ha (bound_mono ℓ hab (Nat.le_max_left na nb)))
          (Ordinal.le_trans hb (bound_mono ℓ Ordinal.le_rfl (Nat.le_max_right na nb))))
        (nadd_self_le_jmul_factor ℓ _)
    · refine ⟨xa, max na nb + 1, hxa, ?_⟩
      rw [← bound_succ ℓ xa (max na nb)]
      exact Ordinal.le_trans
        (Ordinal.nadd_le_nadd
          (Ordinal.le_trans ha (bound_mono ℓ Ordinal.le_rfl (Nat.le_max_left na nb)))
          (Ordinal.le_trans hb (bound_mono ℓ hba (Nat.le_max_right na nb))))
        (nadd_self_le_jmul_factor ℓ _)

end Unit

/-- The unit of a depth pays every cost whose calls are of lower depths. -/
theorem measure_le_unit {d : Depth} (κ : Cost) (h : κ.Below d) : κ.measure ≤ d.unit := fun ℓ => by
  obtain ⟨x, n, hx, hκ⟩ := rep_measure_le_bound ℓ d κ h
  rw [Depth.rep_unit]
  refine Ordinal.le_trans hκ
    (Ordinal.le_trans
      (Ordinal.jmul_le_jmul Ordinal.le_rfl (factor_pow_le_rep_unitBase ℓ n)) ?_)
  rw [← Ordinal.jpow_succ (rep_unitBase_pos ℓ)]
  exact Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.succ_le_succ hx)

end Cost

end Lantana.Budget
