/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Measure

/-! # Depths

The depth of a function is a measure above the depths of the functions it calls
(`Depth.above`); the gas of its body is of a depth between them (`Depth.inner`).  The unit of a
depth, `Depth.unit`, is the measure that a spec asks for each obligation of the bill.
See `docs/budget.md`, §3.

## Main statements
`Depth.above`, `Depth.inner`, `Depth.unit`, `Depth.lt_inner`, `Depth.lt_above`,
`Depth.inner_lt_above`, the tactics `depth_mem`, `depth_lt`, `depth_le` -/

@[expose] public noncomputable section

namespace Lantana

open Ordinals
open scoped Lantana.Measure Ordinals.Ordinal

/-- The depth of a function, a measure above the depths of the functions it calls.  The name marks
the role: a depth is not fuel, and a spec asks for its unit, `Depth.unit`. -/
abbrev Depth := Measure

namespace Depth

/-- The sum of the depths of a list: a depth at or above each of them. -/
def sum (ds : List Depth) : Depth := ds.foldr (· + ·) 0

/-- The depth of the gas of a function that calls functions of the depths `ds`: above each of
them. -/
def inner (ds : List Depth) : Depth := sum ds + 1

/-- The depth of a function that calls functions of the depths `ds`: above its gas. -/
def above (ds : List Depth) : Depth := inner ds + 1

theorem le_sum {d : Depth} {ds : List Depth} (h : d ∈ ds) : d ≤ sum ds := by
  induction ds with
  | nil => cases h
  | cons d₀ ds ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Measure.le_add_right _ _
    · exact Measure.le_trans (ih h) (Measure.le_add_left _ _)

theorem lt_inner {d : Depth} {ds : List Depth} (h : d ∈ ds) : d < inner ds :=
  Measure.lt_of_le_of_lt (le_sum h) (Measure.lt_add_one _)

theorem inner_lt_above (ds : List Depth) : inner ds < above ds := Measure.lt_add_one _

theorem lt_above {d : Depth} {ds : List Depth} (h : d ∈ ds) : d < above ds :=
  Measure.lt_trans (lt_inner h) (inner_lt_above ds)

/-- A measure above the sums and products of counts, `ℵ` and `▽`. -/
def unitBase : Measure := (▽ + ℵ) ^ ℵ

/-- The unit of the depth `d`. -/
def unit (d : Depth) : Measure := unitBase ^ (d + 1)

theorem rep_unit (ℓ : Layer) (d : Depth) :
    Measure.rep ℓ d.unit = Measure.rep ℓ unitBase ^ⱼ Ordinal.succ (Measure.rep ℓ d) := by
  unfold unit
  rw [Measure.rep_pow, Measure.rep_add, Measure.rep_ofNat]
  exact congrArg _ (Ordinal.nadd_one _)

theorem unit_le_unit {d' d : Depth} (h : d' ≤ d) : d'.unit ≤ d.unit := fun ℓ => by
  rw [rep_unit, rep_unit]
  exact Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.succ_le_succ (h ℓ))

end Depth

/-- `depth_mem` proves that a depth is in a list that is written out. -/
syntax "depth_mem" : tactic

macro_rules
  | `(tactic| depth_mem) => `(tactic| first
    | exact List.Mem.head _
    | (apply List.Mem.tail; depth_mem))

/-- `depth_lt` proves that a depth is below the inner depth or the depth of a function that
calls it, or finds the comparison among the hypotheses. -/
macro "depth_lt" : tactic =>
  `(tactic| first
    | assumption
    | exact Depth.inner_lt_above _
    | (apply Depth.lt_inner; depth_mem)
    | (apply Depth.lt_above; depth_mem))

/-- `depth_le` proves that a depth is at or below itself or a depth that `depth_lt` finds
above it, or finds the comparison among the hypotheses. -/
macro "depth_le" : tactic =>
  `(tactic| first
    | assumption
    | exact Measure.le_refl _
    | exact Measure.le_of_lt (by depth_lt))

end Lantana
