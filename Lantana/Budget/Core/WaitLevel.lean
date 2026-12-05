/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Ordinal

/-! # Wait levels

A wait level `w` says which obligations a call may wait for.  It takes two fuel layers: the funds
of the code that runs at `w` are at `w.fundLayer`, and the obligations of the level are created
at `w.oblLayer`, above the funds of their level and of the levels below.
See `docs/budget.md`, §2. -/

@[expose] public noncomputable section

namespace Lantana

open Ordinals

/-- A wait level: the code that runs at `w` waits only for obligations below `w.fundLayer`. -/
abbrev WaitLevel := Layer

namespace WaitLevel

/-- The layer of the funds of the wait level `w`. -/
def fundLayer (w : WaitLevel) : Layer := 2 * w + 1

/-- The layer at which the obligations of the wait level `v` are created. -/
def oblLayer (v : WaitLevel) : Layer := 2 * v + 2

theorem fundLayer_pos (w : WaitLevel) : 0 < w.fundLayer :=
  Ordinal.lt_of_le_of_lt (Ordinal.zero_le _) (Ordinal.lt_add_of_pos_right _ Ordinal.zero_lt_one)

/-- The obligations of a level pay the code of that level and of the levels below. -/
theorem fundLayer_lt_oblLayer {w v : WaitLevel} (h : w ≤ v) : w.fundLayer < v.oblLayer := by
  have h12 : (1 : Layer) < 2 := Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)
  refine Ordinal.lt_of_lt_of_le (Ordinal.add_lt_add_left h12 (2 * w)) ?_
  unfold oblLayer
  rw [← Ordinal.mul_succ, ← Ordinal.mul_succ]
  exact Ordinal.mul_le_mul_left (Ordinal.succ_le_succ h) 2

/-- The code of a level may wait for the obligations of the levels below. -/
theorem oblLayer_lt_fundLayer {v w : WaitLevel} (h : v < w) : v.oblLayer < w.fundLayer := by
  unfold oblLayer fundLayer
  rw [← Ordinal.mul_succ]
  exact Ordinal.lt_of_le_of_lt (Ordinal.mul_le_mul_left (Ordinal.succ_le_of_lt h) 2)
    (Ordinal.lt_add_of_pos_right _ Ordinal.zero_lt_one)

theorem fundLayer_lt_fundLayer {w' w : WaitLevel} (h : w' < w) : w'.fundLayer < w.fundLayer :=
  Ordinal.lt_trans (fundLayer_lt_oblLayer Ordinal.le_rfl) (oblLayer_lt_fundLayer h)

theorem fundLayer_le_fundLayer {w' w : WaitLevel} (h : w' ≤ w) : w'.fundLayer ≤ w.fundLayer := by
  unfold fundLayer
  rw [Ordinal.add_one_eq_succ, Ordinal.add_one_eq_succ]
  exact Ordinal.succ_le_succ (Ordinal.mul_le_mul_left h 2)

end WaitLevel

end Lantana
