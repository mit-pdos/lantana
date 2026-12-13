/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Level
public import Lantana.Prelude.Ordinal

/-! # The ordinals as levels

The ordinals of every universe are an order of levels (`Ordinal.instLevel`), with no rank: a
development over a model without ranks orders its temporal evidence by them. On the tower the
ranks give the levels (`Level.ofRank`, `Lantana/BaseLogic/Ranks/Level.lean`). -/

@[expose] public noncomputable section

namespace Lantana

open Ordinals

universe u

/-- The ordinals are an order of levels. -/
instance Ordinal.instLevel : Level Ordinal.{u} where
  toLT := inferInstance
  toLE := inferInstance
  lt_wf := Ordinal.lt_wf
  lt_trans := Ordinal.lt_trans
  lt_trichotomy := Ordinal.lt_trichotomy
  le_iff_lt_or_eq := Ordinal.le_iff_lt_or_eq
  succ := Ordinal.succ
  lt_succ := Ordinal.lt_succ
  succ_le_of_lt := Ordinal.succ_le_of_lt
  zero := 0
  zero_le := Ordinal.zero_le

end Lantana
