/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Configuration

/-! # The readings of a crash registry

What a group of the crash registry says on traces, with no ghost state: the readings of the two
sides of its promises, of its link and of its dead state (`Readings`), and the reading of the
group's registry (`Readings.spec`): for some registered tags, the link and the until of every
registered promise, or the dead state. See `docs/crash-registry.md`, §1. -/

@[expose] public noncomputable section

namespace Lantana

open Iris.Std
open scoped Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event : Type}

variable (Expr State Event) in
/-- The readings of a group: of the two sides of a promise with each tag, of the link, and of
the dead state. -/
structure Readings (Tag : Type) where
  /-- The reading of the left side of a promise with tag `t`. -/
  left : Tag → TrProp (EventCfg Expr State Event)
  /-- The reading of the right side of a promise with tag `t`. -/
  goal : Tag → TrProp (EventCfg Expr State Event)
  /-- The reading of the link at the registered tags. -/
  linkSpec : OblMap Tag → TrProp (EventCfg Expr State Event)
  /-- The reading of the dead state. -/
  deadSpec : TrProp (EventCfg Expr State Event)

variable {Tag : Type}

/-- The reading of a group's registry: for some registered tags, the link's reading and, for
each registered promise, the until of its tag's readings; or the dead state's reading. -/
def Readings.spec (G : Readings Expr State Event Tag) : TrProp (EventCfg Expr State Event) :=
  (∃ₜ tags : OblMap Tag, G.linkSpec tags ∧ₜ
     ∀ₜ (k : OblId) (t : Tag), ⌜get? tags k = some t⌝ₜ →ₜ (G.left t Uₜ G.goal t)) ∨ₜ G.deadSpec

end CrashRegistry

end Lantana
