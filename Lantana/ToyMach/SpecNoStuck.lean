/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Lang
public import Lantana.Trace.Adequacy.RunStep

/-! # ToyMach: no thread is stuck

The first of the toy's trace properties, beside the others in `Lantana.ToyMach.Spec`: always, no
thread of the pool is stuck (`noStuck`).  It is stated apart because the predicate
`Cfg.NotStuck` (every thread of the pool is a value or can step) is defined in the adequacy
layer, which imports the program logic.
See `docs/toymach.md`, §4. -/

@[expose] public section

namespace Lantana.ToyMach

open scoped Lantana.TrProp

/-- Always, no thread of the pool is stuck. -/
def noStuck : TrProp (EventCfg Expr State Event) :=
  □ₜ TrProp.atomic fun c => c.cfg.NotStuck

end Lantana.ToyMach
