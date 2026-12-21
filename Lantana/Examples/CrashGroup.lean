/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashGroup.Lang
public import Lantana.Examples.CrashGroup.Step
public import Lantana.Examples.CrashGroup.Group
public import Lantana.Examples.CrashGroup.Killer
public import Lantana.Examples.CrashGroup.Worker
public import Lantana.Examples.CrashGroup.Adequacy

/-! # A group of workers that crash together

A group of workers that one step crashes together, verified end to end on the crash registry: the
language and its ghost state, the step rule, the group and its membership invariant, the killer,
a worker, and the liveness of the closed system at the standard core. See `docs/adequacy.md`,
§6.1. -/
