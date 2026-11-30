/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashGroup.Lang
public import LantanaTest.CrashGroup.Step
public import LantanaTest.CrashGroup.Group
public import LantanaTest.CrashGroup.Killer
public import LantanaTest.CrashGroup.Worker
public import LantanaTest.CrashGroup.Adequacy

/-! A group of workers that one step crashes together, verified end to end on the crash
registry: the language, its world and its state interpretation (`Lang`), the step rule (`Step`),
the group and its membership invariant (`Group`), the killer (`Killer`), a worker (`Worker`) and
the liveness of the closed system (`Adequacy`). -/
