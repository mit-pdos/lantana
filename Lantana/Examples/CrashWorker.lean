/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashWorker.Lang
public import Lantana.Examples.CrashWorker.Step
public import Lantana.Examples.CrashWorker.Kill
public import Lantana.Examples.CrashWorker.Worker
public import Lantana.Examples.CrashWorker.Reviver
public import Lantana.Examples.CrashWorker.Adequacy

/-! # A worker that crashes

A language whose worker thread a killer crashes and a reviver revives, verified end to end: the
language and its world (`Lang`), the step rule (`Step`), the killer (`Kill`), the worker
(`Worker`), the reviver (`Reviver`) and the liveness of the closed systems (`Adequacy`). See
`docs/adequacy.md`, §6. -/
