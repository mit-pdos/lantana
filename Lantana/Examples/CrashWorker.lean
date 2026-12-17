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
language and its world, the step rule, the killer, the worker, the reviver and the liveness of the
closed systems. See `docs/adequacy.md`, §6. -/
