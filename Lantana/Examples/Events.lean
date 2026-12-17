/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.Events.Lang
public import Lantana.Examples.Events.Step
public import Lantana.Examples.Events.Run
public import Lantana.Examples.Events.Adequacy

/-! # A language whose steps emit events

A counter that emits the numbers it passes that are not `2` modulo `3`, verified end to end:
the language and its world (`Lang`), the step rule (`Step`), its runs (`Run`), and the events so
far as a guarantee with the closed theorem (`Adequacy`). -/
