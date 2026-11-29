/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Events.Lang
public import LantanaTest.Events.Step
public import LantanaTest.Events.Run
public import LantanaTest.Events.Adequacy

/-! A language whose steps emit events, verified end to end: the language and its state
interpretation (`Lang`), the step rule and the counter (`Step`), runs in the thread system of
runs (`Run`), and the property of the events so far with the end-to-end theorem (`Adequacy`). -/
