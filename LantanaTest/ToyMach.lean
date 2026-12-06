/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ToyMach.Lang
public import LantanaTest.ToyMach.Rules
public import LantanaTest.ToyMach.World
public import LantanaTest.ToyMach.Safety
public import LantanaTest.ToyMach.Fair
public import LantanaTest.ToyMach.Bill
public import LantanaTest.ToyMach.Halted
public import LantanaTest.ToyMach.Era
public import LantanaTest.ToyMach.Harts
public import LantanaTest.ToyMach.Device
public import LantanaTest.ToyMach.Out
public import LantanaTest.ToyMach.Runs
public import LantanaTest.ToyMach.Liveness
public import LantanaTest.ToyMach.Budget

/-! Tests for ToyMach, one file for each part of `docs/toymach.md`: the language, the rules, the
closed world, the safety items, the rules at exact counts, the bills, the halted harts, the
crash registry of an era, the harts, the device, the emitted bytes, the runs, the liveness
items, and the same theorem with units of the budget framework (`docs/budget.md`, §10). -/
