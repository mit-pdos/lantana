/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.EraRegistry
public import Lantana.Budget.ToyMach.System.Wait
public import Lantana.Budget.ToyMach.System.Harts
public import Lantana.Budget.ToyMach.System.Device
public import Lantana.Budget.ToyMach.System.Programs
public import Lantana.Budget.ToyMach.System.Liveness

/-! # The verified system of ToyMach with units

The verified system with units at a signature `S : ToyMach.Sig` and a knowledge: the eras'
promises with a unit (`eraPromise`), the waits, the two harts, the device and the power thread
with the start (`toy_start`), and the toy's theorem from them at the closed signature `systemSig`
(`toy_theorem`). -/
