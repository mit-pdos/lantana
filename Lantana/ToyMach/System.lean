/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.EraRegistry
public import Lantana.ToyMach.System.Invariants
public import Lantana.ToyMach.System.EraCut
public import Lantana.ToyMach.System.Wait
public import Lantana.ToyMach.System.Harts
public import Lantana.ToyMach.System.Device
public import Lantana.ToyMach.System.Programs
public import Lantana.ToyMach.System.World
public import Lantana.ToyMach.System.Liveness

/-! # The verified system of ToyMach

The toy's system, a development at one world of the tower: the eras' crash registries, the
invariants, the cut, the wait, the two harts, the device and the power thread with the start
(`toy_start`); the closed world `ToyGF` with adequacy at it, and the toy's theorem
(`toy_theorem`). See `docs/toymach.md`. -/
