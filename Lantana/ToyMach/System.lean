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
public import Lantana.ToyMach.System.World
public import Lantana.ToyMach.System.Programs

/-! # The verified system of ToyMach

The toy's system at a signature `S : ToyMach.Sig`: the crash registry of each era with the
power-on, the invariants of the safety properties, and the power cut on the registry.
See `docs/toymach.md`, §4. -/
