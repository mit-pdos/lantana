/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Lang
public import Lantana.ToyMach.Prog
public import Lantana.ToyMach.Step
public import Lantana.ToyMach.Shape
public import Lantana.ToyMach.Crash
public import Lantana.ToyMach.Fairness
public import Lantana.ToyMach.Resources
public import Lantana.ToyMach.Ledger
public import Lantana.ToyMach.BaseLemmas
public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.Spec
public import Lantana.ToyMach.Runs
public import Lantana.ToyMach.BytesLive
public import Lantana.ToyMach.Readings
public import Lantana.ToyMach.Safety
public import Lantana.ToyMach.Liveness
public import Lantana.ToyMach.Init
public import Lantana.ToyMach.Ranks

/-! # ToyMach

A toy machine with a power thread, harts and a device, whose threads crash together at a power
cut: the language with its declared fairness assumptions, the program logic over a state
interpretation that holds every thread's bill, the readings of the system's formulas on traces,
and the steps on traces from them to the toy's theorem, stated over the common interface;
`Ranks` has the toy's ghost state at a world and its ranks.  The verified system, a development
at one world of the tower, has its own entry, `Lantana.ToyMach.System`: the two harts, the device
and the power thread with their invariants and the eras' crash registries, the closed world
`ToyGF` and the toy's theorem (`toy_theorem`).
See `docs/toymach.md`, which names the file of each part. -/
