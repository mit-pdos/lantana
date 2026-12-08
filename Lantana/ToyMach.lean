/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Lang
public import Lantana.ToyMach.Prog
public import Lantana.ToyMach.Step
public import Lantana.ToyMach.Shape
public import Lantana.ToyMach.Spec
public import Lantana.ToyMach.Runs
public import Lantana.ToyMach.SpecBytes
public import Lantana.ToyMach.BytesLive

/-! # ToyMach

A toy machine with a power thread, harts and a device, whose threads crash together at a power
cut: the language with its declared fairness assumptions, the program logic over a state
interpretation that holds every thread's bill, and the theorem on the runs of two harts and a
device (`toy_theorem`).
See `docs/toymach.md`, which names the file of each part. -/
