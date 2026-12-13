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
public import Lantana.ToyMach.BaseLemmas
public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.Spec
public import Lantana.ToyMach.SpecNoStuck
public import Lantana.ToyMach.Init
public import Lantana.ToyMach.Invariants
public import Lantana.ToyMach.Programs
public import Lantana.ToyMach.Safety
public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.Wait
public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.EraCut
public import Lantana.ToyMach.Harts
public import Lantana.ToyMach.Device
public import Lantana.ToyMach.Runs
public import Lantana.ToyMach.SpecBytes
public import Lantana.ToyMach.BytesLive
public import Lantana.ToyMach.Liveness
public import Lantana.ToyMach.Ranks

/-! # ToyMach

A toy machine with a power thread, harts and a device, whose threads crash together at a power
cut: the language with its declared fairness assumptions, the program logic over a state
interpretation that holds every thread's bill, and the theorem on the runs of two harts and a
device (`toy_theorem`).  They are stated over the common interface; `Ranks` has the ranks of the
assertions in the tower, the closed world and the toy's theorem.
See `docs/toymach.md`, which names the file of each part. -/
