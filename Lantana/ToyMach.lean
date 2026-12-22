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
public import Lantana.ToyMach.Spec
public import Lantana.ToyMach.Runs
public import Lantana.ToyMach.BytesLive
public import Lantana.ToyMach.Resources
public import Lantana.ToyMach.Ledger
public import Lantana.ToyMach.Init
public import Lantana.ToyMach.Readings
public import Lantana.ToyMach.Safety
public import Lantana.ToyMach.Liveness
public import Lantana.ToyMach.BaseLemmas
public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.Sig
public import Lantana.ToyMach.System

/-! # ToyMach: a machine whose threads crash together at a power cut

The machine has a power thread, harts and a device. The layer holds its steps, its pool, its
crashed threads, its fair actions, its specification over runs, its ghost state, ledger and state
interpretation in the program logic, and its signature (`Lantana.ToyMach.Sig`). The verified
system and the toy's theorem have their own entry, `Lantana.ToyMach.System`.
See `docs/toymach.md`. -/
