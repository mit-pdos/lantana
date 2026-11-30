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
public import Lantana.ToyMach.World
public import Lantana.ToyMach.Invariants
public import Lantana.ToyMach.Programs
public import Lantana.ToyMach.Safety

/-! # ToyMach

A toy machine with a power thread, harts and a device, whose threads crash together at a power
cut: the language (`Lang`), the order on programs (`Prog`), the steps of each kind of thread
(`Step`), the shape of the pool (`Shape`), the crashed threads (`Crash`), and the declared
fairness assumptions with the moves of each kind of step (`Fairness`); the ghost state and the
state interpretation (`Resources`), the weakest preconditions and the base lemmas
(`BaseLemmas`), and the rules for single instructions (`Rules`); the trace properties of its
theorem (`Spec`, `SpecNoStuck`), its closed world with adequacy (`World`), the invariants of
the safety properties with their guarantees (`Invariants`), the proofs of the four threads
and of the start (`Programs`), and the safety half of the toy's theorem (`Safety`).
-/
