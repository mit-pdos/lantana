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
public import Lantana.ToyMach.RulesAt
public import Lantana.ToyMach.Wait
public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.EraCut
public import Lantana.ToyMach.Harts
public import Lantana.ToyMach.Device
public import Lantana.ToyMach.Runs
public import Lantana.ToyMach.SpecBytes
public import Lantana.ToyMach.BytesLive

/-! # ToyMach

A toy machine with a power thread, harts and a device, whose threads crash together at a power
cut: the language (`Lang`), the order on programs (`Prog`), the steps of each kind of thread
(`Step`), the shape of the pool (`Shape`), the crashed threads (`Crash`), and the declared
fairness assumptions with the moves of each kind of step and the counts after it (`Fairness`);
the ghost state and the state interpretation (`Resources`), the weakest preconditions and the
base lemmas (`BaseLemmas`), the rules for single instructions (`Rules`), and the rules at exact
counts with those of the steps that attempt an assumption (`RulesAt`); the trace properties of
its theorem (`Spec`, `SpecNoStuck`), its closed world with adequacy (`World`), the invariants of
the safety properties with their guarantees (`Invariants`), the proofs of the four threads and
of the start (`Programs`), the safety half of the toy's theorem (`Safety`), the secondary's
wait for the flag on a fairness witness (`Wait`), each era as a group of the crash registry,
with the power-on on it (`EraRegistry`), the power cut on it (`EraCut`), the two harts'
programs with their promises (`Harts`), and the device's loop with its standing promise
(`Device`); the facts of the machine's runs that need no logic
(`Runs`), and item 5 of the theorem (`SpecBytes`) with its derivation on traces (`BytesLive`).
-/
