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

/-! The toy machine's language: concrete steps, the shape of the pool, the crashed threads at a
cut, and the moves of the declared assumptions (`Lang`); the rules for single instructions, the
secondary's and the device's loops, and the axioms of the base lemmas (`Rules`); the trace
properties and the closed world (`World`); the safety items of the toy's theorem and the axioms
of its proofs (`Safety`); the rules at exact counts, those of the steps that attempt an assumption,
and the secondary's wait on a fairness witness (`Fair`); the bills, the fuel that pays for them and
the ledger's operations, as model updates (`Bill`); the mirror of a halted hart, its record, its
reading against the state interpretation and its guarantee (`Halted`); the crash registry of an
era, the guarantees of its group, the power-on and the power cut on it, and a hart's reading of
its promise (`Era`); the two harts' programs with their promises, from what the power-on hands
out (`Harts`); the guarantees of the device's standing promise and the device's loop from what
the power-on hands out (`Device`); the bytes an era has emitted as a monotone list, its shares, a
snapshot after a pop and its guarantee (`Out`); the facts of the machine's runs and item 5 on
traces from an assumed premise (`Runs`); and items 4 and 5, the toy's theorem and its corollary
(`Liveness`). -/
