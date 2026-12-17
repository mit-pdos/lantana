/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Measure
public import Lantana.Budget.Core.Layer
public import Lantana.Budget.Core.Depth
public import Lantana.Budget.Core.Cost
public import Lantana.Budget.Core.Fund
public import Lantana.Budget.Core.Gas

/-! # The budget framework

The core of the budget framework, generic in the language: the order of measures, the
comparisons of layers, the depths of functions, the costs of code, the units and funds that pay
them, and gas and clocks.  A specification asks a unit of a depth where it would ask fuel of a
measure that the prover chose.  The ranks of the budget's assertions have their own module,
`Lantana.Budget.Core.Ranks`.
See `docs/budget.md`. -/
