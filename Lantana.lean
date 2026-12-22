/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Lantana.Prelude
public import Lantana.Temporal
public import Lantana.Algebra
public import Lantana.Upstream
public import Lantana.IProp
public import Lantana.Model
public import Lantana.Lib
public import Lantana.ProgramLogic
public import Lantana.ProofMode
public import Lantana.Extensions
public import Lantana.HeapLang
public import Lantana.ToyMach
public import Lantana.Budget
public import Lantana.Examples

/-! # Lantana: a separation logic for liveness, with its languages, examples and budgets

The layers, each importing only the earlier ones: `Init`, `Prelude`, `Temporal`, `Algebra`,
`Upstream`, `IProp`, `Lib`, `Model`, `ProgramLogic`, `ProofMode`, `Extensions`; above them the
languages `HeapLang` and `ToyMach`, the examples of small languages (`Examples`) and the budget
framework (`Budget`). -/
