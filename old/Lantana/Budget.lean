/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core
public import Lantana.Budget.Core.Ranks
public import Lantana.Budget.HeapLang
public import Lantana.Budget.HeapLang.Examples
public import Lantana.Budget.ToyMach
public import Lantana.Budget.ToyMach.System

/-! # Budgets

The whole budget tree: the framework, generic in the language, with the ranks of its assertions;
the budgeted HeapLang with its examples; the budgeted ToyMach with its verified system.  The tree
spans the two languages, so this entry sits above both, as `Lantana` does
(`scripts/check-imports.sh`), and no module of the library but the root imports it.
See `docs/budget.md`, §9. -/
