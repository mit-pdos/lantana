/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.Foundations.Claims
public import Lantana.Examples.Foundations.ClaimsFlat
public import Lantana.Examples.Foundations.ClaimsTower
public import Lantana.Examples.Foundations.Storage
public import Lantana.Examples.Foundations.Callback
public import Lantana.Examples.Foundations.CallbackFlat
public import Lantana.Examples.Foundations.CallbackTower
public import Lantana.Examples.Foundations.FormulaCallback

/-! # The two foundations, apart and together

Each side of the foundations on a small program: claims about `lWP` over any model, at the flat
model and at a rank of the tower; higher-order storage by ranks alone; and a reentrant callback
over any model, at the flat model, at a rank of the tower and at a world of formulas, with closed
theorems at each of the last three. See `docs/program-logic.md`, §2.5. -/
