/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Claims
public import LantanaTest.Foundations.ClaimsFlat
public import LantanaTest.Foundations.ClaimsTower
public import LantanaTest.Foundations.Storage
public import LantanaTest.Foundations.Callback
public import LantanaTest.Foundations.CallbackFlat
public import LantanaTest.Foundations.CallbackTower
public import LantanaTest.Foundations.FormulaCallback

/-! Tests of each side of the foundations (`scripts/check-foundations.py`, `FOUNDATIONS`): claims
about `lWP` over an abstract model (`Claims`, knowledge), at the flat model (`ClaimsFlat`,
knowledge) and at a rank of the tower (`ClaimsTower`, combined); higher-order storage by ranks
alone (`Storage`, ranks); a reentrant callback over any model (`Callback`, knowledge), at the
flat model (`CallbackFlat`, knowledge), at a rank of the tower (`CallbackTower`, combined) and
at a world of formulas (`FormulaCallback`, combined), with closed theorems at each of the last
three. -/
