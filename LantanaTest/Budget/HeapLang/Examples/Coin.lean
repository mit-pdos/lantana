/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.Coin

/-! # Tests of the thread that waits for a fair coin, paid by units

The closed theorem of `Lantana.HeapLang.Examples.Coin.Budgeted` depends on the standard axioms
only. -/

namespace LantanaTest.Budget.HeapLang.Examples.Coin
open Lantana.HeapLang.Examples.Coin.Budgeted

/--
info: 'Lantana.HeapLang.Examples.Coin.Budgeted.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

end LantanaTest.Budget.HeapLang.Examples.Coin
