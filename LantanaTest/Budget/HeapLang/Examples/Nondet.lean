/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.Nondet

/-! # Tests of the nested waits to a nondeterministic depth, paid by units

The closed theorems of `Lantana.HeapLang.Examples.Nondet.Budgeted` depend on the standard axioms
only. -/

namespace LantanaTest.Budget.HeapLang.Examples.Nondet
open Lantana.HeapLang.Examples.Nondet.Budgeted

/--
info: 'Lantana.HeapLang.Examples.Nondet.Budgeted.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.Nondet.Budgeted.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

end LantanaTest.Budget.HeapLang.Examples.Nondet
