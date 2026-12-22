/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.Liveness

/-! # Tests of the toy's theorem with units

The axioms of the toy's three theorems from the proofs with units.
See `docs/budget.md`, §10. -/

namespace LantanaTest.Budget.ToyMach

open Lantana.ToyMach

/--
info: 'Lantana.ToyMach.Budgeted.toy_theorem' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.toy_theorem

/--
info: 'Lantana.ToyMach.Budgeted.toy_theorem_of_strongFair' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.toy_theorem_of_strongFair

/--
info: 'Lantana.ToyMach.Budgeted.toy_corollary' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.toy_corollary

end LantanaTest.Budget.ToyMach
