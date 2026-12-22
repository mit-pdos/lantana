/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.CertDischarge

/-! # Tests of the discharge before a store, paid by units

The closed theorems of `Lantana.HeapLang.Examples.CertDischarge.Budgeted` depend on the standard
axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.CertDischarge
open Lantana.HeapLang.Examples.CertDischarge.Budgeted

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.Budgeted.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.Budgeted.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.Budgeted.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.Budget.HeapLang.Examples.CertDischarge
