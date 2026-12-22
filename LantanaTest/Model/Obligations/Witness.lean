/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.Witness

/-! # Tests of witnesses

The condition of an assigned witness, decided at a discharged one. See
`Lantana/Model/Obligations/Witness.lean`. -/

@[expose] public section

namespace LantanaTest.Model.Obligations.Witness

open Lantana Lantana.Model

example : decide (Witness.CondAssigned 0 .discharged) = false := rfl

end LantanaTest.Model.Obligations.Witness

end
