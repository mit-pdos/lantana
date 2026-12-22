/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Iris.ProofMode

/-! # An entailment from `emp` asserted as its conclusion

Iris-Lean asserts a Lean hypothesis `⊢ P` as `P` (`asEmpValidEmpValid`) and `P ⊢ Q` as the wand
`P -∗ Q` (`asEmpValid_entails`), so `emp ⊢ P` as `emp -∗ P`. At any BI, `emp ⊢ P` is asserted as
`P` here, as `⊢ P` is, before Iris-Lean's form of an entailment is tried: so `ihave H := h` takes
a hypothesis held at `emp` as its conclusion, and `iapply true_intro` closes the goal `True`.

## Main statements
`asEmpValid_emp_entails` -/

@[expose] public section

namespace Iris.ProofMode
open Iris.BI

/-- A Lean hypothesis `emp ⊢ P` is asserted as `P`, as `⊢ P` is. Of priority `default + 5`, so
that it is tried before Iris-Lean's `asEmpValid_entails`. -/
instance (priority := default + 5) asEmpValid_emp_entails {PROP : Type _} [bi : BI PROP]
    (io ioP : InOut) (P : PROP) : AsEmpValid0 .into (emp ⊢ P) io PROP bi ioP P where
  as_emp_valid_0 := ⟨⟨fun _ h => h, fun h => nomatch h⟩⟩

end Iris.ProofMode

end
