/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.FUpd
public import Lantana.BaseLogic.Mask.Invariants

/-! # Invariants

`inv N P` is `Lantana.Mask.inv`: the invariant `P` in the namespace `N`, at the label `c` that
`P` is stored under (`Stored P c`); `invL N c` is the handle of the label. The rules are
Iris-Lean's without the later (`inv_alloc`, `inv_alloc_open`, `inv_acc`, `inv_acc_strong`,
`inv_open_fupd`); `iinv` opens a handle. The handle records its label exactly, so there is no
`inv_iff` (`NoStepIndex/Examples/ProgramLogic/Basics/InvNotCovariant.lean`). -/

public section

namespace Lantana

export Mask (invL inv inv_alloc inv_alloc_open inv_acc inv_acc_strong inv_open_fupd)

end Lantana
