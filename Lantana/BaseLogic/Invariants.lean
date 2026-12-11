/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.FUpd
public import NoStepIndex.Mask.Invariants

/-! # Invariants

`inv N P` is `NoStepIndex.Mask.inv`: the invariant `P` in the namespace `N`, at the rank `r`
found by `HasRank P r`; the handle has rank `Rank.succ r` (`HasRank.inv`) and does not fit at `r`
(`not_fits_inv`, `floor_inv`). The rules are Iris-Lean's without the later (`inv_alloc`,
`inv_alloc_open`, `inv_acc`, `inv_acc_strong`, `inv_open_fupd`), for a rank in the domain
(`InDomain GF r`); `iinv` opens a handle. The handle records its body exactly, so there is no
`inv_iff` (`NoStepIndex/Examples/InvNotCovariant.lean`). -/

public section

namespace Lantana

export NoStepIndex.Mask (inv inv_alloc inv_alloc_open inv_acc inv_acc_strong inv_open_fupd
  floor_inv not_fits_inv)

end Lantana
