/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import Lantana.Algebra.AuthMra
public import Lantana.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Lock levels

The ghost state of the levels of the ticket locks, in the form of the package's
`NoStepIndex.Lib.MonoNat`: authoritative monotone knowledge of a layer (`AuthMra (· ≤ ·)` on
`Layer`). The authority `lockLevel γ dq ℓ` owns the current level `ℓ`, which can only grow
(`lockLevel_update`); `lockLevelLb γ ℓ` knows that the level is at least `ℓ`. The base has them
when `Component (GenMap LockLevelR) B`. The algebra is in `Type 1`, as layers are `Ordinal.{0}`,
and is a component of the base with no lift. They have the rank zero, so an invariant of any rank
stores them.

## Main statements
`lockLevel_alloc`, `lockLevel_lockLevelLb_valid`, `lockLevel_update` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex
open scoped Lantana.AuthMra

/-- The order of layers. -/
abbrev LayerLe : Layer → Layer → Prop := (· ≤ ·)

/-- The algebra of the lock levels. -/
abbrev LockLevelR : Type 1 := AuthMra LayerLe

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  [Component (GenMap LockLevelR) B]

/-- The fraction `dq` of the authority of the level named `γ`, at `ℓ`. -/
def lockLevel (γ : GName) (dq : DFrac) (ℓ : Layer) : iProp B GF :=
  ownBaseNamed γ (●AM{dq}[LayerLe] ℓ : LockLevelR)

/-- The level named `γ` is at least `ℓ`. -/
def lockLevelLb (γ : GName) (ℓ : Layer) : iProp B GF :=
  ownBaseNamed γ (◯AM[LayerLe] ℓ : LockLevelR)

variable {γ : GName} {dq : DFrac} {ℓ ℓ' ℓ₁ ℓ₂ : Layer}

instance HasRank.lockLevel (γ : GName) (dq : DFrac) (ℓ : Layer) :
    HasRank (lockLevel γ dq ℓ : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

instance HasRank.lockLevelLb (γ : GName) (ℓ : Layer) :
    HasRank (lockLevelLb γ ℓ : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A lower bound of a level is persistent. -/
instance lockLevelLb_persistent (γ : GName) (ℓ : Layer) :
    Persistent (lockLevelLb γ ℓ : iProp B GF) := by
  unfold lockLevelLb; infer_instance

/-- The discarded authority of a level is persistent. -/
instance lockLevel_discard_persistent (γ : GName) (ℓ : Layer) :
    Persistent (lockLevel γ .discard ℓ : iProp B GF) := by
  unfold lockLevel; infer_instance

theorem lockLevel_alloc (ℓ : Layer) : ⊢ (|==> ∃ γ, lockLevel γ (.own 1) ℓ : iProp B GF) :=
  ownBaseNamed_alloc AuthMra.auth_valid

theorem lockLevelLb_of_lockLevel : lockLevel γ dq ℓ ⊢ (lockLevelLb γ ℓ : iProp B GF) :=
  ownNamed_mono (inc_iff_ord.mp (AuthMra.know_inc_auth dq ℓ))

theorem lockLevel_get_lockLevelLb :
    lockLevel γ dq ℓ ⊢ (lockLevel γ dq ℓ ∗ lockLevelLb γ ℓ : iProp B GF) := by
  unfold lockLevel lockLevelLb
  conv => lhs; rw [AuthMra.auth_know_op]
  exact ownNamed_op.1

theorem lockLevel_lockLevelLb_valid :
    lockLevel γ dq ℓ ∗ lockLevelLb γ ℓ' ⊢ (lockLevel γ dq ℓ ∗ ⌜ℓ' ≤ ℓ⌝ : iProp B GF) :=
  (and_intro sep_elim_left (ownNamed_valid_op.trans (pure_mono fun h =>
    (AuthMra.both_dfrac_valid.mp h).2))).trans persistent_and_sep_mp

theorem lockLevel_update (h : ℓ₁ ≤ ℓ₂) :
    lockLevel γ (.own 1) ℓ₁ ⊢ (|==> lockLevel γ (.own 1) ℓ₂ : iProp B GF) :=
  ownNamed_update (AuthMra.update h)

theorem lockLevel_persist : lockLevel γ dq ℓ ⊢ (|==> lockLevel γ .discard ℓ : iProp B GF) :=
  ownNamed_update (AuthMra.auth_persist ℓ dq)

end Lantana

end
