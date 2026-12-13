/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Algebra.AuthMra
public import Lantana.BaseLogic.Ghost.Own

/-! # Lock levels

The ghost state of the levels of the ticket locks: authoritative monotone knowledge of a layer
(`AuthMra (· ≤ ·)` on `Layer`). The authority `lockLevel γ dq ℓ` owns the current level `ℓ`, which
can only grow (`lockLevel_update`); `lockLevelLb γ ℓ` knows that the level is at least `ℓ`.
The camera is in `Type 1` (layers are `Ordinal.{0}`); a ghost signature of a higher universe
holds it lifted, with the instance `ElemG.ofEqLift`.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Lantana.AuthMra NoStepIndex

/-- The order of layers. -/
abbrev LayerLe : Layer → Layer → Prop := (· ≤ ·)

/-- The camera of the lock levels. -/
abbrev LockLevelR : Type 1 := AuthMra LayerLe

/-- The camera of the lock levels is in the ghost signature `G`. -/
class LockLevelG_gen (G : GSig) where
  elem : Ghost.ElemG G LockLevelR

attribute [reducible, instance] LockLevelG_gen.elem

section LockLevel
variable {PROP : Type _} {G : GSig} [GhostG PROP G] [LockLevelG_gen G]

/-- The fraction `dq` of the authority of the level `γ`, at `ℓ`. -/
def lockLevel (γ : GName) (dq : DFrac) (ℓ : Layer) : PROP :=
  iOwn (A := LockLevelR) γ (●AM{dq}[LayerLe] ℓ)

/-- The level `γ` is at least `ℓ`. -/
def lockLevelLb (γ : GName) (ℓ : Layer) : PROP :=
  iOwn (A := LockLevelR) γ (◯AM[LayerLe] ℓ)

instance lockLevelLb_persistent (γ : GName) (ℓ : Layer) :
    Persistent (lockLevelLb (PROP := PROP) γ ℓ) := by
  unfold lockLevelLb; infer_instance

instance lockLevel_discard_persistent (γ : GName) (ℓ : Layer) :
    Persistent (lockLevel (PROP := PROP) γ .discard ℓ) := by
  unfold lockLevel; infer_instance

/-- A new level. -/
theorem lockLevel_alloc (ℓ : Layer) : ⊢@{PROP} |==> ∃ γ : GName, lockLevel γ (.own 1) ℓ := by
  unfold lockLevel
  exact iOwn_alloc (A := LockLevelR) _ auth_valid

/-- The authority knows its level. -/
theorem lockLevelLb_of_lockLevel (γ : GName) (dq : DFrac) (ℓ : Layer) :
    lockLevel (PROP := PROP) γ dq ℓ ⊢ lockLevelLb γ ℓ := by
  unfold lockLevel lockLevelLb
  exact iOwn_mono (inc dq ℓ)

/-- The authority knows its level, and keeps it. -/
theorem lockLevel_get_lockLevelLb (γ : GName) (dq : DFrac) (ℓ : Layer) :
    lockLevel (PROP := PROP) γ dq ℓ ⊢ lockLevel γ dq ℓ ∗ lockLevelLb γ ℓ := by
  unfold lockLevel lockLevelLb
  conv => lhs; rw [auth_know_op]
  exact iOwn_op.mp

/-- What is known is below the level. -/
theorem lockLevel_lockLevelLb_valid (γ : GName) (dq : DFrac) (ℓ ℓ' : Layer) :
    lockLevel (PROP := PROP) γ dq ℓ ⊢ lockLevelLb γ ℓ' -∗ lockLevel γ dq ℓ ∗ ⌜ℓ' ≤ ℓ⌝ := by
  unfold lockLevel lockLevelLb
  iintro H1 #H2
  ihave H := iOwn_valid_r (A := LockLevelR) (a := (●AM{dq}[LayerLe] ℓ) • (◯AM[LayerLe] ℓ'))
    $$ [H1 H2]
  · iapply iOwn_op.mpr
    iframe H1
    iexact H2
  icases H with ⟨H, %h⟩
  icases iOwn_op.mp $$ H with ⟨H1, -⟩
  iframe H1
  ipureintro
  exact (both_dfrac_valid.mp h).2

/-- The level grows. -/
theorem lockLevel_update (γ : GName) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ ≤ ℓ₂) :
    lockLevel (PROP := PROP) γ (.own 1) ℓ₁ ⊢ |==> lockLevel γ (.own 1) ℓ₂ := by
  unfold lockLevel
  exact iOwn_update (update h)

/-- The authority becomes read-only. -/
theorem lockLevel_persist (γ : GName) (dq : DFrac) (ℓ : Layer) :
    lockLevel (PROP := PROP) γ dq ℓ ⊢ |==> lockLevel γ .discard ℓ := by
  unfold lockLevel
  exact iOwn_update (auth_persist ℓ dq)



end LockLevel

end Lantana
