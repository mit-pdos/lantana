/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Lib.GhostVar

/-! # Ghost variables at a component

The ghost variables of `Lantana/Lib/GhostVar.lean` with no name: the variable is a component `c`
of the base, given explicitly. `ghostVarAt c dq a` owns the fraction `dq` of a variable that
holds `a`. The algebra of a variable has no unit, so the component is its option. A development
fixes such a variable once, in its base, where a named one is allocated under a fresh name; so
the laws are those of the named variables but allocation, which the initial element of the base
replaces (`ghostVarAt_init_valid`). It has the rank zero, so an invariant of any rank stores it.

## Main statements
`ghostVarAt`, `ghostVarAt_agree`, `ghostVarAt_update_2`, `ghostVarAt_update_halves`,
`ghostVarAt_init_valid` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

section GhostVarAt

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {A : Type}

/-- The fraction `dq` of the ghost variable at the component `c`, which holds `a`. -/
def ghostVarAt (c : Component (Option (GhostVarR A)) B) (dq : DFrac) (a : A) : iProp B GF :=
  ownOf (Component.base.comp c) (some (DFracAgree.mk dq ⟨a⟩) : Option (GhostVarR A))

variable {c : Component (Option (GhostVarR A)) B} {dq dq₁ dq₂ : DFrac} {q₁ q₂ : Qp} {a a₁ a₂ : A}

/-- A variable at a component lives in the base. -/
instance HasRank.ghostVarAt (c : Component (Option (GhostVarR A)) B) (dq : DFrac) (a : A) :
    HasRank (ghostVarAt c dq a : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- `ghostVar_op` at a component. -/
theorem ghostVarAt_op :
    ghostVarAt c (dq₁ • dq₂) a ⊣⊢ (ghostVarAt c dq₁ a ∗ ghostVarAt c dq₂ a : iProp B GF) := by
  unfold ghostVarAt
  rw [DFracAgree.mk_op, Option.some_op]
  exact ownOf_op

/-- `ghostVar_fractional` at a component. -/
instance ghostVarAt_fractional (c : Component (Option (GhostVarR A)) B) (a : A) :
    Fractional (fun q : Qp => (ghostVarAt c (.own q) a : iProp B GF)) where
  fractional p q := ghostVarAt_op (dq₁ := .own p) (dq₂ := .own q)

/-- `asFractional_ghostVar` at a component. -/
instance asFractional_ghostVarAt {ioΦ ioq : InOut} (c : Component (Option (GhostVarR A)) B) (a : A)
    (q : Qp) :
    AsFractional (ghostVarAt c (.own q) a : iProp B GF) ioΦ (fun q => ghostVarAt c (.own q) a)
      ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghostVarAt_fractional c a

/-- The whole of a variable is two halves. -/
theorem ghostVarAt_halves :
    ghostVarAt c (.own 1) a ⊢
      (ghostVarAt c (.own (1 : Qp).half) a ∗ ghostVarAt c (.own (1 : Qp).half) a :
        iProp B GF) := by
  have e := (ghostVarAt_fractional (GF := GF) c a).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at e
  exact e.1

/-- `ghostVar_valid_2` at a component. -/
theorem ghostVarAt_valid_2 :
    ghostVarAt c dq₁ a₁ ∗ ghostVarAt c dq₂ a₂ ⊢ (⌜✓ (dq₁ • dq₂) ∧ a₁ = a₂⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hq, ha⟩ := DFracAgree.op_valid.mp (Option.some_valid.mp h)
    ⟨hq, congrArg DiscreteO.car ha⟩

/-- `ghostVar_agree` at a component. -/
theorem ghostVarAt_agree :
    ghostVarAt c dq₁ a₁ ∗ ghostVarAt c dq₂ a₂ ⊢ (⌜a₁ = a₂⌝ : iProp B GF) :=
  ghostVarAt_valid_2.trans <| pure_mono And.right

/-- `ghostVar_update_2` at a component. -/
theorem ghostVarAt_update_2 (b : A) (h : q₁ + q₂ = 1) :
    ghostVarAt c (.own q₁) a₁ ∗ ghostVarAt c (.own q₂) a₂ ⊢
      (|==> (ghostVarAt c (.own q₁) b ∗ ghostVarAt c (.own q₂) b) : iProp B GF) :=
  ownOf_op.2.trans <|
    (ownOf_update <| Update.option _ _ <|
      DFracAgree.Frac.update₂ (a' := (⟨b⟩ : DiscreteO A)) h).trans <|
    bupd_mono (ownOf_op (a := some _) (a' := some _)).1

/-- `ghostVar_update_halves` at a component. -/
theorem ghostVarAt_update_halves (b : A) :
    ghostVarAt c (.own (1 : Qp).half) a₁ ∗ ghostVarAt c (.own (1 : Qp).half) a₂ ⊢
      (|==> (ghostVarAt c (.own (1 : Qp).half) b ∗ ghostVarAt c (.own (1 : Qp).half) b) :
        iProp B GF) :=
  ghostVarAt_update_2 b (Qp.half_add_half 1)

/-- Two halves of a variable agree, and update together. -/
theorem ghostVarAt_update_halves_agree (b : A) :
    ghostVarAt c (.own (1 : Qp).half) a₁ ∗ ghostVarAt c (.own (1 : Qp).half) a₂ ⊢
      (|==> (⌜a₁ = a₂⌝ ∗ ghostVarAt c (.own (1 : Qp).half) b ∗
        ghostVarAt c (.own (1 : Qp).half) b) : iProp B GF) := by
  iintro ⟨H₁, H₂⟩
  ihave %h := ghostVarAt_agree $$ [$H₁ $H₂]
  imod ghostVarAt_update_halves b $$ [$H₁ $H₂] with ⟨H₁, H₂⟩
  imodintro
  iframe H₁ H₂
  ipureintro
  exact h

/-- The whole of a variable, an initial element of a variable at a component. -/
theorem ghostVarAt_init_valid (a : A) :
    ✓ (some (DFracAgree.mk (.own 1) ⟨a⟩) : Option (GhostVarR A)) :=
  Option.some_valid.mpr (DFracAgree.mk_valid.mpr DFrac.valid_own_one)

end GhostVarAt

end Lantana

end
