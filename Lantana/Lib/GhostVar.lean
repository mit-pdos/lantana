/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.IsOp
public import Iris.Algebra.Lib.DFracAgree
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import Lantana.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Ghost variables

The package's `NoStepIndex.Lib.GhostVar` at Lantana's universes, a base in `Type 2`, with the
laws of the two halves of a variable.
Iris-Lean's ghost variables (`Iris.Instances.Lib.GhostVar`) in the base: `γ ↪VAR{dq} a` owns the
fraction `dq` of the variable named `γ`, which holds `a`. The base has the variables of `A` when
`Component (GenMap (GhostVarR A)) B` (in place of Iris-Lean's `GhostVarG`). A variable has the
rank zero, so an invariant of any rank stores it.

## Main statements
`ghostVar_alloc_strong`, `ghostVar_alloc`, `ghostVar_agree`, `ghostVar_combine`,
`ghostVar_update`, `ghostVar_update_2`, `ghostVar_alloc_halves`, `ghostVar_combine_halves`,
`ghostVar_update_halves_agree` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

/-- The algebra of a ghost variable of `A`: Iris-Lean's fractions that agree on a value. -/
abbrev GhostVarR (A : Type) : Type := DFracAgree.DFracAgreeR (DiscreteO A)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {A : Type}
  [Component (GenMap (GhostVarR A)) B]

/-- The fraction `dq` of the ghost variable named `γ`, which holds `a`. -/
def ghostVar (γ : GName) (dq : DFrac) (a : A) : iProp B GF :=
  ownBaseNamed γ (DFracAgree.mk dq ⟨a⟩ : GhostVarR A)

@[inherit_doc ghostVar]
notation γ " ↪VAR{" dq "} " a => ghostVar γ dq a
@[inherit_doc ghostVar]
notation γ " ↪VAR " a => ghostVar γ (DFrac.own 1) a

variable {γ : GName} {dq dq₁ dq₂ : DFrac} {q q₁ q₂ : Qp} {a a₁ a₂ : A}

instance HasRank.ghostVar (γ : GName) (dq : DFrac) (a : A) :
    HasRank (ghostVar γ dq a : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- Iris-Lean's instance `@[rocq_alias ghost_var_persistent]`. -/
instance ghostVar_persistent : Persistent (γ ↪VAR{.discard} a : iProp B GF) := by
  unfold ghostVar; infer_instance

/-! ## Fractions -/

theorem ghostVar_op :
    (γ ↪VAR{dq₁ • dq₂} a) ⊣⊢ ((γ ↪VAR{dq₁} a) ∗ (γ ↪VAR{dq₂} a) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ) DFracAgree.mk_op)).trans ownNamed_op

instance ghostVar_fractional (γ : GName) (a : A) :
    Fractional (fun q : Qp => (γ ↪VAR{.own q} a : iProp B GF)) where
  fractional p q := ghostVar_op (dq₁ := .own p) (dq₂ := .own q)

/-- Iris-Lean's instance `@[rocq_alias ghost_var_as_fractional]`. -/
instance asFractional_ghostVar {ioΦ ioq : InOut} (γ : GName) (a : A) (q : Qp) :
    AsFractional (γ ↪VAR{.own q} a : iProp B GF) ioΦ (fun q => γ ↪VAR{.own q} a) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghostVar_fractional γ a

/-- `iframe` takes a fraction of a variable out of a larger one (Iris-Lean's instance
`@[rocq_alias frame_ghost_var]`). -/
instance frame_ghostVar (p : Bool) [FrameFractionalQp q₁ q₂ q] :
    Frame p (γ ↪VAR{.own q₁} a : iProp B GF) (γ ↪VAR{.own q₂} a) (γ ↪VAR{.own q} a) :=
  frame_fractional (fun q => γ ↪VAR{.own q} a) q₁ q₂ q

theorem ghostVar_split :
    (γ ↪VAR{.own (q₁ + q₂)} a) ⊢ ((γ ↪VAR{.own q₁} a) ∗ (γ ↪VAR{.own q₂} a) : iProp B GF) :=
  (ghostVar_op (dq₁ := .own q₁) (dq₂ := .own q₂)).1

/-- The whole of a variable is two halves. -/
theorem ghostVar_halves :
    (γ ↪VAR a) ⊢
      ((γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) : iProp B GF) := by
  have h := ghostVar_split (B := B) (GF := GF) (γ := γ) (a := a) (q₁ := (1 : Qp).half)
    (q₂ := (1 : Qp).half)
  rwa [Qp.half_add_half] at h

/-! ## Allocation, agreement, update -/

theorem ghostVar_alloc_strong (a : A) {P : GName → Prop} (hP : PredInfinite P) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∗ γ ↪VAR a : iProp B GF) :=
  ownBaseNamed_alloc_strong hP (DFracAgree.mk_valid.mpr DFrac.valid_own_one)

theorem ghostVar_alloc_cofinite (a : A) (G : List GName) :
    ⊢ (|==> ∃ γ, ⌜γ ∉ G⌝ ∗ γ ↪VAR a : iProp B GF) :=
  ghostVar_alloc_strong a (PredInfinite.not_mem G)

theorem ghostVar_alloc (a : A) : ⊢ (|==> ∃ γ, γ ↪VAR a : iProp B GF) :=
  ownBaseNamed_alloc (DFracAgree.mk_valid.mpr DFrac.valid_own_one)

/-- A new ghost variable, in halves. -/
theorem ghostVar_alloc_halves (a : A) :
    ⊢ (|==> ∃ γ, (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) :
      iProp B GF) :=
  (ghostVar_alloc a).trans <| bupd_mono <| exists_mono fun _ => ghostVar_halves

theorem ghostVar_valid_2 :
    (γ ↪VAR{dq₁} a₁) ∗ (γ ↪VAR{dq₂} a₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ a₁ = a₂⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    let ⟨hq, ha⟩ := DFracAgree.op_valid.mp h
    ⟨hq, congrArg DiscreteO.car ha⟩

theorem ghostVar_agree : (γ ↪VAR{dq₁} a₁) ∗ (γ ↪VAR{dq₂} a₂) ⊢ (⌜a₁ = a₂⌝ : iProp B GF) :=
  ghostVar_valid_2.trans <| pure_mono And.right

/-- No fraction of a variable is left beside the whole of it. -/
theorem ghostVar_full_false : (γ ↪VAR{dq} a₁) ∗ (γ ↪VAR a₂) ⊢ (False : iProp B GF) :=
  ghostVar_valid_2.trans <| pure_elim' fun h =>
    absurd (DFrac.valid_op_own h.1) (by simp)

/-- Iris-Lean states it as its instance `@[rocq_alias ghost_var_combine_as]`. -/
theorem ghostVar_combine :
    (γ ↪VAR{dq₁} a₁) ∗ (γ ↪VAR{dq₂} a₂) ⊢ ((γ ↪VAR{dq₁ • dq₂} a₁) ∗ ⌜a₁ = a₂⌝ : iProp B GF) := by
  refine (and_intro ghostVar_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans (sep_mono_left ghostVar_op.2)

/-- `icombine` on two fractions of one variable (Iris-Lean's instance
`@[rocq_alias ghost_var_combine_gives]`). -/
instance combineSepGives_ghostVar :
    CombineSepGives (γ ↪VAR{dq₁} a₁ : iProp B GF) (γ ↪VAR{dq₂} a₂)
      iprop(⌜✓ (dq₁ • dq₂) ∧ a₁ = a₂⌝) where
  combine_sep_gives := ghostVar_valid_2.trans persistently_pure.2

/-- `icombine` on two fractions of one variable gives their sum, at the value of the first
(Iris-Lean's instance `@[rocq_alias ghost_var_combine_as]`). Below the instance of fractional
propositions, which applies when the two values are written alike. -/
instance (priority := default - 20) combineSepAs_ghostVar [h : IsOp .merge dq dq₁ dq₂] :
    CombineSepAs (γ ↪VAR{dq₁} a₁ : iProp B GF) (γ ↪VAR{dq₂} a₂) (γ ↪VAR{dq} a₁) where
  combine_sep_as := by
    rw [h.is_op]
    exact ghostVar_combine.trans sep_elim_left

/-- Two halves of a variable agree, and make the whole. -/
theorem ghostVar_combine_halves :
    (γ ↪VAR{.own (1 : Qp).half} a₁) ∗ (γ ↪VAR{.own (1 : Qp).half} a₂) ⊢
      ((γ ↪VAR a₁) ∗ ⌜a₁ = a₂⌝ : iProp B GF) := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %⟨-, h⟩
  subst h
  icombine H1 H2 as H
  iframe H
  ipureintro
  rfl

theorem ghostVar_update (b : A) : (γ ↪VAR a) ⊢ (|==> γ ↪VAR b : iProp B GF) :=
  ownNamed_update (Update.exclusive (DFracAgree.mk_valid.mpr DFrac.valid_own_one))

theorem ghostVar_update_2 (b : A) (h : q₁ + q₂ = 1) :
    (γ ↪VAR{.own q₁} a₁) ∗ (γ ↪VAR{.own q₂} a₂) ⊢
      (iprop(|==> ((γ ↪VAR{.own q₁} b) ∗ (γ ↪VAR{.own q₂} b))) : iProp B GF) :=
  (ownNamed_update_op (DFracAgree.Frac.update₂ h)).trans <|
    bupd_mono ownNamed_op.1

theorem ghostVar_update_halves (b : A) :
    (γ ↪VAR{.own (1 : Qp).half} a₁) ∗ (γ ↪VAR{.own (1 : Qp).half} a₂) ⊢
      (iprop(|==> ((γ ↪VAR{.own (1 : Qp).half} b) ∗ (γ ↪VAR{.own (1 : Qp).half} b))) :
        iProp B GF) :=
  ghostVar_update_2 b (Qp.half_add_half 1)

/-- Two halves of a variable agree, and update together. -/
theorem ghostVar_update_halves_agree (b : A) :
    (γ ↪VAR{.own (1 : Qp).half} a₁) ∗ (γ ↪VAR{.own (1 : Qp).half} a₂) ⊢
      (iprop(|==> (⌜a₁ = a₂⌝ ∗ (γ ↪VAR{.own (1 : Qp).half} b) ∗
        (γ ↪VAR{.own (1 : Qp).half} b))) : iProp B GF) := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %⟨-, h⟩
  imod ghostVar_update_halves b $$ [$H1 $H2] with ⟨H1, H2⟩
  imodintro
  iframe H1 H2
  ipureintro
  exact h

theorem ghostVar_persist : (γ ↪VAR{dq} a) ⊢ (|==> γ ↪VAR{.discard} a : iProp B GF) :=
  ownNamed_update DFracAgree.persist

theorem ghostVar_unpersist : (γ ↪VAR{.discard} a) ⊢ (|==> ∃ q, γ ↪VAR{.own q} a : iProp B GF) :=
  (ownNamed_updateP DFracAgree.unpersist).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => γ ↪VAR{.own q} a) q

end Lantana

end
