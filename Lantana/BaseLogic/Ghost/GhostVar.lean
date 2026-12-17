/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import Iris.Algebra.Lib.DFracAgree
public import Iris.BI.Lib.Fractional
public import Iris.Std.Infinite

/-! # Ghost variables

`ghost_var γ dq a` (notation `γ ↪VAR{dq} a`, and `γ ↪VAR a` for the full fraction) owns the
fraction `dq` of a ghost variable holding `a`, through `iOwn` at the camera `GhostVarR A` of a
`GhostVarG_gen G A` signature. Names and statements are those of Iris-Lean's
`Iris/Instances/Lib/GhostVar.lean`, over `PROP`. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.Std DFrac DFracAgree ProofMode NoStepIndex Ghost

universe u w

/-- The camera of a ghost variable. -/
abbrev GhostVarR (A : Type w) : Type w := DFracAgreeR (DiscreteO A)

/-- The camera of ghost variables of type `A` is in the signature `G`. -/
class GhostVarG_gen (G : GSig.{u}) (A : Type w) where
  [elemG : ElemG G (GhostVarR A)]

attribute [reducible, instance] GhostVarG_gen.elemG

variable {PROP : Type _} {G : GSig.{u}} [GhostG PROP G] {A : Type w}
  [GhostVarG_gen G A]

/-- Ownership of the fraction `dq` of the ghost variable `γ`, which holds `a`. -/
def ghost_var (γ : GName) (dq : DFrac) (a : A) : PROP :=
  iOwn (A := GhostVarR A) γ (mk dq ⟨a⟩)

notation γ " ↪VAR{" dq "} " a => ghost_var γ dq a
notation γ " ↪VAR " a => ghost_var γ (DFrac.own 1) a

instance (γ : GName) (a : A) : Persistent (PROP := PROP) (γ ↪VAR{.discard} a) := by
  unfold ghost_var
  infer_instance

instance ghost_var_fractional (γ : GName) (a : A) :
    Fractional (PROP := PROP) (fun q : Qp => γ ↪VAR{.own q} a) where
  fractional _ _ := (BiEntails.of_eq (congrArg (iOwn γ) Frac.mk_op)).trans iOwn_op

instance (γ : GName) (a : A) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (PROP := PROP) (γ ↪VAR{.own q} a) ioΦ (fun q => γ ↪VAR{.own q} a)
      ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghost_var_fractional γ a

theorem ghost_var_alloc_strong (a : A) (P : GName → Prop) (HP : PredInfinite P) :
    ⊢@{PROP} |==> ∃ γ, ⌜P γ⌝ ∗ γ ↪VAR a :=
  iOwn_alloc_strong _ _ HP.exists_ge (mk_valid.mpr valid_own_one)

theorem ghost_var_alloc (a : A) : ⊢@{PROP} |==> ∃ γ, γ ↪VAR a :=
  iOwn_alloc _ (mk_valid.mpr valid_own_one)

theorem ghost_var_valid_2 (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    ⊢@{PROP} (γ ↪VAR{dq1} a1) -∗ (γ ↪VAR{dq2} a2) -∗ ⌜✓ (dq1 • dq2) ∧ a1 = a2⌝ := by
  unfold ghost_var
  iintro Hvar1 Hvar2
  icombine Hvar1 Hvar2 gives %H
  obtain ⟨Hq, Ha⟩ := op_valid.mp H
  ipureintro
  grind

theorem ghost_var_agree (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    ⊢@{PROP} (γ ↪VAR{dq1} a1) -∗ (γ ↪VAR{dq2} a2) -∗ ⌜a1 = a2⌝ := by
  iintro Hvar1 Hvar2
  ihave ⟨-, $⟩ := ghost_var_valid_2 $$ Hvar1 Hvar2

instance (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    CombineSepGives (PROP := PROP) (γ ↪VAR{dq1} a1) (γ ↪VAR{dq2} a2)
      iprop(⌜✓ (dq1 • dq2) ∧ a1 = a2⌝) where
  combine_sep_gives := by
    iintro ⟨H1, H2⟩
    icases ghost_var_valid_2 $$ H1 H2 with %H
    itrivial

/-- Lower priority than the `Fractional` instance, which is used when `a1 = a2`. -/
instance (priority := default - 20) (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac)
    (dq : DFrac) [h : IsOp .merge dq dq1 dq2] :
    CombineSepAs (PROP := PROP) (γ ↪VAR{dq1} a1) (γ ↪VAR{dq2} a2)
      (γ ↪VAR{dq} a1) where
  combine_sep_as := by
    iintro ⟨H1, H2⟩
    icombine H1 H2 gives %⟨-, rfl⟩
    unfold ghost_var
    rw [h.is_op, mk_op]
    icombine H1 H2 as $

theorem ghost_var_split (γ : GName) (a : A) (q1 q2 : Qp) :
    ⊢@{PROP} (γ ↪VAR{.own (q1 + q2)} a) -∗
      (γ ↪VAR{.own q1} a) ∗ (γ ↪VAR{.own q2} a) := by
  iintro ⟨$, $⟩

theorem ghost_var_halves (γ : GName) (a : A) :
    (γ ↪VAR a) ⊢@{PROP} (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) := by
  have h := ghost_var_split (PROP := PROP) γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iintro H
  iapply h $$ H

/-- A new ghost variable, in halves. -/
theorem ghost_var_alloc_halves (a : A) :
    ⊢@{PROP} |==> ∃ γ, (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) := by
  imod ghost_var_alloc (PROP := PROP) a with ⟨%γ, H⟩
  imodintro
  iexists γ
  iapply ghost_var_halves $$ H

theorem ghost_var_combine_halves (γ : GName) (a b : A) :
    (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} b) ⊢@{PROP}
      (γ ↪VAR a) ∗ ⌜a = b⌝ := by
  iintro ⟨H1, H2⟩
  ihave %h := ghost_var_agree γ a _ b _ $$ H1 H2
  subst h
  icombine H1 H2 as H
  iframe H
  ipureintro
  rfl

/-- No fraction of a ghost variable sits beside the whole of it. -/
theorem ghost_var_full_false (γ : GName) (dq : DFrac) (a b : A) :
    ⊢@{PROP} (γ ↪VAR{dq} a) -∗ (γ ↪VAR b) -∗ False := by
  iintro H1 H2
  ihave %⟨h, -⟩ := ghost_var_valid_2 γ a dq b _ $$ H1 H2
  exact absurd (valid_op_own h) (by simp)

theorem ghost_var_update (b : A) (γ : GName) (a : A) :
    ⊢@{PROP} (γ ↪VAR a) ==∗ γ ↪VAR b := by
  unfold ghost_var
  iapply iOwn_update (.exclusive (mk_valid.mpr valid_own_one))

theorem ghost_var_update_2 (b : A) (γ : GName) (a1 : A) (q1 : Qp) (a2 : A) (q2 : Qp)
    (Hq : q1 + q2 = 1) :
    ⊢@{PROP} (γ ↪VAR{.own q1} a1) -∗ (γ ↪VAR{.own q2} a2) ==∗
      (γ ↪VAR{.own q1} b) ∗ (γ ↪VAR{.own q2} b) := by
  unfold ghost_var
  iintro H1 H2
  ieval (rewrite [← iOwn_op.to_eq])
  -- `DFracAgree.update₂` states the update with `mk`, as the hypotheses do; the proof mode does
  -- not unfold `Frac.mk` when it matches the conclusion.
  iapply iOwn_update_op (DFracAgree.update₂ (congrArg _ Hq)) $$ [$H1 $H2]

theorem ghost_var_update_halves (b : A) (γ : GName) (a1 a2 : A) :
    ⊢@{PROP} (γ ↪VAR{.own (1 : Qp).half} a1) -∗
      (γ ↪VAR{.own (1 : Qp).half} a2) ==∗
        (γ ↪VAR{.own (1 : Qp).half} b) ∗ (γ ↪VAR{.own (1 : Qp).half} b) :=
  ghost_var_update_2 b γ a1 _ a2 _ (Qp.half_add_half 1)

/-- Two halves of a ghost variable agree, and update together. -/
theorem ghost_var_update_halves_agree (b : A) (γ : GName) (a1 a2 : A) :
    ⊢@{PROP} (γ ↪VAR{.own (1 : Qp).half} a1) -∗
      (γ ↪VAR{.own (1 : Qp).half} a2) ==∗
        ⌜a1 = a2⌝ ∗ (γ ↪VAR{.own (1 : Qp).half} b) ∗ (γ ↪VAR{.own (1 : Qp).half} b) := by
  iintro H1 H2
  ihave %h := ghost_var_agree γ a1 _ a2 _ $$ H1 H2
  imod ghost_var_update_halves b γ a1 a2 $$ H1 H2 with ⟨H1, H2⟩
  imodintro
  iframe H1 H2
  ipureintro
  exact h

theorem ghost_var_persist (γ : GName) (dq : DFrac) (a : A) :
    ⊢@{PROP} (γ ↪VAR{dq} a) ==∗ γ ↪VAR{.discard} a := by
  unfold ghost_var
  iapply iOwn_update persist

theorem ghost_var_unpersist (γ : GName) (a : A) :
    ⊢@{PROP} (γ ↪VAR{.discard} a) ==∗ ∃ q, γ ↪VAR{.own q} a := by
  unfold ghost_var
  iintro H
  imod iOwn_updateP unpersist $$ H with ⟨%x, %⟨q, rfl⟩, G⟩
  iexists q
  iframe


/-! ### Framing support -/

instance (p : Bool) (γ : GName) (a : A) (q1 q2 q : Qp) [FrameFractionalQp q1 q2 q] :
    Frame (PROP := PROP) p (γ ↪VAR{.own q1} a) (γ ↪VAR{.own q2} a)
      (γ ↪VAR{.own q} a) :=
  frame_fractional (fun q => γ ↪VAR{.own q} a) q1 q2 q

end Lantana

end
