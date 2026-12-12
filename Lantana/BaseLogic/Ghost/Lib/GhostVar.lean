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
`GhostVarG G A` signature. Names and statements are those of Iris-Lean's
`Iris/Instances/Lib/GhostVar.lean`, over `IProp I (GRes G) F`. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.Std DFrac DFracAgree ProofMode NoStepIndex Ghost

universe u w

/-- The camera of a ghost variable. -/
abbrev GhostVarR (A : Type w) : Type w := DFracAgreeR (DiscreteO A)

/-- The camera of ghost variables of type `A` is in the signature `G`. -/
class GhostVarG (G : GSig.{u}) (A : Type w) where
  [elemG : ElemG G (GhostVarR A)]

attribute [reducible, instance] GhostVarG.elemG

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} {A : Type w}
  [GhostVarG G A]

/-- Ownership of the fraction `dq` of the ghost variable `γ`, which holds `a`. -/
def ghost_var (γ : GName) (dq : DFrac) (a : A) : IProp I (GRes G) F :=
  iOwn (A := GhostVarR A) γ (mk dq ⟨a⟩)

notation γ " ↪VAR{" dq "} " a => ghost_var γ dq a
notation γ " ↪VAR " a => ghost_var γ (DFrac.own 1) a

instance (γ : GName) (a : A) : Persistent (PROP := IProp I (GRes G) F) (γ ↪VAR{.discard} a) := by
  unfold ghost_var
  infer_instance

instance ghost_var_fractional (γ : GName) (a : A) :
    Fractional (PROP := IProp I (GRes G) F) (fun q : Qp => γ ↪VAR{.own q} a) where
  fractional _ _ := (BiEntails.of_eq (congrArg (iOwn γ) Frac.mk_op)).trans iOwn_op

instance (γ : GName) (a : A) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (PROP := IProp I (GRes G) F) (γ ↪VAR{.own q} a) ioΦ (fun q => γ ↪VAR{.own q} a)
      ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghost_var_fractional γ a

theorem ghost_var_alloc_strong (a : A) (P : GName → Prop) (HP : PredInfinite P) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜P γ⌝ ∗ γ ↪VAR a :=
  iOwn_alloc_strong _ _ HP.exists_ge (mk_valid.mpr valid_own_one)

theorem ghost_var_alloc (a : A) : ⊢@{IProp I (GRes G) F} |==> ∃ γ, γ ↪VAR a :=
  iOwn_alloc _ (mk_valid.mpr valid_own_one)

theorem ghost_var_valid_2 (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR{dq1} a1) -∗ (γ ↪VAR{dq2} a2) -∗ ⌜✓ (dq1 • dq2) ∧ a1 = a2⌝ := by
  unfold ghost_var
  iintro Hvar1 Hvar2
  icombine Hvar1 Hvar2 gives %H
  obtain ⟨Hq, Ha⟩ := op_valid.mp H
  ipureintro
  grind

theorem ghost_var_agree (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR{dq1} a1) -∗ (γ ↪VAR{dq2} a2) -∗ ⌜a1 = a2⌝ := by
  iintro Hvar1 Hvar2
  ihave ⟨-, $⟩ := ghost_var_valid_2 $$ Hvar1 Hvar2

instance (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    CombineSepGives (PROP := IProp I (GRes G) F) (γ ↪VAR{dq1} a1) (γ ↪VAR{dq2} a2)
      iprop(⌜✓ (dq1 • dq2) ∧ a1 = a2⌝) where
  combine_sep_gives := by
    iintro ⟨H1, H2⟩
    icases ghost_var_valid_2 $$ H1 H2 with %H
    itrivial

/-- Lower priority than the `Fractional` instance, which is used when `a1 = a2`. -/
instance (priority := default - 20) (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac)
    (dq : DFrac) [h : IsOp .merge dq dq1 dq2] :
    CombineSepAs (PROP := IProp I (GRes G) F) (γ ↪VAR{dq1} a1) (γ ↪VAR{dq2} a2)
      (γ ↪VAR{dq} a1) where
  combine_sep_as := by
    iintro ⟨H1, H2⟩
    icombine H1 H2 gives %⟨-, rfl⟩
    unfold ghost_var
    rw [h.is_op, mk_op]
    icombine H1 H2 as $

theorem ghost_var_split (γ : GName) (a : A) (q1 q2 : Qp) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR{.own (q1 + q2)} a) -∗
      (γ ↪VAR{.own q1} a) ∗ (γ ↪VAR{.own q2} a) := by
  iintro ⟨$, $⟩

theorem ghost_var_update (b : A) (γ : GName) (a : A) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR a) ==∗ γ ↪VAR b := by
  unfold ghost_var
  iapply iOwn_update (.exclusive (mk_valid.mpr valid_own_one))

theorem ghost_var_update_2 (b : A) (γ : GName) (a1 : A) (q1 : Qp) (a2 : A) (q2 : Qp)
    (Hq : q1 + q2 = 1) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR{.own q1} a1) -∗ (γ ↪VAR{.own q2} a2) ==∗
      (γ ↪VAR{.own q1} b) ∗ (γ ↪VAR{.own q2} b) := by
  unfold ghost_var
  iintro H1 H2
  ieval (rewrite [← iOwn_op.to_eq])
  -- `DFracAgree.update₂` states the update with `mk`, as the hypotheses do; the proof mode does
  -- not unfold `Frac.mk` when it matches the conclusion.
  iapply iOwn_update_op (DFracAgree.update₂ (congrArg _ Hq)) $$ [$H1 $H2]

theorem ghost_var_update_halves (b : A) (γ : GName) (a1 a2 : A) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR{.own (1 : Qp).half} a1) -∗
      (γ ↪VAR{.own (1 : Qp).half} a2) ==∗
        (γ ↪VAR{.own (1 : Qp).half} b) ∗ (γ ↪VAR{.own (1 : Qp).half} b) :=
  ghost_var_update_2 b γ a1 _ a2 _ (Qp.half_add_half 1)

theorem ghost_var_persist (γ : GName) (dq : DFrac) (a : A) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR{dq} a) ==∗ γ ↪VAR{.discard} a := by
  unfold ghost_var
  iapply iOwn_update persist

theorem ghost_var_unpersist (γ : GName) (a : A) :
    ⊢@{IProp I (GRes G) F} (γ ↪VAR{.discard} a) ==∗ ∃ q, γ ↪VAR{.own q} a := by
  unfold ghost_var
  iintro H
  imod iOwn_updateP unpersist $$ H with ⟨%x, %⟨q, rfl⟩, G⟩
  iexists q
  iframe

/-- A ghost variable has the least rank. -/
instance HasRank.ghost_var (γ : GName) (dq : DFrac) (a : A) :
    HasRank (Lantana.ghost_var γ dq a : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_var; infer_instance

/-! ### Framing support -/

instance (p : Bool) (γ : GName) (a : A) (q1 q2 q : Qp) [FrameFractionalQp q1 q2 q] :
    Frame (PROP := IProp I (GRes G) F) p (γ ↪VAR{.own q1} a) (γ ↪VAR{.own q2} a)
      (γ ↪VAR{.own q} a) :=
  frame_fractional (fun q => γ ↪VAR{.own q} a) q1 q2 q

end Lantana

end
