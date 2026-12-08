/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Ghost.Lib.GhostVar
public import Ordinals.Ordinal.Basic

/-! # A ghost signature with cameras of two universes

`TestG` holds a ghost variable of a `Nat` (a camera in `Type`, lifted at its index) and an
agreement on an ordinal of `Ordinal.{1}` (a camera in `Type 2`). The proofs allocate both, update
the variable and derive agreement for both, with every `ElemG` found by instance search; the
last example instantiates the rank order at `Ordinal.{1}`. -/

@[expose] public noncomputable section

namespace NoStepIndex.GhostTest
open Iris Iris.BI DFrac ProofMode Ordinals

/-- The signature: a ghost variable of a `Nat` at index `0`, an agreement on an ordinal at `1`. -/
def TestG : GSig.{2} := fun
  | 0 => ⟨ULift.{2} (GhostVarR Nat)⟩
  | 1 => ⟨Agree (DiscreteO Ordinal.{1})⟩
  | _ => ⟨ULift.{2} Unit⟩

instance : GhostVarG TestG Nat where
  elemG := ElemG.ofEqLift 0 rfl

instance : ElemG TestG (Agree (DiscreteO Ordinal.{1})) := ElemG.ofEq 1 rfl

variable {I : Type 2} [Rank I] {U : Type 2 → Type 2}

/-- Agreement on the ordinal `o` at the name `γ`. -/
abbrev ordAgree (γ : GName) (o : Ordinal.{1}) : IProp I (GRes TestG) U :=
  iOwn γ (toAgree (⟨o⟩ : DiscreteO Ordinal.{1}))

theorem ordAgree_agree (γ : GName) (o o' : Ordinal.{1}) :
    ⊢@{IProp I (GRes TestG) U} ordAgree γ o -∗ ordAgree γ o' -∗ ⌜o = o'⌝ := by
  iintro H1 H2
  icombine H1 H2 gives %h
  ipureintro
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h)

/-- Allocate a variable at `0` and an agreement on `o`, update the variable to `1`, split it,
and read both agreements. -/
theorem example_alloc_update_agree (o : Ordinal.{1}) :
    ⊢@{IProp I (GRes TestG) U} |==> ∃ γv γo,
      (γv ↪VAR{.own (1 : Qp).half} (1 : Nat)) ∗ (γv ↪VAR{.own (1 : Qp).half} (1 : Nat)) ∗
        ordAgree γo o := by
  imod ghost_var_alloc (G := TestG) (0 : Nat) with ⟨%γv, Hv⟩
  imod iOwn_alloc (toAgree (⟨o⟩ : DiscreteO Ordinal.{1})) Agree.toAgree_valid with ⟨%γo, #Ho⟩
  imod ghost_var_update 1 γv 0 $$ Hv with Hv
  have e : (γv ↪VAR (1 : Nat) : IProp I (GRes TestG) U) =
      (γv ↪VAR{.own ((1 : Qp).half + (1 : Qp).half)} (1 : Nat)) := by rw [Qp.half_add_half]
  rw [e]
  icases ghost_var_split $$ Hv with ⟨Hv1, Hv2⟩
  ihave %h1 := ghost_var_agree $$ Hv1 Hv2
  ihave %h2 := ordAgree_agree γo o o $$ Ho Ho
  imodintro
  iexists γv, γo
  iframe
  iexact Ho

/-- Ownership of ghost state is ranked with no annotation. -/
example (γ γ' : GName) (o : Ordinal.{1}) :
    HasRank (iprop((γ ↪VAR (1 : Nat)) ∗ ordAgree γ' o) : IProp I (GRes TestG) U) Rank.zero :=
  inferInstance

/-- The closed world at the rank order `Ordinal.{1}`. -/
example (o : Ordinal.{1}) :
    ⊢@{IProp Ordinal.{1} (GRes TestG) (fun _ => PEmpty)} |==> ∃ γv γo,
      (γv ↪VAR{.own (1 : Qp).half} (1 : Nat)) ∗ (γv ↪VAR{.own (1 : Qp).half} (1 : Nat)) ∗
        ordAgree γo o :=
  example_alloc_update_agree o

end NoStepIndex.GhostTest

end
