/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Interface
public import Lantana.ProgramLogic.Call
public import Lantana.ProgramLogic.Ranks

/-! Tests for `lWP` against an interface (`Lantana.ProgramLogic.Interface`), over an arbitrary
language: `lwp.Iface.Sub` found in a tree of unions, the operation of a literal interface by
`simp`, a call of an operation of a part of the interface (`lwpI_op_of_sub`), linking a union of
interfaces (`lwpI_link_union`, `lwpI_link_closed`), the interfaces of operations
(`lwp.CallSpec`) in a union and a higher-order operation, and the axioms of the linking, call and
coinduction lemmas. The client of `Flag.set` against an interface is
`LantanaTest.HeapLang.FlagInterface`. -/

namespace LantanaTest.Interface

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language EvContext ToVal toVal)
open scoped NoStepIndex.Lattice

section Lattice

variable {Expr Val : Type} {GF : WorldSig} {J₁ J₂ J₃ : lwp.Iface Expr Val (IProp GF)}

/-- Instance search in a tree of unions: a leaf, a union of leaves in another order, and the
empty interface. -/
example : J₂.Sub (J₁ ∪ (J₂ ∪ J₃)) ∧ (J₃ ∪ J₁).Sub ((J₁ ∪ J₂) ∪ J₃) ∧
    (∅ : lwp.Iface Expr Val (IProp GF)).Sub J₁ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Instance search through the interface of an operation in a union. -/
example [ToVal Expr Val] {C₁ C₂ : lwp.CallSpec Expr Val (IProp GF)} :
    C₂.iface.Sub (J₁ ∪ (C₁.iface ∪ C₂.iface)) :=
  inferInstance

/-- A higher-order operation: the caller hands over the callback `f` as client code (the family
occurs in the precondition), so the operation proves `pre_mono` itself. -/
noncomputable example [ToVal Expr Val] (call : Expr → Expr)
    (hcall : ∀ f, toVal (call f) = none) :
    lwp.CallSpec Expr Val (IProp GF) where
  Arg := Expr × (Val → IProp GF)
  call a := call a.1
  call_not_value a := hcall a.1
  mask _ _ := True
  pre X a i := X (i, ⊤, a.1, a.2)
  post _ _ _ := iprop(True)
  pre_mono _ _ h a i := NoStepIndex.Lattice.pi_le_iff_entails.1 h (i, ⊤, a.1, a.2)

/-- The operation of an interface given by a literal. -/
example (op : lwp.Hyp Expr Val (IProp GF) → lwp.Hyp Expr Val (IProp GF))
    (h : NoStepIndex.Lattice.Monotone op)
    (X : lwp.Hyp Expr Val (IProp GF)) : (⟨op, h⟩ : lwp.Iface Expr Val (IProp GF)).op X = op X := by
  simp

end Lattice

section Lwp

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [LantanaGS Expr State Event Val GF.I (IProp GF)]
  [TemporalInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → IProp GF}
  {J₁ J₂ J₃ : lwp.Iface Expr Val (IProp GF)}

/-- A client calls an operation of the middle part of a union of three interfaces. -/
example :
    J₂.op (lwpI s (J₁ ∪ J₂ ∪ J₃) ⊥ ⊥) (i, E, e, Φ) ⊢
      lWP⟨lwp.client s (J₁ ∪ J₂ ∪ J₃), lwp.client s (J₁ ∪ J₂ ∪ J₃)⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_base
  iapply lwpI_op_of_sub J₂ $$ H

/-- Linking a union of two interfaces, each operation implemented by plain code. -/
example {R : IProp GF} [Persistent R]
    (h₁ : ∀ a, R ∗ J₁.op (lwp.client s (J₁ ∪ J₂)) a ⊢
      lwpI s ∅ ⊥ (lwp.sepHyp R (lwp.client s (J₁ ∪ J₂))) a)
    (h₂ : ∀ a, R ∗ J₂.op (lwp.client s (J₁ ∪ J₂)) a ⊢
      lwpI s ∅ ⊥ (lwp.sepHyp R (lwp.client s (J₁ ∪ J₂))) a) :
    R ∗ lWP⟨lwp.client s (J₁ ∪ J₂), lwp.client s (J₁ ∪ J₂)⟩ e @ s; i; E {{ Φ }} ⊢
      lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨#HR, H⟩
  iapply lwpI_link_closed (lwpI_link_union h₁ h₂)
  isplitl []
  · iexact HR
  iapply lwp_lwpI_self_apply $$ H

end Lwp

/-! The linking and coinduction lemmas depend only on the standard axioms. -/

/--
info: 'Lantana.lwpI_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwpI_link

/--
info: 'Lantana.lwpI_link_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwpI_link_closed

/--
info: 'Lantana.lwpI_of_lwp_guarded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwpI_of_lwp_guarded

/--
info: 'Lantana.lwp_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_call

/--
info: 'Lantana.lwp.CallSpec.Implements.link' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp.CallSpec.Implements.link

/--
info: 'Lantana.lwpI_cofix_indexed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwpI_cofix_indexed

end LantanaTest.Interface
