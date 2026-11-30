/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for trace specifications: instance resolution of `Complete`, `Instant`, `Ext` and
`Mono`, existentials, and the fixpoint characterizations of always and until. -/

namespace LantanaTest.TrSpec

open Iris Lantana
open scoped Lantana.TrProp Lantana.TrSpec

variable {Expr State Event : Type} {GF : BundledGFunctors}

example (p : Prop) (φ : State → ThreadPool Expr → Prop) :
    TrSpec.Complete (□ₛ (⌜p⌝ₛ ∧ₛ TrSpec.state (Event := Event) (GF := GF) φ)) := inferInstance

example (p : Prop) (φ : State → ThreadPool Expr → Prop) :
    TrSpec.Complete (⌜p⌝ₛ ∨ₛ TrSpec.state (Event := Event) (GF := GF) φ) := inferInstance

example (p q : Prop) (A : TrSpec Expr State Event GF) :
    TrSpec.Instant (⌜p⌝ₛ ∨ₛ (A →ₛ ⌜q⌝ₛ)) := inferInstance

example (G H : TrSpec Expr State Event GF) [TrSpec.Complete G] [TrSpec.Complete H] :
    TrSpec.Complete (G Uₛ H) := inferInstance

example (G : TrSpec Expr State Event GF) [TrSpec.Complete G] : TrSpec.Complete (◇ₛ G) :=
  inferInstance

/-- `Ext` computes the trace reading from the shape. -/
example (G : TrSpec Expr State Event GF) (p : Prop) :
    TrSpec.Ext (□ₛ (G ∧ₛ ⌜p⌝ₛ)) (□ₜ (G.external ∧ₜ ⌜p⌝ₜ)) := inferInstance

/-- Existentials over small types elaborate directly. -/
noncomputable example (G : Nat → TrSpec Expr State Event GF) : TrSpec Expr State Event GF :=
  ∃ₛ n, G n

/-- Over a larger universe (`Fuel : Type 2`) the index type must be given: the `SIdxLarge`
instance would otherwise be synthesized at `Type 0` before the index type is known. -/
noncomputable example (G : Fuel → TrSpec Expr State Event GF) : TrSpec Expr State Event GF :=
  TrSpec.exists (X := Fuel) G

/-- Monotone and continuous bodies, by instance resolution (including eta-reducible bodies). -/
example (G : TrSpec Expr State Event GF) :
    TrSpec.Mono fun X : TrSpec Expr State Event GF =>
      TrSpec.later (TrSpec.step (G ∧ₛ TrSpec.shift X)) :=
  inferInstance

example (G : TrSpec Expr State Event GF) :
    TrSpec.Mono fun X : TrSpec Expr State Event GF => G Uₛ (□ₛ (X ∨ₛ G)) :=
  inferInstance

example (A G : TrSpec Expr State Event GF) :
    TrSpec.Cont fun X : TrSpec Expr State Event GF => G ∨ₛ (A →ₛ (G ∧ₛ TrSpec.shift X)) :=
  inferInstance

example (G : TrSpec Expr State Event GF) : (□ₛ G) ⊑ₛ TrSpec.nu (TrSpec.alwaysBody G) :=
  TrSpec.always_le_nu G

example (G : TrSpec Expr State Event GF) : TrSpec.nu (TrSpec.alwaysBody G) ⊑ₛ (□ₛ G) :=
  TrSpec.nu_le_always G

example (G₁ G₂ : TrSpec Expr State Event GF) (τ : Trace (EventCfg Expr State Event)) :
    (TrSpec.mu (TrSpec.untilBody G₁ G₂)).external τ ↔ (G₁.external Uₜ G₂.external) τ :=
  TrSpec.mu_until_ext_iff G₁ G₂ τ

end LantanaTest.TrSpec
