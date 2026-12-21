/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Lib.MonoNat

/-! # Monotone non-negative integers

Iris-Lean's monotone integers (`Iris.BI.Lib.MonoZ`) in the base, in the form of the package's
`NoStepIndex.Lib.MonoNat` and over Lantana's monotone natural numbers: the authority
`γ ↪●MZ{dq} n` owns a fraction `dq` of a non-negative integer that only grows, and `γ ↪◯MZ n` is a
persistent lower bound of it. The base has them when it has the monotone natural numbers
(`Component (GenMap MonoNat) B`, in place of Iris-Lean's `MonoZG`). They have the rank zero, so an
invariant of any rank stores them.

## Main statements
`monoZ_alloc`, `monoZ_auth_lb_valid`, `monoZ_lb_get`, `monoZ_lb_le`, `monoZ_update` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode NoStepIndex

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  [Component (GenMap MonoNat) B]

/-- The authority over the integer named `γ`: a fraction `dq` of it, at the value `n`, which is
not negative (Iris-Lean's `MonoZ.auth_own`). -/
def monoZAuth (γ : GName) (dq : DFrac) (n : Int) : iProp B GF :=
  iprop(⌜0 ≤ n⌝ ∗ γ ↪●MN{dq} n.toNat)

/-- A lower bound `n` of the integer named `γ`, which is not negative (Iris-Lean's
`MonoZ.lb_own`). -/
def monoZLb (γ : GName) (n : Int) : iProp B GF :=
  iprop(⌜0 ≤ n⌝ ∗ γ ↪◯MN n.toNat)

@[inherit_doc monoZAuth] notation γ " ↪●MZ{" dq "} " n => monoZAuth γ dq n
@[inherit_doc monoZAuth] notation γ " ↪●MZ " n => monoZAuth γ (DFrac.own 1) n
@[inherit_doc monoZAuth] notation γ " ↪●MZ□ " n => monoZAuth γ DFrac.discard n
@[inherit_doc monoZLb] notation γ " ↪◯MZ " n => monoZLb γ n

variable {γ : GName} {dq dq₁ dq₂ : DFrac} {n n' n₁ n₂ m : Int}

instance HasRank.monoZAuth (γ : GName) (dq : DFrac) (n : Int) :
    HasRank (monoZAuth γ dq n : iProp B GF) Rank.zero := by
  unfold Lantana.monoZAuth; infer_instance

instance HasRank.monoZLb (γ : GName) (n : Int) : HasRank (monoZLb γ n : iProp B GF) Rank.zero := by
  unfold Lantana.monoZLb; infer_instance

/-- Iris-Lean's instance `@[rocq_alias mono_Z_auth_own_persistent]`. -/
instance monoZAuth_persistent : Persistent (γ ↪●MZ□ n : iProp B GF) := by
  unfold monoZAuth; infer_instance

/-- Iris-Lean's instance `@[rocq_alias mono_Z_lb_own_persistent]`. -/
instance monoZLb_persistent : Persistent (γ ↪◯MZ n : iProp B GF) := by
  unfold monoZLb; infer_instance

/-! ## Fractions -/

theorem monoZ_auth_op :
    (γ ↪●MZ{dq₁ • dq₂} n) ⊣⊢ ((γ ↪●MZ{dq₁} n) ∗ (γ ↪●MZ{dq₂} n) : iProp B GF) := by
  unfold monoZAuth
  constructor
  · iintro ⟨%hn, H⟩
    icases monoNat_auth_op.1 $$ H with ⟨H1, H2⟩
    iframe %hn H1 H2
  · iintro ⟨⟨%hn, H1⟩, -, H2⟩
    iframe %hn
    iapply monoNat_auth_op.2
    iframe H1 H2

/-- Iris-Lean's instance `@[rocq_alias mono_Z_auth_own_fractional]`. -/
instance monoZAuth_fractional (γ : GName) (n : Int) :
    Fractional (fun q : Qp => (γ ↪●MZ{.own q} n : iProp B GF)) where
  fractional p q := monoZ_auth_op (dq₁ := .own p) (dq₂ := .own q)

/-- Iris-Lean's instance `@[rocq_alias mono_Z_auth_own_as_fractional]`. -/
instance asFractional_monoZAuth {ioΦ ioq : InOut} (γ : GName) (n : Int) (q : Qp) :
    AsFractional (γ ↪●MZ{.own q} n : iProp B GF) ioΦ (fun q => γ ↪●MZ{.own q} n) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := monoZAuth_fractional γ n

/-! ## Rules -/

/-- Iris-Lean's `MonoZ.auth_own_agree`. -/
theorem monoZ_auth_agree :
    (γ ↪●MZ{dq₁} n₁) ∗ (γ ↪●MZ{dq₂} n₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ n₁ = n₂⌝ : iProp B GF) := by
  unfold monoZAuth
  iintro ⟨⟨%hn₁, H1⟩, ⟨%hn₂, H2⟩⟩
  icases monoNat_auth_agree $$ [$H1 $H2] with %⟨hdq, heq⟩
  ipureintro
  exact ⟨hdq, by omega⟩

/-- Iris-Lean's `MonoZ.auth_own_exclusive`. -/
theorem monoZ_auth_exclusive : (γ ↪●MZ n₁) ∗ (γ ↪●MZ n₂) ⊢ (False : iProp B GF) := by
  unfold monoZAuth
  iintro ⟨⟨-, H1⟩, ⟨-, H2⟩⟩
  iapply monoNat_auth_exclusive $$ [$H1 $H2]

/-- Iris-Lean's `MonoZ.auth_lb_own_valid`. -/
theorem monoZ_auth_lb_valid :
    (γ ↪●MZ{dq} n) ∗ (γ ↪◯MZ m) ⊢ (⌜✓ dq ∧ m ≤ n⌝ : iProp B GF) := by
  unfold monoZAuth monoZLb
  iintro ⟨⟨%hn, Hauth⟩, ⟨%hm, Hlb⟩⟩
  icases monoNat_auth_lb_valid $$ [$Hauth $Hlb] with %⟨hdq, hle⟩
  ipureintro
  exact ⟨hdq, by omega⟩

/-- Iris-Lean's `MonoZ.lb_own_get`. -/
theorem monoZ_lb_get : (γ ↪●MZ{dq} n) ⊢ (γ ↪◯MZ n : iProp B GF) := by
  unfold monoZAuth monoZLb
  iintro ⟨$, H⟩
  iapply monoNat_lb_get $$ H

/-- Iris-Lean's `MonoZ.lb_own_le`. -/
theorem monoZ_lb_le (h : n' ≤ n) (h0 : 0 ≤ n') : (γ ↪◯MZ n) ⊢ (γ ↪◯MZ n' : iProp B GF) := by
  unfold monoZLb
  iintro ⟨-, H⟩
  iframe %h0
  iapply monoNat_lb_le (by omega) $$ H

/-- Iris-Lean's `MonoZ.lb_own_0`. -/
theorem monoZ_lb_zero (γ : GName) : ⊢ (|==> γ ↪◯MZ 0 : iProp B GF) := by
  unfold monoZLb
  simp only [Int.toNat_zero]
  imod monoNat_lb_zero γ with H
  imodintro
  iframe H
  ipureintro
  omega

/-- Iris-Lean's `MonoZ.own_alloc`. -/
theorem monoZ_alloc (n : Int) (h : 0 ≤ n) :
    ⊢ (|==> ∃ γ, (γ ↪●MZ n) ∗ (γ ↪◯MZ n) : iProp B GF) := by
  unfold monoZAuth monoZLb
  imod monoNat_alloc n.toNat with ⟨%γ, H1, H2⟩
  imodintro
  iexists γ
  iframe %h H1 H2

/-- Iris-Lean's `MonoZ.own_update`. -/
theorem monoZ_update (h : n ≤ n') :
    (γ ↪●MZ n) ⊢ (iprop(|==> ((γ ↪●MZ n') ∗ (γ ↪◯MZ n'))) : iProp B GF) := by
  iintro H
  ihave >Hauth : |==> (γ ↪●MZ n') $$ [H]
  · unfold monoZAuth
    icases H with ⟨%hn, H⟩
    imod monoNat_update (n' := n'.toNat) (by omega) $$ H with ⟨H, -⟩
    imodintro
    iframe H
    ipureintro
    omega
  · imodintro
    ihave #$ := monoZ_lb_get $$ Hauth
    iframe

/-- Iris-Lean's `MonoZ.own_persist`. -/
theorem monoZ_persist : (γ ↪●MZ{dq} n) ⊢ (|==> γ ↪●MZ□ n : iProp B GF) := by
  unfold monoZAuth
  iintro ⟨$, H⟩
  iapply monoNat_persist $$ H

/-- Iris-Lean's `MonoZ.own_unpersist`. -/
theorem monoZ_unpersist : (γ ↪●MZ□ n) ⊢ (|==> ∃ q, γ ↪●MZ{.own q} n : iProp B GF) := by
  unfold monoZAuth
  iintro ⟨%hn, H⟩
  imod monoNat_unpersist $$ H with ⟨%q, H⟩
  imodintro
  iexists q
  iframe %hn H

end Lantana

end
