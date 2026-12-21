/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Lib.MonoNat
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import Lantana.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Monotone natural numbers

The package's `NoStepIndex.Lib.MonoNat` at Lantana's universes, a base in `Type 2`.
Iris-Lean's monotone natural numbers (`Iris.BI.Lib.MonoNat`) in the base: the authority
`γ ↪●MN{dq} n` owns a fraction `dq` of a number that only grows, and `γ ↪◯MN n` is a persistent
lower bound of it. The base has them when `Component (GenMap MonoNat) B` (in place of Iris-Lean's
`MonoNatG`). They have the rank zero, so an invariant of any rank stores them.

## Main statements
`monoNat_alloc_strong`, `monoNat_alloc`, `monoNat_auth_lb_valid`, `monoNat_lb_get`,
`monoNat_update` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  [Component (GenMap MonoNat) B]

/-- The authority over the number named `γ`: a fraction `dq` of it, at the value `n` (Iris-Lean's
`MonoNat.auth_own`). -/
def monoNatAuth (γ : GName) (dq : DFrac) (n : Nat) : iProp B GF :=
  ownBaseNamed γ (MonoNat.auth dq (MaxNat.ofNat n))

/-- A lower bound `n` of the number named `γ` (Iris-Lean's `MonoNat.lb_own`). -/
def monoNatLb (γ : GName) (n : Nat) : iProp B GF :=
  ownBaseNamed γ (MonoNat.lb (MaxNat.ofNat n))

@[inherit_doc monoNatAuth] notation γ " ↪●MN{" dq "} " n => monoNatAuth γ dq n
@[inherit_doc monoNatAuth] notation γ " ↪●MN " n => monoNatAuth γ (DFrac.own 1) n
@[inherit_doc monoNatAuth] notation γ " ↪●MN□ " n => monoNatAuth γ DFrac.discard n
@[inherit_doc monoNatLb] notation γ " ↪◯MN " n => monoNatLb γ n

variable {γ : GName} {dq dq₁ dq₂ : DFrac} {n n' n₁ n₂ m : Nat} {P : GName → Prop}

instance HasRank.monoNatAuth (γ : GName) (dq : DFrac) (n : Nat) :
    HasRank (monoNatAuth γ dq n : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

instance HasRank.monoNatLb (γ : GName) (n : Nat) :
    HasRank (monoNatLb γ n : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- Iris-Lean's instance `@[rocq_alias mono_nat_auth_own_persistent]`. -/
instance monoNatAuth_persistent : Persistent (γ ↪●MN□ n : iProp B GF) := by
  unfold monoNatAuth; infer_instance

/-- Iris-Lean's instance `@[rocq_alias mono_nat_lb_own_persistent]`. -/
instance monoNatLb_persistent : Persistent (γ ↪◯MN n : iProp B GF) := by
  unfold monoNatLb; infer_instance

/-! ## Fractions -/

theorem monoNat_auth_op :
    (γ ↪●MN{dq₁ • dq₂} n) ⊣⊢ ((γ ↪●MN{dq₁} n) ∗ (γ ↪●MN{dq₂} n) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ) (MonoNat.auth_dfrac_op ..))).trans
    ownNamed_op

/-- Iris-Lean's instance `@[rocq_alias mono_nat_auth_own_fractional]`. -/
instance monoNatAuth_fractional (γ : GName) (n : Nat) :
    Fractional (fun q : Qp => (γ ↪●MN{.own q} n : iProp B GF)) where
  fractional p q := monoNat_auth_op (dq₁ := .own p) (dq₂ := .own q)

/-- Iris-Lean's instance `@[rocq_alias mono_nat_auth_own_as_fractional]`. -/
instance asFractional_monoNatAuth {ioΦ ioq : InOut} (γ : GName) (n : Nat) (q : Qp) :
    AsFractional (γ ↪●MN{.own q} n : iProp B GF) ioΦ (fun q => γ ↪●MN{.own q} n) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := monoNatAuth_fractional γ n

/-! ## Rules -/

/-- Iris-Lean's `MonoNat.auth_own_agree`. -/
theorem monoNat_auth_agree :
    (γ ↪●MN{dq₁} n₁) ∗ (γ ↪●MN{dq₂} n₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ n₁ = n₂⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    let ⟨hq, hn⟩ := (MonoNat.auth_dfrac_op_valid ..).mp h
    ⟨hq, congrArg MaxNat.toNat hn⟩

/-- Iris-Lean's `MonoNat.auth_own_exclusive`. -/
theorem monoNat_auth_exclusive : (γ ↪●MN n₁) ∗ (γ ↪●MN n₂) ⊢ (False : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_elim' fun h =>
    ((MonoNat.auth_op_valid ..).mp h).elim

/-- Iris-Lean's `MonoNat.auth_lb_own_valid`. -/
theorem monoNat_auth_lb_valid :
    (γ ↪●MN{dq} n) ∗ (γ ↪◯MN m) ⊢ (⌜✓ dq ∧ m ≤ n⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    (MonoNat.both_dfrac_valid ..).mp h

/-- `icombine` on the authority and a lower bound gives that the bound is below the number, where
Iris-Lean's on `iOwn` gives the validity of the composition. -/
instance combineSepGives_monoNatAuth_monoNatLb :
    CombineSepGives (γ ↪●MN{dq} n : iProp B GF) (γ ↪◯MN m) iprop(⌜✓ dq ∧ m ≤ n⌝) where
  combine_sep_gives := monoNat_auth_lb_valid.trans persistently_pure.2

/-- Iris-Lean's `MonoNat.lb_own_get`. -/
theorem monoNat_lb_get : (γ ↪●MN{dq} n) ⊢ (γ ↪◯MN n : iProp B GF) :=
  ownNamed_mono (MonoNat.ord ..)

/-- Iris-Lean's `MonoNat.lb_own_le`. -/
theorem monoNat_lb_le (h : m ≤ n) : (γ ↪◯MN n) ⊢ (γ ↪◯MN m : iProp B GF) :=
  ownNamed_mono (MonoNat.lb_mono_ord (MaxNat.ofNat m) (MaxNat.ofNat n) h)

open scoped Iris.MonoNat in
/-- Iris-Lean's `MonoNat.lb_own_0`. -/
theorem monoNat_lb_zero (γ : GName) : ⊢ (|==> γ ↪◯MN 0 : iProp B GF) :=
  ownNamed_unit (ε := MonoNat.lb 0)

/-- Iris-Lean's `MonoNat.own_alloc_strong`, which asks of `P` an element above every number. -/
theorem monoNat_alloc_strong (n : Nat) (hP : PredInfinite P) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∗ (γ ↪●MN n) ∗ (γ ↪◯MN n) : iProp B GF) :=
  (ownBaseNamed_alloc_strong hP ((MonoNat.both_valid ..).mpr (Nat.le_refl n))).trans <|
    bupd_mono <| exists_mono fun _ => sep_mono_right ownNamed_op.1

theorem monoNat_alloc_cofinite (n : Nat) (G : List GName) :
    ⊢ (|==> ∃ γ, ⌜γ ∉ G⌝ ∗ (γ ↪●MN n) ∗ (γ ↪◯MN n) : iProp B GF) :=
  monoNat_alloc_strong n (PredInfinite.not_mem G)

/-- Iris-Lean's `MonoNat.own_alloc`. -/
theorem monoNat_alloc (n : Nat) : ⊢ (|==> ∃ γ, (γ ↪●MN n) ∗ (γ ↪◯MN n) : iProp B GF) :=
  (ownBaseNamed_alloc ((MonoNat.both_valid ..).mpr (Nat.le_refl n))).trans <|
    bupd_mono <| exists_mono fun _ => ownNamed_op.1

/-- Iris-Lean's `MonoNat.own_update`. -/
theorem monoNat_update (h : n ≤ n') :
    (γ ↪●MN n) ⊢ (iprop(|==> ((γ ↪●MN n') ∗ (γ ↪◯MN n'))) : iProp B GF) :=
  (ownNamed_update (MonoNat.update (MaxNat.ofNat n') h)).trans <| bupd_mono <|
    (and_intro .rfl monoNat_lb_get).trans persistent_and_sep_mp

/-- Iris-Lean's `MonoNat.own_persist`. -/
theorem monoNat_persist : (γ ↪●MN{dq} n) ⊢ (|==> γ ↪●MN□ n : iProp B GF) :=
  ownNamed_update (MonoNat.auth_persist _ _)

/-- Iris-Lean's `MonoNat.own_unpersist`. -/
theorem monoNat_unpersist : (γ ↪●MN□ n) ⊢ (|==> ∃ q, γ ↪●MN{.own q} n : iProp B GF) :=
  (ownNamed_updateP (MonoNat.auth_unpersist _)).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => γ ↪●MN{.own q} n) q

end Lantana

end
