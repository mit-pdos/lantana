module

public import Iris.Algebra.Lib.MonoNat
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import NoStepIndex.ProgramLogic.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Monotone natural numbers

Iris-Lean's monotone natural numbers (`Iris.BI.Lib.MonoNat`) in the base, at `iProp B GF`: the
authority `γ ↪●MN{dq} n` owns a fraction `dq` of a natural number that only grows, and
`γ ↪◯MN n` is a persistent lower bound of it. The base has them when the finite maps from ghost
names to Iris-Lean's algebra `MonoNat` are a component of it (`Component (GenMap MonoNat) B`),
which instance search finds in a product of algebras. They are first-order: they have the rank
`Rank.zero`, so an invariant of any rank stores them.

The numbers are natural numbers, as in Iris; Iris-Lean's algebra takes them as `MaxNat`, whose
sum is the maximum.

## Main statements
`MonoNat.own_alloc`, `MonoNat.authOwn_lbOwn_valid`, `MonoNat.lbOwn_get`, `MonoNat.own_update` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA

namespace MonoNat

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [Component (GenMap Iris.MonoNat) B]

/-- The authority over the number named `γ`: a fraction `dq` of it, at the value `n`. -/
def authOwn (γ : GName) (dq : DFrac) (n : Nat) : iProp B GF :=
  ownBaseNamed γ (Iris.MonoNat.auth dq (MaxNat.ofNat n))

/-- A lower bound `n` of the number named `γ`. -/
def lbOwn (γ : GName) (n : Nat) : iProp B GF :=
  ownBaseNamed γ (Iris.MonoNat.lb (MaxNat.ofNat n))

@[inherit_doc authOwn] notation γ " ↪●MN{" dq "} " n => authOwn γ dq n
@[inherit_doc authOwn] notation γ " ↪●MN " n => authOwn γ (DFrac.own 1) n
@[inherit_doc authOwn] notation γ " ↪●MN□ " n => authOwn γ DFrac.discard n
@[inherit_doc lbOwn] notation γ " ↪◯MN " n => lbOwn γ n

variable {γ : GName} {dq dq₁ dq₂ : DFrac} {n n' n₁ n₂ m : Nat}

/-- The authority lives in the base, so it fits at every rank. -/
instance _root_.NoStepIndex.HasRank.monoNatAuthOwn (γ : GName) (dq : DFrac) (n : Nat) :
    HasRank (authOwn γ dq n : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A lower bound lives in the base, so it fits at every rank. -/
instance _root_.NoStepIndex.HasRank.monoNatLbOwn (γ : GName) (n : Nat) :
    HasRank (lbOwn γ n : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A discarded fraction of the authority is persistent. -/
instance authOwn_persistent : Persistent (γ ↪●MN□ n : iProp B GF) := by
  unfold authOwn; infer_instance

/-- A lower bound is persistent. -/
instance lbOwn_persistent : Persistent (γ ↪◯MN n : iProp B GF) := by
  unfold lbOwn; infer_instance

/-! ## Fractions -/

/-- Fractions of the authority split and combine. -/
theorem authOwn_op :
    (γ ↪●MN{dq₁ • dq₂} n) ⊣⊢ ((γ ↪●MN{dq₁} n) ∗ (γ ↪●MN{dq₂} n) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ) (Iris.MonoNat.auth_dfrac_op ..))).trans
    ownNamed_op

/-- The owned fractions of the authority are fractional. -/
instance authOwn_fractional (γ : GName) (n : Nat) :
    Fractional (fun q : Qp => (γ ↪●MN{.own q} n : iProp B GF)) where
  fractional p q := authOwn_op (dq₁ := .own p) (dq₂ := .own q)

/-- An owned fraction of the authority, as a fractional proposition. -/
instance asFractional_authOwn {ioΦ ioq : InOut} (γ : GName) (n : Nat) (q : Qp) :
    AsFractional (γ ↪●MN{.own q} n : iProp B GF) ioΦ (fun q => γ ↪●MN{.own q} n) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := authOwn_fractional γ n

/-! ## Rules -/

/-- Two fractions of the authority agree on the number. -/
theorem authOwn_agree :
    (γ ↪●MN{dq₁} n₁) ∗ (γ ↪●MN{dq₂} n₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ n₁ = n₂⌝ : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h =>
    let ⟨hq, hn⟩ := (Iris.MonoNat.auth_dfrac_op_valid ..).mp h
    ⟨hq, congrArg MaxNat.toNat hn⟩

/-- There is only one whole authority of each name. -/
theorem authOwn_exclusive : (γ ↪●MN n₁) ∗ (γ ↪●MN n₂) ⊢ (False : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_elim' fun h =>
    ((Iris.MonoNat.auth_op_valid ..).mp h).elim

/-- A lower bound is below the number of the authority. -/
theorem authOwn_lbOwn_valid :
    (γ ↪●MN{dq} n) ∗ (γ ↪◯MN m) ⊢ (⌜✓ dq ∧ m ≤ n⌝ : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h =>
    (Iris.MonoNat.both_dfrac_valid ..).mp h

/-- The authority gives its number as a lower bound. -/
theorem lbOwn_get : (γ ↪●MN{dq} n) ⊢ (γ ↪◯MN n : iProp B GF) :=
  ownNamed_mono (Iris.MonoNat.ord ..)

/-- A lower bound gives every smaller one. -/
theorem lbOwn_le (h : m ≤ n) : (γ ↪◯MN n) ⊢ (γ ↪◯MN m : iProp B GF) :=
  ownNamed_mono (Iris.MonoNat.lb_mono_ord (MaxNat.ofNat m) (MaxNat.ofNat n) h)

open scoped Iris.MonoNat in
/-- The lower bound `0` holds of every name. -/
theorem lbOwn_zero (γ : GName) : ⊢ (|==> γ ↪◯MN 0 : iProp B GF) :=
  ownOf_unit.2.trans (ownOf_update (GenMap.unit_update_singleton (ε := Iris.MonoNat.lb 0) γ))

/-- A whole authority and its lower bound at a fresh name. -/
theorem own_alloc (n : Nat) : ⊢ (|==> ∃ γ, (γ ↪●MN n) ∗ (γ ↪◯MN n) : iProp B GF) :=
  (ownNamed_alloc fun _ => (Iris.MonoNat.both_valid ..).mpr (Nat.le_refl n)).trans <|
    bupd_mono <| exists_mono fun _ => ownNamed_op.1

/-- A whole authority grows, and gives its new number as a lower bound. -/
theorem own_update (h : n ≤ n') :
    (γ ↪●MN n) ⊢ (iprop(|==> ((γ ↪●MN n') ∗ (γ ↪◯MN n'))) : iProp B GF) :=
  (ownNamed_update (Iris.MonoNat.update (MaxNat.ofNat n') h)).trans <| bupd_mono <|
    (and_intro .rfl lbOwn_get).trans persistent_and_sep_mp

/-- A fraction of the authority is discarded, and becomes persistent. -/
theorem own_persist : (γ ↪●MN{dq} n) ⊢ (|==> γ ↪●MN□ n : iProp B GF) :=
  ownNamed_update (Iris.MonoNat.auth_persist _ _)

/-- A discarded fraction of the authority gives back an owned one. -/
theorem own_unpersist : (γ ↪●MN□ n) ⊢ (|==> ∃ q, γ ↪●MN{.own q} n : iProp B GF) :=
  (ownOf_updateV fun z hz =>
    GenMap.singleton_updateP_valid (Iris.MonoNat.auth_unpersist _) z hz).trans <|
    bupd_mono <| exists_elim fun _ => pure_elim_left fun ⟨_, ⟨q, e⟩, ey⟩ => by
      subst ey e; exact exists_intro (Ψ := fun q => γ ↪●MN{.own q} n) q

end MonoNat

end NoStepIndex

end
