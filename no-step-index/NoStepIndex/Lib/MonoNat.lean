module

public import Iris.Algebra.Lib.MonoNat
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import NoStepIndex.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Monotone natural numbers

Iris-Lean's monotone natural numbers (`Iris.BI.Lib.MonoNat`) in the base, at `iProp B GF`: the
authority `γ ↪●MN{dq} n` (`monoNatAuth γ dq n`) owns a fraction `dq` of a natural number that
only grows, and `γ ↪◯MN n` (`monoNatLb γ n`) is a persistent lower bound of it. The base has them
when the finite maps from ghost names to Iris-Lean's algebra `MonoNat` are a component of it
(`Component (GenMap MonoNat) B`), which instance search finds in a product of algebras. They are
first-order: they have the rank `Rank.zero`, so an invariant of any rank stores them. The
conventions are those of `Lib/Token.lean`. The names are at the root of the package, as those of
the other libraries, where Iris-Lean's are in its namespace `MonoNat`, the name of its algebra: a
rule is Iris-Lean's name with `own` left out, after the prefix `monoNat` (`MonoNat.auth_lb_own_valid` is
`monoNat_auth_lb_valid`, `MonoNat.lb_own_get` is `monoNat_lb_get`, `MonoNat.own_update` is
`monoNat_update`). `icombine` on the authority and a lower bound gives that the bound is below the
number (`combineSepGives_monoNatAuth_monoNatLb`).

The numbers are natural numbers, as in Iris; Iris-Lean's algebra takes them as `MaxNat`, whose
sum is the maximum.

Not ported: the instances `Timeless` (the logic has no later), and the class `MonoNatG` of
Iris-Lean's ghost state, for which the component `Component (GenMap MonoNat) B` stands.

## Main statements
`monoNat_alloc_strong`, `monoNat_alloc`, `monoNat_auth_lb_valid`, `monoNat_lb_get`,
`monoNat_update` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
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

/-- The authority lives in the base, so it fits at every rank. -/
instance HasRank.monoNatAuth (γ : GName) (dq : DFrac) (n : Nat) :
    HasRank (monoNatAuth γ dq n : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A lower bound lives in the base, so it fits at every rank. -/
instance HasRank.monoNatLb (γ : GName) (n : Nat) :
    HasRank (monoNatLb γ n : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A discarded fraction of the authority is persistent (Iris-Lean's instance
`@[rocq_alias mono_nat_auth_own_persistent]`). -/
instance monoNatAuth_persistent : Persistent (γ ↪●MN□ n : iProp B GF) := by
  unfold monoNatAuth; infer_instance

/-- A lower bound is persistent (Iris-Lean's instance
`@[rocq_alias mono_nat_lb_own_persistent]`). -/
instance monoNatLb_persistent : Persistent (γ ↪◯MN n : iProp B GF) := by
  unfold monoNatLb; infer_instance

/-! ## Fractions -/

/-- Fractions of the authority split and combine. -/
theorem monoNat_auth_op :
    (γ ↪●MN{dq₁ • dq₂} n) ⊣⊢ ((γ ↪●MN{dq₁} n) ∗ (γ ↪●MN{dq₂} n) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ) (MonoNat.auth_dfrac_op ..))).trans
    ownNamed_op

/-- The owned fractions of the authority are fractional (Iris-Lean's instance
`@[rocq_alias mono_nat_auth_own_fractional]`). -/
instance monoNatAuth_fractional (γ : GName) (n : Nat) :
    Fractional (fun q : Qp => (γ ↪●MN{.own q} n : iProp B GF)) where
  fractional p q := monoNat_auth_op (dq₁ := .own p) (dq₂ := .own q)

/-- An owned fraction of the authority, as a fractional proposition (Iris-Lean's instance
`@[rocq_alias mono_nat_auth_own_as_fractional]`). -/
instance asFractional_monoNatAuth {ioΦ ioq : InOut} (γ : GName) (n : Nat) (q : Qp) :
    AsFractional (γ ↪●MN{.own q} n : iProp B GF) ioΦ (fun q => γ ↪●MN{.own q} n) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := monoNatAuth_fractional γ n

/-! ## Rules -/

/-- Two fractions of the authority agree on the number (Iris-Lean's `MonoNat.auth_own_agree`). -/
theorem monoNat_auth_agree :
    (γ ↪●MN{dq₁} n₁) ∗ (γ ↪●MN{dq₂} n₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ n₁ = n₂⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    let ⟨hq, hn⟩ := (MonoNat.auth_dfrac_op_valid ..).mp h
    ⟨hq, congrArg MaxNat.toNat hn⟩

/-- There is only one whole authority of each name (Iris-Lean's `MonoNat.auth_own_exclusive`). -/
theorem monoNat_auth_exclusive : (γ ↪●MN n₁) ∗ (γ ↪●MN n₂) ⊢ (False : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_elim' fun h =>
    ((MonoNat.auth_op_valid ..).mp h).elim

/-- A lower bound is below the number of the authority (Iris-Lean's
`MonoNat.auth_lb_own_valid`). -/
theorem monoNat_auth_lb_valid :
    (γ ↪●MN{dq} n) ∗ (γ ↪◯MN m) ⊢ (⌜✓ dq ∧ m ≤ n⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    (MonoNat.both_dfrac_valid ..).mp h

/-- `icombine` on the authority and a lower bound gives that the bound is below the number, as
Iris-Lean's `icombine` on `iOwn` gives the validity of the composition. -/
instance combineSepGives_monoNatAuth_monoNatLb :
    CombineSepGives (γ ↪●MN{dq} n : iProp B GF) (γ ↪◯MN m) iprop(⌜✓ dq ∧ m ≤ n⌝) where
  combine_sep_gives := monoNat_auth_lb_valid.trans persistently_pure.2

/-- The authority gives its number as a lower bound (Iris-Lean's `MonoNat.lb_own_get`). -/
theorem monoNat_lb_get : (γ ↪●MN{dq} n) ⊢ (γ ↪◯MN n : iProp B GF) :=
  ownNamed_mono (MonoNat.ord ..)

/-- A lower bound gives every smaller one (Iris-Lean's `MonoNat.lb_own_le`). -/
theorem monoNat_lb_le (h : m ≤ n) : (γ ↪◯MN n) ⊢ (γ ↪◯MN m : iProp B GF) :=
  ownNamed_mono (MonoNat.lb_mono_ord (MaxNat.ofNat m) (MaxNat.ofNat n) h)

open scoped Iris.MonoNat in
/-- The lower bound `0` holds of every name (Iris-Lean's `MonoNat.lb_own_0`). -/
theorem monoNat_lb_zero (γ : GName) : ⊢ (|==> γ ↪◯MN 0 : iProp B GF) :=
  ownNamed_unit (ε := MonoNat.lb 0)

/-- A whole authority and its lower bound at the value `n`, at a fresh name that satisfies the
infinite predicate `P` (Iris-Lean's `MonoNat.own_alloc_strong`, which asks of `P` an element
above every number). -/
theorem monoNat_alloc_strong (n : Nat) (hP : PredInfinite P) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∗ (γ ↪●MN n) ∗ (γ ↪◯MN n) : iProp B GF) :=
  (ownBaseNamed_alloc_strong hP ((MonoNat.both_valid ..).mpr (Nat.le_refl n))).trans <|
    bupd_mono <| exists_mono fun _ => sep_mono_right ownNamed_op.1

/-- A whole authority and its lower bound at the value `n`, at a fresh name outside the list `G`
(Iris-Lean has none: its `MonoNat.own_alloc_strong` at a predicate that leaves out the names of
`G`). -/
theorem monoNat_alloc_cofinite (n : Nat) (G : List GName) :
    ⊢ (|==> ∃ γ, ⌜γ ∉ G⌝ ∗ (γ ↪●MN n) ∗ (γ ↪◯MN n) : iProp B GF) :=
  monoNat_alloc_strong n (PredInfinite.not_mem G)

/-- A whole authority and its lower bound at the value `n`, at a fresh name (Iris-Lean's
`MonoNat.own_alloc`). -/
theorem monoNat_alloc (n : Nat) : ⊢ (|==> ∃ γ, (γ ↪●MN n) ∗ (γ ↪◯MN n) : iProp B GF) :=
  (ownBaseNamed_alloc ((MonoNat.both_valid ..).mpr (Nat.le_refl n))).trans <|
    bupd_mono <| exists_mono fun _ => ownNamed_op.1

/-- A whole authority grows, and gives its new number as a lower bound (Iris-Lean's
`MonoNat.own_update`). -/
theorem monoNat_update (h : n ≤ n') :
    (γ ↪●MN n) ⊢ (iprop(|==> ((γ ↪●MN n') ∗ (γ ↪◯MN n'))) : iProp B GF) :=
  (ownNamed_update (MonoNat.update (MaxNat.ofNat n') h)).trans <| bupd_mono <|
    (and_intro .rfl monoNat_lb_get).trans persistent_and_sep_mp

/-- A fraction of the authority is discarded, and becomes persistent (Iris-Lean's
`MonoNat.own_persist`). -/
theorem monoNat_persist : (γ ↪●MN{dq} n) ⊢ (|==> γ ↪●MN□ n : iProp B GF) :=
  ownNamed_update (MonoNat.auth_persist _ _)

/-- A discarded fraction of the authority gives back an owned one (Iris-Lean's
`MonoNat.own_unpersist`). -/
theorem monoNat_unpersist : (γ ↪●MN□ n) ⊢ (|==> ∃ q, γ ↪●MN{.own q} n : iProp B GF) :=
  (ownNamed_updateP (MonoNat.auth_unpersist _)).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => γ ↪●MN{.own q} n) q

end NoStepIndex

end
