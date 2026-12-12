/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import Iris.Algebra.Lib.MonoNat
public import Iris.BI.Lib.Fractional

/-! # Monotone natural numbers

The authority `γ ↪●MN{dq} n` over a natural number that only grows, and the persistent lower
bounds `γ ↪◯MN n`, through `iOwn` at the camera `MonoNat` of a `MonoNatG G` signature. Names
and statements are those of Iris-Lean's `Iris/BI/Lib/MonoNat.lean`, over `IProp I (GRes G) F`.
-/

@[expose] public noncomputable section

namespace Lantana
open Iris Auth BI MonoNat NoStepIndex Ghost

universe u

/-- The camera of monotone natural numbers is in the signature `G`. -/
class MonoNatG (G : GSig.{u}) where
  elem : ElemG G MonoNat
  name : GName

attribute [reducible, instance] MonoNatG.elem

namespace MonoNat

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} [MonoNatG G]
open MonoNatG

/-- The fraction `dq` of the authority of `γ`, at `n`. -/
def auth_own (γ : GName) (dq : DFrac) (n : MaxNat) : IProp I (GRes G) F :=
  iOwn (E := elem) γ (MonoNat.auth dq n)

/-- The number of `γ` is at least `n`. -/
def lb_own (γ : GName) (n : MaxNat) : IProp I (GRes G) F :=
  iOwn (E := elem) γ (MonoNat.lb n)

notation γ " ↪●MN{" dq "} " n => auth_own γ dq n
notation γ " ↪●MN " n => auth_own γ (DFrac.own 1) n
notation γ " ↪●MN□ " n => auth_own γ DFrac.discard n
notation γ " ↪◯MN " n => lb_own γ n

variable {γ : GName}

instance {n : MaxNat} : Persistent (PROP := IProp I (GRes G) F) (γ ↪●MN□ n) := by
  unfold auth_own
  infer_instance

instance {n : MaxNat} : Persistent (PROP := IProp I (GRes G) F) (γ ↪◯MN n) := by
  unfold lb_own
  infer_instance

instance : IsUnit (◯MN 0 : MonoNat) := by
  infer_instance

instance {n : MaxNat} :
    Fractional (PROP := IProp I (GRes G) F) (fun q : Qp => γ ↪●MN{.own q} n) where
  fractional p q := by
    unfold auth_own
    rw [←iOwn_op.to_eq]
    exact (congrArg (iOwn _) (auth_dfrac_op (.own p) (.own q) _)).to_bi

instance {n : MaxNat} (q : Qp) {ioΦ ioq : ProofMode.InOut} :
    AsFractional (PROP := IProp I (GRes G) F) (γ ↪●MN{.own q} n) ioΦ
      (fun q : Qp => γ ↪●MN{.own q} n) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

theorem auth_own_agree (γ : GName) (dq1 dq2 : DFrac) (n1 n2 : MaxNat) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MN{dq1} n1) -∗ (γ ↪●MN{dq2} n2) -∗
      ⌜✓ (dq1 • dq2) ∧ n1 = n2⌝ := by
  unfold auth_own
  iintro H1 H2
  icases iOwn_valid_op $$ [$H1 $H2] with %Hvalid
  ipureintro
  exact (auth_dfrac_op_valid dq1 dq2 n1 n2).mp Hvalid

theorem auth_own_exclusive (γ : GName) (n1 n2 : MaxNat) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MN n1) -∗ (γ ↪●MN n2) -∗ False := by
  unfold auth_own
  iintro H1 H2
  icases iOwn_valid_op $$ [$H1 $H2] with %Hvalid
  ipureintro
  exact (auth_op_valid _ _).mp Hvalid

theorem auth_lb_own_valid (γ : GName) (dq : DFrac) (n m : MaxNat) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MN{dq} n) -∗ (γ ↪◯MN m) -∗ ⌜✓ dq ∧ m ≤ n⌝ := by
  unfold auth_own lb_own
  iintro H1 H2
  icases iOwn_valid_op $$ [$H1 $H2] with %Hvalid
  ipureintro
  exact (both_dfrac_valid dq n m).mp Hvalid

theorem lb_own_get (γ : GName) (dq : DFrac) (n : MaxNat) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MN{dq} n) -∗ (γ ↪◯MN n) := by
  unfold auth_own lb_own
  iintro H
  iapply iOwn_ord_mono $$ H
  exact MonoNat.ord _ _

theorem lb_own_le (γ : GName) (n n' : MaxNat) (h : n' ≤ n) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯MN n) -∗ (γ ↪◯MN n') := by
  unfold lb_own
  iintro H
  iapply iOwn_ord_mono $$ H
  exact MonoNat.lb_mono_ord _ _ h

theorem lb_own_0 (γ : GName) : ⊢@{IProp I (GRes G) F} |==> (γ ↪◯MN 0) := by
  unfold lb_own
  iapply iOwn_unit

theorem own_alloc_strong (P : Nat → Prop) (n : MaxNat) (hP : ∀ N, ∃ k, N ≤ k ∧ P k) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜P γ⌝ ∗ (γ ↪●MN n) ∗ γ ↪◯MN n := by
  unfold auth_own lb_own
  imod iOwn_alloc_strong (A := MonoNat) ((●MN n) • (◯MN n)) P hP with ⟨%γ, ⟨H1, H2⟩⟩
  · simp [both_valid]
  imodintro
  iexists γ
  iframe H1
  icases iOwn_op $$ H2 with ⟨$,$⟩

theorem own_alloc (n : MaxNat) :
    ⊢@{IProp I (GRes G) F} |==> (∃ γ, (γ ↪●MN n) ∗ (γ ↪◯MN n)) := by
  imod (own_alloc_strong (fun _ => True) n) with ⟨%γ, ⟨-, H⟩⟩
  · intro n; exact ⟨n, Nat.le_refl n, trivial⟩
  · iexists γ
    imodintro
    iframe

theorem own_update (γ : GName) (n n' : MaxNat) (h : n ≤ n') :
    ⊢@{IProp I (GRes G) F} (γ ↪●MN n) ==∗ (γ ↪●MN n') ∗ (γ ↪◯MN n') := by
  iintro H
  ihave >Hauth : |==> (γ ↪●MN n') $$ [H]
  · unfold auth_own
    iapply iOwn_update $$ H
    exact update _ h
  · imodintro
    ihave #$ := lb_own_get $$ Hauth
    iframe

theorem own_persist (γ : GName) (dq : DFrac) (a : MaxNat) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MN{dq} a) ==∗ (γ ↪●MN□ a) := by
  unfold auth_own
  iintro H
  iapply iOwn_update $$ H
  exact auth_persist _ _

theorem own_unpersist (γ : GName) (a : MaxNat) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MN□ a) ==∗ (∃ q, γ ↪●MN{DFrac.own q} a) := by
  unfold auth_own
  iintro H
  imod iOwn_updateP (auth_unpersist _) $$ H with ⟨%a, ⟨%H, H⟩⟩
  obtain ⟨q, Hq⟩ := H
  imodintro
  iexists q
  rw [←Hq]
  iframe

/-- The authority has the least rank. -/
instance HasRank.auth_own (γ : GName) (dq : DFrac) (n : MaxNat) :
    HasRank (MonoNat.auth_own γ dq n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoNat.auth_own; infer_instance

/-- A lower bound has the least rank. -/
instance HasRank.lb_own (γ : GName) (n : MaxNat) :
    HasRank (MonoNat.lb_own γ n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoNat.lb_own; infer_instance

end MonoNat

end Lantana

end
