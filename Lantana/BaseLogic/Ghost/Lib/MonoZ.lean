/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.MonoNat

/-! # Monotone non-negative integers

The authority `γ ↪●MZ{dq} n` over a non-negative integer that only grows, and the persistent
lower bounds `γ ↪◯MZ n`, over the monotone natural numbers of a `MonoZG G` signature. Names and
statements are those of Iris-Lean's `Iris/BI/Lib/MonoZ.lean`, over `IProp I (GRes G) F`. -/

@[expose] public noncomputable section

namespace Lantana
open Iris BI NoStepIndex Ghost

universe u

/-- The camera of monotone integers is in the signature `G`. -/
class MonoZG (G : GSig.{u}) where
  natG : MonoNatG G

attribute [reducible, instance] MonoZG.natG

namespace MonoZ

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} [MonoZG G]

/-- The fraction `dq` of the authority of `γ`, at `n`. -/
def auth_own (γ : GName) (dq : DFrac) (n : Int) : IProp I (GRes G) F := iprop%
  ⌜0 ≤ n⌝ ∗ (γ ↪●MN{dq} MaxNat.ofNat n.toNat)

/-- The integer of `γ` is at least `n`. -/
def lb_own (γ : GName) (n : Int) : IProp I (GRes G) F := iprop%
  ⌜0 ≤ n⌝ ∗ (γ ↪◯MN MaxNat.ofNat n.toNat)

notation γ " ↪●MZ{" dq "} " n => auth_own γ dq n
notation γ " ↪●MZ " n => auth_own γ (DFrac.own 1) n
notation γ " ↪●MZ□ " n => auth_own γ DFrac.discard n
notation γ " ↪◯MZ " n => lb_own γ n

variable {γ : GName}

instance {n : Int} : Persistent (PROP := IProp I (GRes G) F) (γ ↪●MZ□ n) := by
  unfold auth_own
  infer_instance

instance {n : Int} : Persistent (PROP := IProp I (GRes G) F) (γ ↪◯MZ n) := by
  unfold lb_own
  infer_instance

instance {n : Int} : Fractional (PROP := IProp I (GRes G) F) (fun q : Qp => γ ↪●MZ{.own q} n)
    where
  fractional p q := by
    unfold auth_own
    constructor
    · iintro ⟨%Hn, H1, H2⟩
      iframe %Hn H1 H2
    · iintro ⟨⟨%Hn, H1⟩, -, H2⟩
      icombine H1 H2 as $
      iframe %Hn

instance {n : Int} (q : Qp) {ioΦ ioq : ProofMode.InOut} :
    AsFractional (PROP := IProp I (GRes G) F) (γ ↪●MZ{.own q} n) ioΦ
      (fun q : Qp => γ ↪●MZ{.own q} n) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

theorem auth_own_agree (γ : GName) (dq1 dq2 : DFrac) (n1 n2 : Int) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MZ{dq1} n1) -∗ (γ ↪●MZ{dq2} n2) -∗
      ⌜✓ (dq1 • dq2) ∧ n1 = n2⌝ := by
  unfold auth_own
  iintro ⟨%Hn1, H1⟩ ⟨%Hn2, H2⟩
  icases MonoNat.auth_own_agree $$ H1 H2 with %⟨Hdq, Heq⟩
  ipureintro
  simp only [MaxNat.eq_toNat] at Heq
  exact ⟨Hdq, by omega⟩

theorem auth_own_exclusive (γ : GName) (n1 n2 : Int) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MZ n1) -∗ (γ ↪●MZ n2) -∗ False := by
  iintro H1 H2
  icases auth_own_agree $$ H1 H2 with %⟨Hdq, -⟩
  ipureintro
  exact DFrac.own_whole_exclusive.exclusive0_l _ Hdq.validN

theorem auth_lb_own_valid (γ : GName) (dq : DFrac) (n m : Int) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MZ{dq} n) -∗ (γ ↪◯MZ m) -∗ ⌜✓ dq ∧ m ≤ n⌝ := by
  unfold auth_own lb_own
  iintro ⟨%Hn, Hauth⟩ ⟨%Hm, Hlb⟩
  icases MonoNat.auth_lb_own_valid $$ Hauth Hlb with %⟨Hdq, Hle⟩
  ipureintro
  simp only [MaxNat.le_toNat] at Hle
  exact ⟨Hdq, by omega⟩

theorem lb_own_get (γ : GName) (dq : DFrac) (n : Int) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MZ{dq} n) -∗ (γ ↪◯MZ n) := by
  unfold auth_own lb_own
  iintro ⟨$, H⟩
  iapply MonoNat.lb_own_get $$ H

theorem lb_own_le (γ : GName) (n n' : Int) (h : n' ≤ n) (h0 : 0 ≤ n') :
    ⊢@{IProp I (GRes G) F} (γ ↪◯MZ n) -∗ (γ ↪◯MZ n') := by
  unfold lb_own
  iintro ⟨-, H⟩
  iframe %h0
  iapply MonoNat.lb_own_le (h := by simp only [MaxNat.le_toNat]; omega) $$ H

theorem lb_own_0 (γ : GName) : ⊢@{IProp I (GRes G) F} |==> (γ ↪◯MZ 0) := by
  unfold lb_own
  simp only [Int.toNat_zero]
  imod MonoNat.lb_own_0 with H
  imodintro
  iframe H
  ipureintro
  omega

theorem own_alloc (n : Int) (h : 0 ≤ n) :
    ⊢@{IProp I (GRes G) F} |==> (∃ γ, (γ ↪●MZ n) ∗ (γ ↪◯MZ n)) := by
  unfold auth_own lb_own
  imod (MonoNat.own_alloc (MaxNat.ofNat n.toNat)) with ⟨%γ, H1, H2⟩
  imodintro
  iexists γ
  iframe %h H1 H2

theorem own_update (γ : GName) (n n' : Int) (h : n ≤ n') :
    ⊢@{IProp I (GRes G) F} (γ ↪●MZ n) ==∗ (γ ↪●MZ n') ∗ (γ ↪◯MZ n') := by
  iintro H
  ihave >Hauth : |==> (γ ↪●MZ n') $$ [H]
  · unfold auth_own
    icases H with ⟨%Hn, H⟩
    imod MonoNat.own_update (n' := MaxNat.ofNat n'.toNat)
      (h := by simp only [MaxNat.le_toNat]; omega) $$ H with ⟨H, -⟩
    imodintro
    iframe H
    ipureintro
    omega
  · imodintro
    ihave #$ := lb_own_get $$ Hauth
    iframe

theorem own_persist (γ : GName) (dq : DFrac) (a : Int) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MZ{dq} a) ==∗ (γ ↪●MZ□ a) := by
  unfold auth_own
  iintro ⟨$, H⟩
  iapply MonoNat.own_persist $$ H

theorem own_unpersist (γ : GName) (a : Int) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MZ□ a) ==∗ (∃ q, γ ↪●MZ{DFrac.own q} a) := by
  unfold auth_own
  iintro ⟨%Ha, H⟩
  imod MonoNat.own_unpersist $$ H with ⟨%q, H⟩
  imodintro
  iexists q
  iframe %Ha H

/-- The authority has the least rank. -/
instance HasRank.auth_own (γ : GName) (dq : DFrac) (n : Int) :
    HasRank (MonoZ.auth_own γ dq n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoZ.auth_own; infer_instance

/-- A lower bound has the least rank. -/
instance HasRank.lb_own (γ : GName) (n : Int) :
    HasRank (MonoZ.lb_own γ n : IProp I (GRes G) F) Rank.zero := by
  unfold MonoZ.lb_own; infer_instance

end MonoZ

end Lantana

end
