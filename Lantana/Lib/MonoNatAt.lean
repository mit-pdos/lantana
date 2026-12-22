/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Functions
public import Iris.Algebra.Lib.MonoNat
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import Lantana.Lib.MonoNat

/-! # Monotone natural numbers at a component

The monotone numbers of `Lantana/Lib/MonoNat.lean` with no name: the number is a component `c` of
the base, given explicitly. `monoNatAuthAt c dq n` owns a fraction `dq` of a number that only
grows, and `monoNatLbAt c n` is a persistent lower bound of it. A development fixes such a number
once, in its base, where a named one is allocated under a fresh name; so the laws are those of the
named numbers but allocation, which the initial element of the base replaces. A family of numbers
`ι → MonoNat` is a cell too: its entry `i` is a component of it (`entryComponent i`), so a number
of the family has these laws at `d.comp (entryComponent i)`. They have the rank zero, so an
invariant of any rank stores them.

## Main statements
`entryComponent`, `monoNatAt_auth_lb_valid`, `monoNatAt_lb_get`, `monoNatAt_update` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

/-! ## The entries of a family -/

section Entry
universe u w
variable {ι : Type u} [DecidableEq ι] {A : Type w} [UCMRA A]

/-- The entry `i` of a family of elements is a component of it: its injection is the family that
is `a` at `i` and the unit elsewhere (`discreteFunSingleton`). -/
@[instance_reducible] def entryComponent (i : ι) : Component A (ι → A) where
  inj a := discreteFunSingleton (β := fun _ => A) i a
  inj_op a b := (discreteFunSingleton_op_eq (β := fun _ => A) a b).symm
  inj_unit := discreteFunSingleton_unit_eq i
  valid_inj_iff := discreteFunSingleton_valid_iff _
  ord_of_inj_ord h := by
    have h' := DiscreteFun.ord_apply h i
    rwa [discreteFunSingleton_self, discreteFunSingleton_self] at h'
  inj_updateV h := fun z hz => by
    obtain ⟨b, hP, hb⟩ := h (z i) (by simpa only [DiscreteFun.op_apply,
      discreteFunSingleton_self] using hz i)
    refine ⟨discreteFunSingleton i b, ⟨b, rfl, hP⟩, fun j => ?_⟩
    by_cases hj : i = j
    · subst hj
      simpa only [DiscreteFun.op_apply, discreteFunSingleton_self] using hb
    · simpa only [DiscreteFun.op_apply, discreteFunSingleton_of_ne _ hj] using hz j
  coreId_inj _ _ := inferInstance

end Entry

/-! ## Numbers at a component -/

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The authority over the number at the component `c`: a fraction `dq` of it, at the value `n`.
-/
def monoNatAuthAt (c : Component MonoNat B) (dq : DFrac) (n : Nat) : iProp B GF :=
  ownOf (Component.base.comp c) (MonoNat.auth dq (MaxNat.ofNat n))

/-- A lower bound `n` of the number at the component `c`. -/
def monoNatLbAt (c : Component MonoNat B) (n : Nat) : iProp B GF :=
  ownOf (Component.base.comp c) (MonoNat.lb (MaxNat.ofNat n))

variable {c : Component MonoNat B} {dq dq₁ dq₂ : DFrac} {n n' n₁ n₂ m : Nat}

instance HasRank.monoNatAuthAt (c : Component MonoNat B) (dq : DFrac) (n : Nat) :
    HasRank (monoNatAuthAt c dq n : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

instance HasRank.monoNatLbAt (c : Component MonoNat B) (n : Nat) :
    HasRank (monoNatLbAt c n : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- `monoNatAuth_persistent` at a component. -/
instance monoNatAuthAt_persistent : Persistent (monoNatAuthAt c .discard n : iProp B GF) := by
  unfold monoNatAuthAt; infer_instance

/-- `monoNatLb_persistent` at a component. -/
instance monoNatLbAt_persistent : Persistent (monoNatLbAt c n : iProp B GF) := by
  unfold monoNatLbAt; infer_instance

/-! ### Fractions -/

/-- `monoNat_auth_op` at a component. -/
theorem monoNatAt_auth_op :
    monoNatAuthAt c (dq₁ • dq₂) n ⊣⊢
      (monoNatAuthAt c dq₁ n ∗ monoNatAuthAt c dq₂ n : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownOf (Component.base.comp c))
    (MonoNat.auth_dfrac_op ..))).trans ownOf_op

/-- `monoNatAuth_fractional` at a component. -/
instance monoNatAuthAt_fractional (c : Component MonoNat B) (n : Nat) :
    Fractional (fun q : Qp => (monoNatAuthAt c (.own q) n : iProp B GF)) where
  fractional p q := monoNatAt_auth_op (dq₁ := .own p) (dq₂ := .own q)

/-- `asFractional_monoNatAuth` at a component. -/
instance asFractional_monoNatAuthAt {ioΦ ioq : InOut} (c : Component MonoNat B) (n : Nat)
    (q : Qp) :
    AsFractional (monoNatAuthAt c (.own q) n : iProp B GF) ioΦ
      (fun q => monoNatAuthAt c (.own q) n) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := monoNatAuthAt_fractional c n

/-! ### Rules -/

/-- `monoNat_auth_agree` at a component. -/
theorem monoNatAt_auth_agree :
    monoNatAuthAt c dq₁ n₁ ∗ monoNatAuthAt c dq₂ n₂ ⊢
      (⌜✓ (dq₁ • dq₂) ∧ n₁ = n₂⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hq, hn⟩ := (MonoNat.auth_dfrac_op_valid ..).mp h
    ⟨hq, congrArg MaxNat.toNat hn⟩

/-- `monoNat_auth_exclusive` at a component. -/
theorem monoNatAt_auth_exclusive :
    monoNatAuthAt c (.own 1) n₁ ∗ monoNatAuthAt c (.own 1) n₂ ⊢ (False : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_elim' fun h =>
    ((MonoNat.auth_op_valid ..).mp h).elim

/-- `monoNat_auth_lb_valid` at a component. -/
theorem monoNatAt_auth_lb_valid :
    monoNatAuthAt c dq n ∗ monoNatLbAt c m ⊢ (⌜✓ dq ∧ m ≤ n⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    (MonoNat.both_dfrac_valid ..).mp h

/-- `icombine` on the authority and a lower bound gives that the bound is below the number. -/
instance combineSepGives_monoNatAuthAt_monoNatLbAt :
    CombineSepGives (monoNatAuthAt c dq n : iProp B GF) (monoNatLbAt c m)
      iprop(⌜✓ dq ∧ m ≤ n⌝) where
  combine_sep_gives := monoNatAt_auth_lb_valid.trans persistently_pure.2

/-- `icombine` on a lower bound and the authority. -/
instance combineSepGives_monoNatLbAt_monoNatAuthAt :
    CombineSepGives (monoNatLbAt c m : iProp B GF) (monoNatAuthAt c dq n)
      iprop(⌜✓ dq ∧ m ≤ n⌝) where
  combine_sep_gives := sep_comm.1.trans <| monoNatAt_auth_lb_valid.trans persistently_pure.2

/-- `monoNat_lb_get` at a component. -/
theorem monoNatAt_lb_get : monoNatAuthAt c dq n ⊢ (monoNatLbAt c n : iProp B GF) :=
  ownOf_mono (MonoNat.ord ..)

/-- `monoNat_lb_le` at a component. -/
theorem monoNatAt_lb_le (h : m ≤ n) : monoNatLbAt c n ⊢ (monoNatLbAt c m : iProp B GF) :=
  ownOf_mono (MonoNat.lb_mono_ord (MaxNat.ofNat m) (MaxNat.ofNat n) h)

/-- `monoNat_lb_zero` at a component, with no update: the lower bound zero is the unit. -/
theorem monoNatAt_lb_zero : ⊢ (monoNatLbAt c 0 : iProp B GF) :=
  ownOf_unit (A := MonoNat).2

/-- `monoNat_update` at a component. -/
theorem monoNatAt_update (h : n ≤ n') :
    monoNatAuthAt c (.own 1) n ⊢
      (|==> (monoNatAuthAt c (.own 1) n' ∗ monoNatLbAt c n') : iProp B GF) :=
  (ownOf_update (MonoNat.update (MaxNat.ofNat n') h)).trans <| bupd_mono <|
    (and_intro .rfl monoNatAt_lb_get).trans persistent_and_sep_mp

/-- `monoNat_persist` at a component. -/
theorem monoNatAt_persist :
    monoNatAuthAt c dq n ⊢ (|==> monoNatAuthAt c .discard n : iProp B GF) :=
  ownOf_update (MonoNat.auth_persist _ _)

/-- `monoNat_unpersist` at a component. -/
theorem monoNatAt_unpersist :
    monoNatAuthAt c .discard n ⊢ (|==> ∃ q, monoNatAuthAt c (.own q) n : iProp B GF) :=
  (ownOf_updateP (MonoNat.auth_unpersist _)).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => monoNatAuthAt c (.own q) n) q

end Lantana

end
