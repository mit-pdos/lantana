/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Lib.MonoList
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import Lantana.Lib.MonoList

/-! # Append-only lists at a component

The append-only lists of `Lantana/Lib/MonoList.lean` with no name: the list is a component `c` of
the base, given explicitly. `monoListAuthAt c dq l` owns a fraction `dq` of the list, which only
grows, `monoListLbAt c l` is a persistent prefix of it, and `monoListIdxAt c i a` a persistent
entry. A development fixes such a list once, in its base, where a named one is allocated under a
fresh name; so the laws are those of the named lists but allocation, which the initial element
of the base replaces (`monoListAt_init_valid`). The entries are of any universe. They have the
rank zero, so an invariant of any rank stores them.

## Main statements
`monoListAt_auth_lb_valid`, `monoListAt_auth_idx_lookup`, `monoListAt_idx_agree`,
`monoListAt_lb_get`, `monoListAt_auth_update`, `monoListAt_auth_update_app` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

universe u

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {α : Type u}

/-- The authority over the list at the component `c`: a fraction `dq` of it, at the value `l`. -/
def monoListAuthAt (c : Component (MonoList (DiscreteO α)) B) (dq : DFrac) (l : List α) :
    iProp B GF :=
  ownOf (Component.base.comp c) (MonoList.auth dq (l.map DiscreteO.mk))

/-- A prefix `l` of the list at the component `c`. -/
def monoListLbAt (c : Component (MonoList (DiscreteO α)) B) (l : List α) : iProp B GF :=
  ownOf (Component.base.comp c) (MonoList.lb (l.map DiscreteO.mk))

/-- The entry `i` of the list at the component `c` is `a`. -/
def monoListIdxAt (c : Component (MonoList (DiscreteO α)) B) (i : Nat) (a : α) : iProp B GF :=
  iprop(∃ l, ⌜l[i]? = some a⌝ ∗ monoListLbAt c l)

variable {c : Component (MonoList (DiscreteO α)) B} {dq dq₁ dq₂ : DFrac} {l l' l₁ l₂ : List α}
  {i : Nat} {a a₁ a₂ : α}

instance HasRank.monoListAuthAt (c : Component (MonoList (DiscreteO α)) B) (dq : DFrac)
    (l : List α) : HasRank (monoListAuthAt c dq l : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

instance HasRank.monoListLbAt (c : Component (MonoList (DiscreteO α)) B) (l : List α) :
    HasRank (monoListLbAt c l : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

instance HasRank.monoListIdxAt (c : Component (MonoList (DiscreteO α)) B) (i : Nat) (a : α) :
    HasRank (monoListIdxAt c i a : iProp B GF) Rank.zero := by
  unfold Lantana.monoListIdxAt; infer_instance

/-- `monoListAuth_persistent` at a component. -/
instance monoListAuthAt_persistent :
    Persistent (monoListAuthAt c .discard l : iProp B GF) := by
  unfold monoListAuthAt; infer_instance

/-- `monoListLb_persistent` at a component. -/
instance monoListLbAt_persistent : Persistent (monoListLbAt c l : iProp B GF) := by
  unfold monoListLbAt; infer_instance

/-- `monoListIdx_persistent` at a component. -/
instance monoListIdxAt_persistent : Persistent (monoListIdxAt c i a : iProp B GF) := by
  unfold monoListIdxAt; infer_instance

/-! ## Fractions -/

/-- `monoList_auth_op` at a component. -/
theorem monoListAt_auth_op :
    monoListAuthAt c (dq₁ • dq₂) l ⊣⊢
      (monoListAuthAt c dq₁ l ∗ monoListAuthAt c dq₂ l : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownOf (Component.base.comp c))
    (MonoList.auth_dfrac_op ..))).trans ownOf_op

/-- `monoListAuth_fractional` at a component. -/
instance monoListAuthAt_fractional (c : Component (MonoList (DiscreteO α)) B) (l : List α) :
    Fractional (fun q : Qp => (monoListAuthAt c (.own q) l : iProp B GF)) where
  fractional p q := monoListAt_auth_op (dq₁ := .own p) (dq₂ := .own q)

/-- `asFractional_monoListAuth` at a component. -/
instance asFractional_monoListAuthAt {ioΦ ioq : InOut}
    (c : Component (MonoList (DiscreteO α)) B) (l : List α) (q : Qp) :
    AsFractional (monoListAuthAt c (.own q) l : iProp B GF) ioΦ
      (fun q => monoListAuthAt c (.own q) l) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := monoListAuthAt_fractional c l

/-! ## Agreement -/

/-- `monoList_auth_agree` at a component. -/
theorem monoListAt_auth_agree :
    monoListAuthAt c dq₁ l₁ ∗ monoListAuthAt c dq₂ l₂ ⊢
      (⌜✓ (dq₁ • dq₂) ∧ l₁ = l₂⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hdq, hl⟩ := (MonoList.auth_dfrac_op_valid ..).mp h
    ⟨hdq, List.map_discreteO_mk_inj hl⟩

/-- `monoList_auth_exclusive` at a component. -/
theorem monoListAt_auth_exclusive :
    monoListAuthAt c (.own 1) l₁ ∗ monoListAuthAt c (.own 1) l₂ ⊢ (False : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_elim' fun h =>
    ((MonoList.auth_op_valid ..).mp h).elim

/-- `monoList_auth_lb_valid` at a component. -/
theorem monoListAt_auth_lb_valid :
    monoListAuthAt c dq l₁ ∗ monoListLbAt c l₂ ⊢ (⌜✓ dq ∧ l₂ <+: l₁⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hdq, hpre⟩ := (MonoList.both_dfrac_valid ..).mp h
    ⟨hdq, hpre.of_map_discreteO_mk⟩

/-- `monoList_lb_valid` at a component. -/
theorem monoListAt_lb_valid :
    monoListLbAt c l₁ ∗ monoListLbAt c l₂ ⊢ (⌜l₁ <+: l₂ ∨ l₂ <+: l₁⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    ((MonoList.lb_op_valid ..).mp h).imp List.IsPrefix.of_map_discreteO_mk
      List.IsPrefix.of_map_discreteO_mk

/-- `monoList_idx_agree` at a component. -/
theorem monoListAt_idx_agree :
    monoListIdxAt c i a₁ ∗ monoListIdxAt c i a₂ ⊢ (⌜a₁ = a₂⌝ : iProp B GF) := by
  unfold monoListIdxAt
  iintro ⟨⟨%l₁, %hl₁, H1⟩, ⟨%l₂, %hl₂, H2⟩⟩
  icases monoListAt_lb_valid $$ [$H1 $H2] with %hpre
  ipureintro
  grind [List.IsPrefix.getElem?_eq_some]

/-- `monoList_auth_idx_lookup` at a component. -/
theorem monoListAt_auth_idx_lookup :
    monoListAuthAt c dq l ∗ monoListIdxAt c i a ⊢ (⌜l[i]? = some a⌝ : iProp B GF) := by
  unfold monoListIdxAt
  iintro ⟨H1, ⟨%l₁, %hl₁, H2⟩⟩
  icases monoListAt_auth_lb_valid $$ [$H1 $H2] with %hpre
  ipureintro
  exact hpre.2.getElem?_eq_some hl₁

/-! ## Snapshots -/

/-- `monoList_lb_get` at a component. -/
theorem monoListAt_lb_get : monoListAuthAt c dq l ⊢ (monoListLbAt c l : iProp B GF) :=
  ownOf_mono (MonoList.ord ..)

/-- `monoList_lb_le` at a component. -/
theorem monoListAt_lb_le (h : l' <+: l) : monoListLbAt c l ⊢ (monoListLbAt c l' : iProp B GF) :=
  ownOf_mono (MonoList.lb_mono_ord (h.map _))

/-- `monoList_lb_nil` at a component, with no update: the empty prefix is the unit. -/
theorem monoListAt_lb_nil : ⊢ (monoListLbAt c ([] : List α) : iProp B GF) := by
  unfold monoListLbAt
  rw [List.map_nil, MonoList.lb_nil]
  exact ownOf_unit.2

/-- `monoList_idx_get` at a component. -/
theorem monoListAt_idx_get (i : Nat) (h : l[i]? = some a) :
    monoListLbAt c l ⊢ (monoListIdxAt c i a : iProp B GF) := by
  unfold monoListIdxAt
  iintro H
  iexists l
  iframe H %h

/-! ## Updates -/

/-- `monoList_auth_update` at a component. -/
theorem monoListAt_auth_update (l' : List α) (h : l <+: l') :
    monoListAuthAt c (.own 1) l ⊢
      (|==> (monoListAuthAt c (.own 1) l' ∗ monoListLbAt c l') : iProp B GF) :=
  (ownOf_update (MonoList.update _ (h.map _))).trans <| bupd_mono <|
    (and_intro .rfl monoListAt_lb_get).trans persistent_and_sep_mp

/-- `monoList_auth_update_app` at a component. -/
theorem monoListAt_auth_update_app (l' : List α) :
    monoListAuthAt c (.own 1) l ⊢
      (|==> (monoListAuthAt c (.own 1) (l ++ l') ∗ monoListLbAt c (l ++ l')) : iProp B GF) :=
  monoListAt_auth_update (l ++ l') (List.prefix_append ..)

/-- `monoList_auth_persist` at a component. -/
theorem monoListAt_auth_persist :
    monoListAuthAt c dq l ⊢ (|==> monoListAuthAt c .discard l : iProp B GF) :=
  ownOf_update (MonoList.auth_persist _ _)

/-- `monoList_auth_unpersist` at a component. -/
theorem monoListAt_auth_unpersist :
    monoListAuthAt c .discard l ⊢ (|==> ∃ q, monoListAuthAt c (.own q) l : iProp B GF) :=
  (ownOf_updateP (MonoList.auth_unpersist _)).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => monoListAuthAt c (.own q) l) q

/-! ## The initial element -/

/-- The whole authority of a list, an initial element of a list at a component. -/
theorem monoListAt_init_valid (l : List α) : ✓ MonoList.auth (.own 1) (l.map DiscreteO.mk) :=
  MonoList.auth_valid _

end Lantana

end
