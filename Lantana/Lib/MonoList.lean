/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Lib.MonoList
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import Lantana.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Append-only lists

Iris-Lean's append-only lists (`Iris.BI.Lib.MonoList`) in the base, in the form of the package's
`NoStepIndex.Lib.MonoNat`: the authority `γ ↪●ML{dq} l` owns a fraction `dq` of a list that only
grows, `γ ↪◯ML l` is a persistent prefix of it, and `γ ↪◯ML[i] a` a persistent entry. The base has
them when `Component (GenMap (MonoList (DiscreteO α))) B` (in place of Iris-Lean's `MonoListG`).
The entries are of any universe: the temporal registry lists entries in `Type 2`. They have the
rank zero, so an invariant of any rank stores them.

## Main statements
`monoList_alloc`, `monoList_auth_lb_valid`, `monoList_auth_idx_lookup`, `monoList_idx_agree`,
`monoList_lb_get`, `monoList_auth_update` -/

@[expose] public noncomputable section

universe u

/-! ## Lists of discrete elements -/

theorem List.map_discreteO_mk_inj {α : Type u} :
    ∀ {l₁ l₂ : List α}, l₁.map Iris.DiscreteO.mk = l₂.map Iris.DiscreteO.mk → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [Iris.DiscreteO.eqv_inj h.1, List.map_discreteO_mk_inj h.2]

theorem List.IsPrefix.of_map_discreteO_mk {α : Type u} {l₁ l₂ : List α}
    (h : l₁.map Iris.DiscreteO.mk <+: l₂.map Iris.DiscreteO.mk) : l₁ <+: l₂ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b, rfl, ha, _⟩ := List.map_eq_append_iff.mp ht.symm
  exact ⟨b, by rw [List.map_discreteO_mk_inj ha]⟩

theorem List.IsPrefix.getElem?_eq_some {α : Type u} {l₁ l₂ : List α} {i : Nat} {a : α}
    (h : l₁ <+: l₂) (hi : l₁[i]? = some a) : l₂[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  grind

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {α : Type u}
  [Component (GenMap (MonoList (DiscreteO α))) B]

/-- The authority over the list named `γ`: a fraction `dq` of it, at the value `l` (Iris-Lean's
`MonoList.auth_own`). -/
def monoListAuth (γ : GName) (dq : DFrac) (l : List α) : iProp B GF :=
  ownBaseNamed γ (MonoList.auth dq (l.map DiscreteO.mk))

/-- A prefix `l` of the list named `γ` (Iris-Lean's `MonoList.lb_own`). -/
def monoListLb (γ : GName) (l : List α) : iProp B GF :=
  ownBaseNamed γ (MonoList.lb (l.map DiscreteO.mk))

@[inherit_doc monoListAuth] notation γ " ↪●ML{" dq "} " l => monoListAuth γ dq l
@[inherit_doc monoListAuth] notation γ " ↪●ML " l => monoListAuth γ (DFrac.own 1) l
@[inherit_doc monoListAuth] notation γ " ↪●ML□ " l => monoListAuth γ DFrac.discard l
@[inherit_doc monoListLb] notation γ " ↪◯ML " l => monoListLb γ l

/-- The entry `i` of the list named `γ` is `a` (Iris-Lean's `MonoList.idx_own`). -/
def monoListIdx (γ : GName) (i : Nat) (a : α) : iProp B GF :=
  iprop(∃ l, ⌜l[i]? = some a⌝ ∗ monoListLb γ l)

@[inherit_doc monoListIdx] notation γ " ↪◯ML[" i "] " a => monoListIdx γ i a

variable {γ : GName} {dq dq₁ dq₂ : DFrac} {l l' l₁ l₂ : List α} {i : Nat} {a a₁ a₂ : α}

instance HasRank.monoListAuth (γ : GName) (dq : DFrac) (l : List α) :
    HasRank (monoListAuth γ dq l : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

instance HasRank.monoListLb (γ : GName) (l : List α) :
    HasRank (monoListLb γ l : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

instance HasRank.monoListIdx (γ : GName) (i : Nat) (a : α) :
    HasRank (monoListIdx γ i a : iProp B GF) Rank.zero := by
  unfold Lantana.monoListIdx; infer_instance

/-- Iris-Lean's instance `@[rocq_alias mono_list_auth_own_persistent]`. -/
instance monoListAuth_persistent : Persistent (γ ↪●ML□ l : iProp B GF) := by
  unfold monoListAuth; infer_instance

/-- Iris-Lean's instance `@[rocq_alias mono_list_lb_own_persistent]`. -/
instance monoListLb_persistent : Persistent (γ ↪◯ML l : iProp B GF) := by
  unfold monoListLb; infer_instance

/-- Iris-Lean's instance `@[rocq_alias mono_list_idx_own_persistent]`. -/
instance monoListIdx_persistent : Persistent (γ ↪◯ML[i] a : iProp B GF) := by
  unfold monoListIdx; infer_instance

/-! ## Fractions -/

theorem monoList_auth_op :
    (γ ↪●ML{dq₁ • dq₂} l) ⊣⊢ ((γ ↪●ML{dq₁} l) ∗ (γ ↪●ML{dq₂} l) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ) (MonoList.auth_dfrac_op ..))).trans
    ownNamed_op

/-- Iris-Lean's instance `@[rocq_alias mono_list_auth_own_fractional]`. -/
instance monoListAuth_fractional (γ : GName) (l : List α) :
    Fractional (fun q : Qp => (γ ↪●ML{.own q} l : iProp B GF)) where
  fractional p q := monoList_auth_op (dq₁ := .own p) (dq₂ := .own q)

/-- Iris-Lean's instance `@[rocq_alias mono_list_auth_own_as_fractional]`. -/
instance asFractional_monoListAuth {ioΦ ioq : InOut} (γ : GName) (l : List α) (q : Qp) :
    AsFractional (γ ↪●ML{.own q} l : iProp B GF) ioΦ (fun q => γ ↪●ML{.own q} l) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := monoListAuth_fractional γ l

/-! ## Agreement -/

/-- Iris-Lean's `MonoList.auth_own_agree`. -/
theorem monoList_auth_agree :
    (γ ↪●ML{dq₁} l₁) ∗ (γ ↪●ML{dq₂} l₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ l₁ = l₂⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    let ⟨hdq, hl⟩ := (MonoList.auth_dfrac_op_valid ..).mp h
    ⟨hdq, List.map_discreteO_mk_inj hl⟩

/-- Iris-Lean's `MonoList.auth_own_exclusive`. -/
theorem monoList_auth_exclusive : (γ ↪●ML l₁) ∗ (γ ↪●ML l₂) ⊢ (False : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_elim' fun h =>
    ((MonoList.auth_op_valid ..).mp h).elim

/-- Iris-Lean's `MonoList.auth_lb_own_valid`. -/
theorem monoList_auth_lb_valid :
    (γ ↪●ML{dq} l₁) ∗ (γ ↪◯ML l₂) ⊢ (⌜✓ dq ∧ l₂ <+: l₁⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    let ⟨hdq, hpre⟩ := (MonoList.both_dfrac_valid ..).mp h
    ⟨hdq, hpre.of_map_discreteO_mk⟩

/-- Iris-Lean's `MonoList.lb_own_valid`. -/
theorem monoList_lb_valid :
    (γ ↪◯ML l₁) ∗ (γ ↪◯ML l₂) ⊢ (⌜l₁ <+: l₂ ∨ l₂ <+: l₁⌝ : iProp B GF) :=
  ownNamed_valid_op.trans <| pure_mono fun h =>
    ((MonoList.lb_op_valid ..).mp h).imp List.IsPrefix.of_map_discreteO_mk
      List.IsPrefix.of_map_discreteO_mk

/-- Iris-Lean's `MonoList.idx_agree`. -/
theorem monoList_idx_agree : (γ ↪◯ML[i] a₁) ∗ (γ ↪◯ML[i] a₂) ⊢ (⌜a₁ = a₂⌝ : iProp B GF) := by
  unfold monoListIdx
  iintro ⟨⟨%l₁, %hl₁, H1⟩, ⟨%l₂, %hl₂, H2⟩⟩
  icases monoList_lb_valid $$ [$H1 $H2] with %hpre
  ipureintro
  grind [List.IsPrefix.getElem?_eq_some]

/-- Iris-Lean's `MonoList.auth_idx_lookup`. -/
theorem monoList_auth_idx_lookup :
    (γ ↪●ML{dq} l) ∗ (γ ↪◯ML[i] a) ⊢ (⌜l[i]? = some a⌝ : iProp B GF) := by
  unfold monoListIdx
  iintro ⟨H1, ⟨%l₁, %hl₁, H2⟩⟩
  icases monoList_auth_lb_valid $$ [$H1 $H2] with %hpre
  ipureintro
  exact hpre.2.getElem?_eq_some hl₁

/-! ## Snapshots -/

/-- Iris-Lean's `MonoList.lb_own_get`. -/
theorem monoList_lb_get : (γ ↪●ML{dq} l) ⊢ (γ ↪◯ML l : iProp B GF) :=
  ownNamed_mono (MonoList.ord ..)

/-- Iris-Lean's `MonoList.lb_own_le`. -/
theorem monoList_lb_le (h : l' <+: l) : (γ ↪◯ML l) ⊢ (γ ↪◯ML l' : iProp B GF) :=
  ownNamed_mono (MonoList.lb_mono_ord (h.map _))

/-- Iris-Lean's `MonoList.lb_own_nil`. -/
theorem monoList_lb_nil (γ : GName) : ⊢ (|==> γ ↪◯ML ([] : List α) : iProp B GF) :=
  ownNamed_unit (ε := MonoList.lb ([] : List (DiscreteO α)))

/-- Iris-Lean's `MonoList.idx_own_get`. -/
theorem monoList_idx_get (i : Nat) (h : l[i]? = some a) :
    (γ ↪◯ML l) ⊢ (γ ↪◯ML[i] a : iProp B GF) := by
  unfold monoListIdx
  iintro H
  iexists l
  iframe H %h

/-! ## Allocation and updates -/

/-- Iris-Lean's `MonoList.own_alloc`. -/
theorem monoList_alloc (l : List α) : ⊢ (|==> ∃ γ, (γ ↪●ML l) ∗ (γ ↪◯ML l) : iProp B GF) :=
  (ownBaseNamed_alloc ((MonoList.both_valid ..).mpr List.prefix_rfl)).trans <|
    bupd_mono <| exists_mono fun _ => ownNamed_op.1

/-- Iris-Lean's `MonoList.auth_own_update`. -/
theorem monoList_auth_update (l' : List α) (h : l <+: l') :
    (γ ↪●ML l) ⊢ (iprop(|==> ((γ ↪●ML l') ∗ (γ ↪◯ML l'))) : iProp B GF) :=
  (ownNamed_update (MonoList.update _ (h.map _))).trans <| bupd_mono <|
    (and_intro .rfl monoList_lb_get).trans persistent_and_sep_mp

/-- Iris-Lean's `MonoList.auth_own_update_app`. -/
theorem monoList_auth_update_app (l' : List α) :
    (γ ↪●ML l) ⊢ (iprop(|==> ((γ ↪●ML (l ++ l')) ∗ (γ ↪◯ML (l ++ l')))) : iProp B GF) :=
  monoList_auth_update (l ++ l') (List.prefix_append ..)

/-- Iris-Lean's `MonoList.auth_own_persist`. -/
theorem monoList_auth_persist : (γ ↪●ML{dq} l) ⊢ (|==> γ ↪●ML□ l : iProp B GF) :=
  ownNamed_update (MonoList.auth_persist _ _)

/-- Iris-Lean's `MonoList.auth_own_unpersist`. -/
theorem monoList_auth_unpersist :
    (γ ↪●ML□ l) ⊢ (|==> ∃ q, γ ↪●ML{.own q} l : iProp B GF) :=
  (ownNamed_updateP (MonoList.auth_unpersist _)).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => γ ↪●ML{.own q} l) q

end Lantana

end
