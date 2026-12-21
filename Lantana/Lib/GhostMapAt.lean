/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.HeapView
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import Lantana.Lib.GhostMap

/-! # Ghost maps at a component

The ghost maps of `Lantana/Lib/GhostMap.lean` with no name: the ghost map is a component `c` of
the base, given explicitly, as the heap of `Lantana/Lib/Heap/Heap.lean` is a component found by
instance search. `ghostMapAuthAt c dq m` owns the fraction `dq` of its authority, which is the
finite map `m`, and `ghostMapElemAt c dq k v` the fraction `dq` of the key `k`, whose value is `v`.
A development fixes such a map once, in its base, where a named one is allocated under a fresh
name; so the laws are those of the named maps but allocation, which the initial element of the
base replaces (the whole authority of the empty map, `ghostMapInit`). Two components of
one algebra are two maps. They have the rank zero, so an invariant of any rank stores them.

## Main statements
`ghostMapAt_lookup`, `ghostMapAt_insert`, `ghostMapAt_insert_persist`, `ghostMapAt_delete`,
`ghostMapAt_update`, `ghostMapAt_insert_big`, `ghostMapElemAt_agree`, `ghostMapAuthAt_agree`,
`ghostMapElemAt_combine_halves` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Algebra ORA NoStepIndex
open scoped Iris.Std.PartialMap

universe w

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {K : Type}
  {V : Type w} {H : Type w → Type w} [LawfulFiniteMap H K]

/-- The fraction `dq` of the authority of the ghost map at the component `c`, which is `m`. -/
def ghostMapAuthAt (c : Component (GhostMapR K V H) B) (dq : DFrac) (m : H V) : iProp B GF :=
  ownOf (Component.base.comp c)
    (HeapView.Auth dq (Std.PartialMap.map (fun v => toAgree ⟨v⟩) m) : GhostMapR K V H)

/-- The fraction `dq` of the key `k` of the ghost map at the component `c`, whose value is `v`. -/
def ghostMapElemAt (c : Component (GhostMapR K V H) B) (dq : DFrac) (k : K) (v : V) :
    iProp B GF :=
  ownOf (Component.base.comp c) (HeapView.Frag k dq (toAgree ⟨v⟩) : GhostMapR K V H)

variable {c : Component (GhostMapR K V H) B} {dq dq₁ dq₂ : DFrac} {q q₁ q₂ : Qp}
  {m m₁ m₂ : H V} {k k₁ k₂ : K} {v v₁ v₂ : V}

/-! ## The elements -/

instance HasRank.ghostMapElemAt (c : Component (GhostMapR K V H) B) (dq : DFrac) (k : K)
    (v : V) : HasRank (ghostMapElemAt c dq k v : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- `ghostMapElem_persistent` at a component. -/
instance ghostMapElemAt_persistent :
    Persistent (ghostMapElemAt c .discard k v : iProp B GF) := by
  unfold ghostMapElemAt; infer_instance

/-- `ghostMapElem_op` at a component. -/
theorem ghostMapElemAt_op :
    ghostMapElemAt c (dq₁ • dq₂) k v ⊣⊢
      (ghostMapElemAt c dq₁ k v ∗ ghostMapElemAt c dq₂ k v : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownOf (Component.base.comp c))
    (by rw [← HeapView.frag_op_eqv, Agree.idemp]))).trans ownOf_op

/-- `ghostMapElem_fractional` at a component. -/
instance ghostMapElemAt_fractional (c : Component (GhostMapR K V H) B) (k : K) (v : V) :
    Fractional (fun q : Qp => (ghostMapElemAt c (.own q) k v : iProp B GF)) where
  fractional p q := ghostMapElemAt_op (dq₁ := .own p) (dq₂ := .own q)

/-- `asFractional_ghostMapElem` at a component. -/
instance asFractional_ghostMapElemAt {ioΦ ioq : InOut} (c : Component (GhostMapR K V H) B)
    (k : K) (v : V) (q : Qp) :
    AsFractional (ghostMapElemAt c (.own q) k v : iProp B GF) ioΦ
      (fun q => ghostMapElemAt c (.own q) k v) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghostMapElemAt_fractional c k v

/-- `ghostMapElem_valid` at a component. -/
theorem ghostMapElemAt_valid : ghostMapElemAt c dq k v ⊢ (⌜✓ dq⌝ : iProp B GF) :=
  ownOf_valid.trans <| pure_mono fun h => (HeapView.frag_valid_iff.mp h).1

/-- `ghostMapElem_valid_2` at a component. -/
theorem ghostMapElemAt_valid_2 :
    ghostMapElemAt c dq₁ k v₁ ∗ ghostMapElemAt c dq₂ k v₂ ⊢
      (⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hq, hv⟩ := HeapView.frag_op_valid_iff.mp h
    ⟨hq, congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp hv)⟩

/-- `ghostMapElem_agree` at a component. -/
theorem ghostMapElemAt_agree :
    ghostMapElemAt c dq₁ k v₁ ∗ ghostMapElemAt c dq₂ k v₂ ⊢ (⌜v₁ = v₂⌝ : iProp B GF) :=
  ghostMapElemAt_valid_2.trans <| pure_mono And.right

/-- `ghostMapElem_combine` at a component. -/
theorem ghostMapElemAt_combine :
    ghostMapElemAt c dq₁ k v₁ ∗ ghostMapElemAt c dq₂ k v₂ ⊢
      (ghostMapElemAt c (dq₁ • dq₂) k v₁ ∗ ⌜v₁ = v₂⌝ : iProp B GF) := by
  refine (and_intro ghostMapElemAt_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans
    (sep_mono_left ghostMapElemAt_op.2)

/-- `icombine` on two fractions of one element. -/
instance combineSepGives_ghostMapElemAt :
    CombineSepGives (ghostMapElemAt c dq₁ k v₁ : iProp B GF) (ghostMapElemAt c dq₂ k v₂)
      iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := ghostMapElemAt_valid_2.trans persistently_pure.2

/-- `icombine` on two fractions of one element gives their sum, at the value of the first. -/
instance combineSepAs_ghostMapElemAt :
    CombineSepAs (ghostMapElemAt c dq₁ k v₁ : iProp B GF) (ghostMapElemAt c dq₂ k v₂)
      (ghostMapElemAt c (dq₁ • dq₂) k v₁) where
  combine_sep_as := ghostMapElemAt_combine.trans sep_elim_left

/-- The whole of an element is two halves. -/
theorem ghostMapElemAt_halves :
    ghostMapElemAt c (.own 1) k v ⊢
      (ghostMapElemAt c (.own (1 : Qp).half) k v ∗ ghostMapElemAt c (.own (1 : Qp).half) k v :
        iProp B GF) := by
  have e := (ghostMapElemAt_fractional (GF := GF) c k v).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at e
  exact e.1

/-- Two halves of an element agree, and make the whole. -/
theorem ghostMapElemAt_combine_halves :
    ghostMapElemAt c (.own (1 : Qp).half) k v₁ ∗ ghostMapElemAt c (.own (1 : Qp).half) k v₂ ⊢
      (ghostMapElemAt c (.own 1) k v₁ ∗ ⌜v₁ = v₂⌝ : iProp B GF) := by
  refine (and_intro ghostMapElemAt_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  have e := (ghostMapElemAt_fractional (GF := GF) c k v₁).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at e
  exact (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans (sep_mono_left e.2)

/-- `ghostMapElem_frac_ne` at a component. -/
theorem ghostMapElemAt_frac_ne (h : ¬✓ (dq₁ • dq₂)) :
    ghostMapElemAt c dq₁ k₁ v₁ ∗ ghostMapElemAt c dq₂ k₂ v₂ ⊢ (⌜k₁ ≠ k₂⌝ : iProp B GF) :=
  (BI.imp_intro (pure_elim_right fun e => by
    subst e
    exact ghostMapElemAt_valid_2.trans (pure_elim' fun hv => absurd hv.1 h))).trans pure_imp.2

/-- `ghostMapElem_ne` at a component. -/
theorem ghostMapElemAt_ne :
    ghostMapElemAt c (.own 1) k₁ v₁ ∗ ghostMapElemAt c dq k₂ v₂ ⊢ (⌜k₁ ≠ k₂⌝ : iProp B GF) :=
  ghostMapElemAt_frac_ne fun hv => by
    have := DFrac.valid_own_op hv
    have : (1 : Qp).val = 1 := rfl
    grind

/-- `ghostMapElem_persist` at a component. -/
theorem ghostMapElemAt_persist :
    ghostMapElemAt c dq k v ⊢ (|==> ghostMapElemAt c .discard k v : iProp B GF) :=
  ownOf_update HeapView.update_frag_discard

/-- `ghostMapElem_unpersist` at a component. -/
theorem ghostMapElemAt_unpersist :
    ghostMapElemAt c .discard k v ⊢ (|==> ∃ q, ghostMapElemAt c (.own q) k v : iProp B GF) :=
  (ownOf_updateP HeapView.update_frag_acquire).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => ghostMapElemAt c (.own q) k v) q

/-! ## The authority -/

instance HasRank.ghostMapAuthAt (c : Component (GhostMapR K V H) B) (dq : DFrac) (m : H V) :
    HasRank (ghostMapAuthAt c dq m : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- `ghostMapAuth_persistent` at a component. -/
instance ghostMapAuthAt_persistent : Persistent (ghostMapAuthAt c .discard m : iProp B GF) := by
  unfold ghostMapAuthAt; infer_instance

/-- `ghostMapAuth_op` at a component. -/
theorem ghostMapAuthAt_op :
    ghostMapAuthAt c (dq₁ • dq₂) m ⊣⊢
      (ghostMapAuthAt c dq₁ m ∗ ghostMapAuthAt c dq₂ m : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownOf (Component.base.comp c))
    HeapView.auth_dfrac_op_eqv)).trans ownOf_op

/-- `ghostMapAuth_fractional` at a component. -/
instance ghostMapAuthAt_fractional (c : Component (GhostMapR K V H) B) (m : H V) :
    Fractional (fun q : Qp => (ghostMapAuthAt c (.own q) m : iProp B GF)) where
  fractional p q := ghostMapAuthAt_op (dq₁ := .own p) (dq₂ := .own q)

/-- `asFractional_ghostMapAuth` at a component. -/
instance asFractional_ghostMapAuthAt {ioΦ ioq : InOut} (c : Component (GhostMapR K V H) B)
    (m : H V) (q : Qp) :
    AsFractional (ghostMapAuthAt c (.own q) m : iProp B GF) ioΦ
      (fun q => ghostMapAuthAt c (.own q) m) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghostMapAuthAt_fractional c m

/-- `ghostMapAuth_valid` at a component. -/
theorem ghostMapAuthAt_valid : ghostMapAuthAt c dq m ⊢ (⌜✓ dq⌝ : iProp B GF) :=
  ownOf_valid.trans <| pure_mono HeapView.auth_valid_iff.mp

/-- `ghostMapAuth_valid_2` at a component. -/
theorem ghostMapAuthAt_valid_2 :
    ghostMapAuthAt c dq₁ m₁ ∗ ghostMapAuthAt c dq₂ m₂ ⊢
      (⌜✓ (dq₁ • dq₂) ∧ m₁ = m₂⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hq, hm⟩ := HeapView.auth_op_auth_valid_iff.mp h
    ⟨hq, LawfulPartialMap.equiv_iff_eq.mp fun k =>
      Option.map_injective (fun _ _ e => DiscreteO.eqv_inj (Agree.toAgree_inj e))
        (by simpa only [LawfulPartialMap.get?_map] using congrArg (get? · k) hm)⟩

/-- `ghostMapAuth_agree` at a component. -/
theorem ghostMapAuthAt_agree :
    ghostMapAuthAt c dq₁ m₁ ∗ ghostMapAuthAt c dq₂ m₂ ⊢ (⌜m₁ = m₂⌝ : iProp B GF) :=
  ghostMapAuthAt_valid_2.trans <| pure_mono And.right

/-- `ghostMapAuth_persist` at a component. -/
theorem ghostMapAuthAt_persist :
    ghostMapAuthAt c dq m ⊢ (|==> ghostMapAuthAt c .discard m : iProp B GF) :=
  ownOf_update HeapView.auth_dfrac_discard

/-- `ghostMapAuth_unpersist` at a component. -/
theorem ghostMapAuthAt_unpersist :
    ghostMapAuthAt c .discard m ⊢ (|==> ∃ q, ghostMapAuthAt c (.own q) m : iProp B GF) :=
  (ownOf_updateP HeapView.auth_dfrac_acquire).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => ghostMapAuthAt c (.own q) m) q

/-! ## The authority and the elements -/

/-- `ghostMap_lookup` at a component. -/
theorem ghostMapAt_lookup :
    ghostMapAuthAt c dq m ∗ ghostMapElemAt c dq₂ k v ⊢ (⌜get? m k = some v⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h => by
    obtain ⟨_, -, -, hk, -, hv⟩ := HeapView.auth_op_frag_valid_total_discrete_iff h
    rw [LawfulPartialMap.get?_map] at hk
    cases e : get? m k with
    | none => simp [e] at hk
    | some w =>
      simp only [e, Option.map_some, Option.some.injEq] at hk
      subst hk
      exact congrArg some (congrArg DiscreteO.car (Agree.toAgree_included.mp hv)).symm

/-- `icombine` on the authority and an element. -/
instance combineSepGives_ghostMapAuthAt_ghostMapElemAt :
    CombineSepGives (ghostMapAuthAt c dq m : iProp B GF) (ghostMapElemAt c dq₂ k v)
      iprop(⌜get? m k = some v⌝) where
  combine_sep_gives := ghostMapAt_lookup.trans persistently_pure.2

/-- `icombine` on an element and the authority. -/
instance combineSepGives_ghostMapElemAt_ghostMapAuthAt :
    CombineSepGives (ghostMapElemAt c dq₂ k v : iProp B GF) (ghostMapAuthAt c dq m)
      iprop(⌜get? m k = some v⌝) where
  combine_sep_gives := sep_comm.1.trans <| ghostMapAt_lookup.trans persistently_pure.2

/-- `ghostMap_insert` at a component. -/
theorem ghostMapAt_insert (k : K) (v : V) (h : get? m k = none) :
    ghostMapAuthAt c (.own 1) m ⊢
      (|==> (ghostMapAuthAt c (.own 1) (Std.insert m k v) ∗ ghostMapElemAt c (.own 1) k v) :
        iProp B GF) := by
  have hu := HeapView.update_one_alloc (dq := DFrac.own 1) (k := k) (v1 := toAgree ⟨v⟩)
    (m1 := Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (by rw [LawfulPartialMap.get?_map, h]; rfl) DFrac.valid_own_one Agree.toAgree_valid
  rw [← LawfulPartialMap.map_insert] at hu
  exact (ownOf_update hu).trans (bupd_mono ownOf_op.1)

/-- `ghostMap_insert_persist` at a component. -/
theorem ghostMapAt_insert_persist (k : K) (v : V) (h : get? m k = none) :
    ghostMapAuthAt c (.own 1) m ⊢
      (|==> (ghostMapAuthAt c (.own 1) (Std.insert m k v) ∗ ghostMapElemAt c .discard k v) :
        iProp B GF) :=
  (ghostMapAt_insert k v h).trans <| (bupd_mono (sep_mono_right ghostMapElemAt_persist)).trans <|
    (bupd_mono bupd_frame_left).trans bupd_trans

/-- `ghostMap_delete` at a component. -/
theorem ghostMapAt_delete :
    ghostMapAuthAt c (.own 1) m ∗ ghostMapElemAt c (.own 1) k v ⊢
      (|==> ghostMapAuthAt c (.own 1) (Std.delete m k) : iProp B GF) := by
  have hu := HeapView.update_one_delete (k := k) (v1 := toAgree (⟨v⟩ : DiscreteO V))
    (m1 := Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
  rw [← LawfulPartialMap.map_delete] at hu
  exact ownOf_op.2.trans (ownOf_update hu)

/-- `ghostMap_update` at a component. -/
theorem ghostMapAt_update (w : V) :
    ghostMapAuthAt c (.own 1) m ∗ ghostMapElemAt c (.own 1) k v ⊢
      (|==> (ghostMapAuthAt c (.own 1) (Std.insert m k w) ∗ ghostMapElemAt c (.own 1) k w) :
        iProp B GF) := by
  refine ghostMapAt_delete.trans <| (bupd_mono (ghostMapAt_insert k w
    (LawfulPartialMap.get?_delete_eq rfl))).trans <| bupd_trans.trans ?_
  rw [LawfulPartialMap.insert_delete]

/-! ## The authority and the elements of a map -/

/-- `ghostMap_lookup_big` at a component. -/
theorem ghostMapAt_lookup_big (m₀ : H V) :
    ghostMapAuthAt c dq m ∗ ([∗map] k ↦ v ∈ m₀, ghostMapElemAt c dq₂ k v) ⊢
      (⌜m₀ ⊆ m⌝ : iProp B GF) := by
  iintro ⟨Hm, Hm₀⟩
  simp only [Subset, PartialMap.submap]
  iintro %k %v %h
  iapply ghostMapAt_lookup
  isplitl [Hm]
  · iexact Hm
  · iapply BigSepM.bigSepM_lookup h $$ Hm₀

/-- `ghostMap_insert_big` at a component. -/
theorem ghostMapAt_insert_big [DecidableEq K] (m' : H V) (h : m' ##ₘ m) :
    ghostMapAuthAt c (.own 1) m ⊢
      (|==> (ghostMapAuthAt c (.own 1) (m' ∪ m) ∗
        [∗map] k ↦ v ∈ m', ghostMapElemAt c (.own 1) k v) : iProp B GF) := by
  have hu := update_big_alloc
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m') (DFrac.own 1)
    (LawfulPartialMap.disjoint_map h) DFrac.valid_own_one
    (LawfulPartialMap.all_map fun _ _ => Agree.toAgree_valid)
  rw [← LawfulPartialMap.map_union, BigOpM.bigOpM_map_eq] at hu
  exact (ownOf_update hu).trans <| bupd_mono <|
    ownOf_op.1.trans (sep_mono_right (ownOf_bigOpM _ m').1)

/-- `ghostMap_insert_persist_big` at a component. -/
theorem ghostMapAt_insert_persist_big [DecidableEq K] (m' : H V) (h : m' ##ₘ m) :
    ghostMapAuthAt c (.own 1) m ⊢
      (|==> (ghostMapAuthAt c (.own 1) (m' ∪ m) ∗
        [∗map] k ↦ v ∈ m', ghostMapElemAt c .discard k v) : iProp B GF) := by
  refine (ghostMapAt_insert_big m' h).trans <| (bupd_mono (sep_mono_right ?_)).trans <|
    (bupd_mono bupd_frame_left).trans bupd_trans
  exact (BigSepM.bigSepM_mono fun _ => ghostMapElemAt_persist).trans (BigSepM.bigSepM_bupd _)

/-- `ghostMap_delete_big` at a component. -/
theorem ghostMapAt_delete_big [DecidableEq K] (m₀ : H V) :
    ghostMapAuthAt c (.own 1) m ∗ ([∗map] k ↦ v ∈ m₀, ghostMapElemAt c (.own 1) k v) ⊢
      (|==> ghostMapAuthAt c (.own 1) (m \ m₀) : iProp B GF) := by
  have hu := update_big_delete
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m₀)
  rw [BigOpM.bigOpM_map_eq, LawfulPartialMap.map_difference_map] at hu
  exact (sep_mono_right (ownOf_bigOpM _ m₀).2).trans <| ownOf_op.2.trans (ownOf_update hu)

/-- `ghostMap_update_big` at a component. -/
theorem ghostMapAt_update_big [DecidableEq K] (m₀ m₁ : H V)
    (h : PartialMap.dom m₀ = PartialMap.dom m₁) :
    ghostMapAuthAt c (.own 1) m ∗ ([∗map] k ↦ v ∈ m₀, ghostMapElemAt c (.own 1) k v) ⊢
      (|==> (ghostMapAuthAt c (.own 1) (m₁ ∪ m) ∗
        [∗map] k ↦ v ∈ m₁, ghostMapElemAt c (.own 1) k v) : iProp B GF) := by
  have hu := update_big_replace
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m₀)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m₁)
    (by rw [LawfulPartialMap.dom_map, LawfulPartialMap.dom_map, h])
    (LawfulPartialMap.all_map fun _ _ => Agree.toAgree_valid)
  rw [BigOpM.bigOpM_map_eq, BigOpM.bigOpM_map_eq, ← LawfulPartialMap.map_union] at hu
  exact (sep_mono_right (ownOf_bigOpM _ m₀).2).trans <| ownOf_op.2.trans <|
    (ownOf_update hu).trans <| bupd_mono (ownOf_op.1.trans (sep_mono_right (ownOf_bigOpM _ m₁).1))

/-! ## The initial element -/

/-- The whole authority of the empty map, the initial element of a ghost map at a component: the
`ghostMapAt_insert` laws then give it any content. -/
abbrev ghostMapInit (K : Type) {V : Type w} (H : Type w → Type w) [LawfulFiniteMap H K] :
    GhostMapR K V H :=
  HeapView.Auth (.own 1) (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) ∅)

theorem ghostMapAt_init_valid : ✓ (ghostMapInit K H : GhostMapR K V H) :=
  HeapView.auth_valid_iff.mpr DFrac.valid_own_one

end Lantana

end
