/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import Iris.Algebra.HeapView
public import Iris.BI.Lib.Fractional

/-! # Ghost maps

The authoritative map `γ ↪●MAP{dq} m` and its elements `γ ↪◯MAP[k]{dq} v`, through `iOwn` at
the camera `HeapView K (Agree (DiscreteO V)) H` of a `GhostMapG G K V H` signature. Names and
statements are those of Iris-Lean's `Iris/Instances/Lib/GhostMap.lean`, over
`IProp I (GRes G) F`; validity is pure (`ghost_map_elem_valid`, `ghost_map_elem_valid_2`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.Std HeapView PartialMap Iris.Algebra ORA BI ProofMode NoStepIndex Ghost

universe u

/-- The camera of ghost maps from `K` to `V` is in the signature `G`. -/
class GhostMapG (G : GSig.{u}) (K V : Type _) (H : outParam <| Type _ → Type _)
    [LawfulFiniteMap H K] where
  elem : ElemG G (HeapView K (Agree (DiscreteO V)) H)

attribute [reducible, instance] GhostMapG.elem

section definitions

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
variable {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K] [GhostMapG G K V H]

/-- The fraction `dq` of the authoritative map `m` of the ghost map `γ`. -/
def ghost_map_auth (γ : GName) (dq : DFrac) (m : H V) : IProp I (GRes G) F :=
  iOwn (E := GhostMapG.elem) γ (Auth dq (Std.PartialMap.map (fun x ↦ toAgree ⟨x⟩) m))

/-- The fraction `dq` of the element `v` at the key `k` of the ghost map `γ`. -/
def ghost_map_elem (γ : GName) (dq : DFrac) (k : K) (v : V) : IProp I (GRes G) F :=
  iOwn (E := GhostMapG.elem) γ (Frag k dq (toAgree ⟨v⟩))

end definitions

notation γ " ↪●MAP{" dq "} " m => ghost_map_auth γ dq m
notation γ " ↪●MAP " m => ghost_map_auth γ (DFrac.own 1) m
notation γ " ↪◯MAP[" k "]{" dq "} " v => ghost_map_elem γ dq k v
notation γ " ↪◯MAP[" k "] " v => ghost_map_elem γ (DFrac.own 1) k v

section lemmas

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
variable {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K] [GhostMapG G K V H]

open LawfulPartialMap

instance (γ : GName) (k : K) (v : V) :
    Persistent (PROP := IProp I (GRes G) F) (γ ↪◯MAP[k]{.discard} v) := by
  unfold ghost_map_elem
  infer_instance

instance ghost_map_elem_fractional (γ : GName) (k : K) (v : V) :
    Fractional (PROP := IProp I (GRes G) F) (fun q : Qp => γ ↪◯MAP[k]{.own q} v) where
  fractional p q := by
    unfold ghost_map_elem
    refine .trans ?_ iOwn_op
    refine BIBase.BiEntails.of_eq ?_
    refine .trans ?_ (congrArg (iOwn γ) frag_add_op_eqv)
    refine congrArg (iOwn γ) (congrArg (Frag k (.own (p + q))) ?_)
    exact Agree.idemp.symm

instance (γ : GName) (k : K) (v : V) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (PROP := IProp I (GRes G) F) (γ ↪◯MAP[k]{.own q} v)
      ioΦ (fun q => γ ↪◯MAP[k]{.own q} v) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghost_map_elem_fractional γ k v

theorem ghost_map_elems_unseal [DecidableEq K] (γ : GName) (m : H V) (dq : DFrac) :
    ([∗map] k ↦ v ∈ m, γ ↪◯MAP[k]{dq} v : IProp I (GRes G) F) ==∗
    iOwn (E := GhostMapG.elem) γ ([^ op map] k ↦ v ∈ m,
      Frag k dq (toAgree (⟨v⟩: DiscreteO V))) := by
  iintro H
  by_cases h : m = ∅
  · subst h
    simp only [BigOpM.bigOpM_empty]
    iapply iOwn_unit (γ := γ)
  · imodintro
    iapply bigOpM_iOwn _ _ _ h
    unfold ghost_map_elem
    iexact H

theorem ghost_map_elem_valid (γ : GName) (k : K) (dq : DFrac) (v : V) :
    (γ ↪◯MAP[k]{dq} v) ⊢@{IProp I (GRes G) F} ⌜✓ dq⌝ := by
  refine iOwn_valid.trans ?_
  iintro %h
  ipureintro
  exact (frag_valid_iff.mp h).left

theorem ghost_map_elem_valid_2 (γ : GName) (k : K) (dq1 dq2 : DFrac) (v1 v2 : V) :
    (γ ↪◯MAP[k]{dq1} v1) ∗ (γ ↪◯MAP[k]{dq2} v2) ⊢@{IProp I (GRes G) F}
      ⌜✓ (dq1 • dq2)⌝ ∧ ⌜v1 = v2⌝ := by
  unfold ghost_map_elem
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  obtain ⟨vdq, va⟩ := frag_op_valid_iff.mp H
  ipureintro
  exact ⟨vdq, congrArg (·.car) (toAgree_op_valid_iff_eq.mp va)⟩

theorem ghost_map_elem_agree (γ : GName) (k : K) (dq1 dq2 : DFrac) (v1 v2 : V) :
    (γ ↪◯MAP[k]{dq1} v1) ∗ (γ ↪◯MAP[k]{dq2} v2) ⊢@{IProp I (GRes G) F} ⌜v1 = v2⌝ := by
  iintro H
  icases ghost_map_elem_valid_2 $$ H with ⟨-, $⟩

instance ghost_map_elem_combine_gives (γ : GName) (k : K) (dq1 dq2 : DFrac) (v1 v2 : V) :
    CombineSepGives (PROP := IProp I (GRes G) F)
      (γ ↪◯MAP[k]{dq1} v1) (γ ↪◯MAP[k]{dq2} v2)
      iprop(⌜✓ (dq1 • dq2) ∧ v1 = v2⌝) where
  combine_sep_gives := by
    iintro H
    icases ghost_map_elem_valid_2 $$ H with %H
    itrivial

theorem ghost_map_elem_combine (γ : GName) (k : K) (dq1 dq2 : DFrac) (v1 v2 : V) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯MAP[k]{dq1} v1) -∗ (γ ↪◯MAP[k]{dq2} v2) -∗
      (γ ↪◯MAP[k]{dq1 • dq2} v1) ∗ ⌜v1 = v2⌝ := by
  iintro Hl1 Hl2
  icases ghost_map_elem_agree $$ [$Hl1 $Hl2] with #%heq
  iframe %heq; subst heq
  unfold ghost_map_elem
  icombine Hl1 Hl2 as $

instance ghost_map_elem_combine_as (γ : GName) (k : K) (dq1 dq2 : DFrac) (v1 v2 : V) :
    CombineSepAs (PROP := IProp I (GRes G) F)
      (γ ↪◯MAP[k]{dq1} v1) (γ ↪◯MAP[k]{dq2} v2)
      (γ ↪◯MAP[k]{dq1 • dq2} v1) where
  combine_sep_as := by
    iintro ⟨Hl1, Hl2⟩
    icases ghost_map_elem_combine $$ Hl1 Hl2 with ⟨H, -⟩
    iframe

theorem ghost_map_elem_frac_ne (γ : GName) (k1 k2 : K) (dq1 dq2 : DFrac) (v1 v2 : V)
    (Hk : ¬ ✓ (dq1 • dq2)) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯MAP[k1]{dq1} v1) -∗ (γ ↪◯MAP[k2]{dq2} v2) -∗ ⌜k1 ≠ k2⌝ := by
  iintro Hl1 Hl2
  iintro %Heq; subst Heq
  icombine Hl1 Hl2 gives ⟨%_, %_⟩
  trivial

theorem ghost_map_elem_ne (γ : GName) (k1 k2 : K) (dq : DFrac) (v1 v2 : V) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯MAP[k1] v1) -∗ (γ ↪◯MAP[k2]{dq} v2) -∗ ⌜k1 ≠ k2⌝ := by
  iintro H G
  iapply ghost_map_elem_frac_ne $$ H G
  intro HContra
  exact absurd (DFrac.valid_own_op HContra) (by have : (1 : Qp).val = 1 := rfl; grind)

/-- Make an element read-only. -/
theorem ghost_map_elem_persist (γ : GName) (k : K) (dq : DFrac) (v : V) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯MAP[k]{dq} v) ==∗ (γ ↪◯MAP[k]{.discard} v) := by
  unfold ghost_map_elem
  iintro H
  iapply iOwn_update $$ H
  exact update_frag_discard

/-- Recover fractional ownership for a read-only element. -/
theorem ghost_map_elem_unpersist (γ : GName) (k : K) (v : V) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯MAP[k]{.discard} v) ==∗ ∃ q, (γ ↪◯MAP[k]{.own q} v) := by
  unfold ghost_map_elem
  iintro H
  imod iOwn_updateP update_frag_acquire $$ H with ⟨%a, %Heq, G⟩
  obtain ⟨q, Heq⟩ := Heq
  iexists q; subst Heq
  iframe

/-! ### Lemmas about `ghost_map_auth` -/

theorem ghost_map_alloc_strong [DecidableEq K] (P : GName → Prop) (m : H V) :
    (∀ N, ∃ k, N ≤ k ∧ P k) →
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜P γ⌝ ∗ (γ ↪●MAP m) ∗ [∗map] k ↦ v ∈ m, γ ↪◯MAP[k] v := by
  unfold ghost_map_elem ghost_map_auth
  iintro %Hinf
  imod iOwn_alloc_strong (E := GhostMapG.elem)
    (Auth (DFrac.own 1) (V := Agree (DiscreteO V)) (∅ : H _)) P Hinf with ⟨%γ, %HP, G⟩
  · simpa only [auth_valid_iff] using DFrac.valid_own_one
  · iexists γ; iframe %HP
    iapply BIUpdate.mono <| sep_mono_right <| bigOpM_iOwn_entail γ _ m
    iapply BIUpdate.mono <| iOwn_op.mp
    iapply iOwn_update $$ G
    have H := update_big_alloc _ (Std.PartialMap.map (fun x : V ↦ toAgree (DiscreteO.mk x)) m) _
        (disjoint_empty_right _) DFrac.valid_own_one
        (all_map fun _ _ => Agree.toAgree_valid)
    rw [union_empty_right, BigOpM.bigOpM_map_eq] at H
    exact H

theorem ghost_map_alloc_strong_empty [DecidableEq K] (P : GName → Prop)
    (Hinf : ∀ N, ∃ k, N ≤ k ∧ P k) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜P γ⌝ ∗ (γ ↪●MAP (∅ : H V)) := by
  imod ghost_map_alloc_strong P (∅ : H V) Hinf with ⟨%γ, H1, H2, -⟩
  iexists γ
  iframe

theorem ghost_map_alloc [DecidableEq K] (m : H V) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, (γ ↪●MAP m) ∗ [∗map] k ↦ v ∈ m, γ ↪◯MAP[k] v := by
  imod (ghost_map_alloc_strong (fun _ => True) m) with ⟨%γ, -, H1, H2⟩
  · intro N; exact ⟨N, Nat.le_refl N, trivial⟩
  · iexists γ
    iframe H1 H2

theorem ghost_map_alloc_empty [DecidableEq K] :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, (γ ↪●MAP (∅ : H V)) := by
  imod ghost_map_alloc (∅ : H V) with ⟨%γ, _, -⟩
  imodintro
  iexists γ
  iassumption

instance {γ : GName} (m : H V) :
    Persistent (PROP := IProp I (GRes G) F) (γ ↪●MAP{.discard} m) := by
  unfold ghost_map_auth HeapView.Auth
  infer_instance

instance ghost_map_auth_fractional {γ : GName} (m : H V) :
    Fractional (PROP := IProp I (GRes G) F) (fun q => γ ↪●MAP{.own q} m) where
  fractional p q := by
    unfold ghost_map_auth
    refine .trans ?_ iOwn_op
    refine BIBase.BiEntails.of_eq ?_
    refine .trans ?_ (congrArg (iOwn γ) auth_dfrac_op_eqv)
    rfl

instance (γ : GName) (m : H V) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (PROP := IProp I (GRes G) F) (γ ↪●MAP{.own q} m) ioΦ
      (fun q => γ ↪●MAP{.own q} m) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghost_map_auth_fractional m

theorem ghost_map_auth_valid (γ : GName) (dq : DFrac) (m : H V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP{dq} m) -∗ ⌜✓ dq⌝ := by
  unfold ghost_map_auth
  iintro _
  refine iOwn_valid.trans ?_
  iintro %H; ipureintro
  apply auth_valid_iff.mp H

theorem ghost_map_auth_valid_2 {γ : GName} {dq1 dq2 : DFrac} {m1 m2 : H V} :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP{dq1} m1) -∗ (γ ↪●MAP{dq2} m2) -∗
      ⌜✓ (dq1 • dq2) ∧ m1 = m2⌝ := by
  unfold ghost_map_auth
  iintro H1 H2
  icombine H1 H2 gives %G
  ipureintro
  have ⟨h₁, h₂⟩ := auth_op_auth_valid_iff.mp G
  refine ⟨h₁, equiv_iff_eq.mp fun k => ?_⟩
  have h : _ = _ := congrArg (fun m => get? m k) h₂
  simp only [LawfulPartialMap.get?_map, Option.map] at h
  cases h₁ : get? m1 k <;> cases h₂ : get? m2 k <;> simp only [h₁, h₂] at h
  · rfl
  · exact (OFE.not_none_eqv_some h).elim
  · exact (OFE.not_some_eqv_none h).elim
  · exact congrArg some (DiscreteO.eqv_inj (Agree.toAgree_inj (Option.some.inj h)))

theorem ghost_map_auth_agree (γ : GName) (dq1 dq2 : DFrac) (m1 m2 : H V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP{dq1} m1) -∗ (γ ↪●MAP{dq2} m2) -∗ ⌜m1 = m2⌝ := by
  iintro H₁ H₂
  ihave ⟨_, $⟩ := ghost_map_auth_valid_2 $$ H₁ H₂

theorem ghost_map_auth_persist (γ : GName) (dq : DFrac) (m : H V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP{dq} m) ==∗ γ ↪●MAP{.discard} m := by
  unfold ghost_map_auth
  iapply iOwn_update auth_dfrac_discard

theorem ghost_map_auth_unpersist (γ : GName) (m : H V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP{.discard} m) ==∗ ∃ q, γ ↪●MAP{.own q} m := by
  unfold ghost_map_auth
  iintro H
  imod iOwn_updateP auth_dfrac_acquire $$ H with ⟨%a, %Heq, G⟩
  obtain ⟨q, Heq⟩ := Heq
  iexists q; subst Heq
  iframe

/-! ### Lemmas about the interaction of `ghost_map_auth` with the elements -/

theorem ghost_map_lookup {γ : GName} {dq : DFrac} {m : H V} {k : K} {dq' : DFrac} {v : V} :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP{dq} m) -∗ (γ ↪◯MAP[k]{dq'} v) -∗ ⌜get? m k = some v⌝ := by
  unfold ghost_map_auth ghost_map_elem
  iintro H1 H2
  icombine H1 H2 gives %G
  ipureintro
  have ⟨av', _, _, h_av', _, h⟩ := auth_op_frag_valid_total_discrete_iff G
  cases h₂ : get? m k <;> grind [LawfulPartialMap.get?_map, Agree.toAgree_included]

instance ghost_map_lookup_combine_gives_1 (γ : GName) (m : H V) (k : K) (dq1 dq2 : DFrac)
    (v : V) :
    CombineSepGives (PROP := IProp I (GRes G) F)
      (γ ↪●MAP{dq1} m) (γ ↪◯MAP[k]{dq2} v)
      iprop(⌜get? m k = .some v⌝) where
  combine_sep_gives := by
    iintro ⟨H, G⟩
    icases ghost_map_lookup $$ H G with %H
    itrivial

instance ghost_map_lookup_combine_gives_2 (γ : GName) (m : H V) (k : K) (dq dq' : DFrac)
    (v : V) :
    CombineSepGives (PROP := IProp I (GRes G) F)
      (γ ↪◯MAP[k]{dq} v) (γ ↪●MAP{dq'} m)
      iprop(⌜get? m k = .some v⌝) where
  combine_sep_gives := by
    iintro ⟨H, G⟩
    icases ghost_map_lookup $$ G H with %H
    itrivial

theorem ghost_map_insert {γ : GName} {m : H V} (k : K) (v : V) (Heq : get? m k = .none) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) ==∗ (γ ↪●MAP insert m k v) ∗ γ ↪◯MAP[k] v := by
  unfold ghost_map_auth ghost_map_elem
  iintro H
  imod iOwn_update (update_one_alloc (k := k) (v1 := toAgree ⟨v⟩)
    (by simp [LawfulPartialMap.get?_map, Heq])
    DFrac.valid_own_one
    Agree.toAgree_valid) $$ H with H
  icases H with ⟨H, $⟩
  imodintro
  iapply iOwn_ord_mono $$ H
  exact auth_ord_of_map_eq _ map_insert

theorem ghost_map_insert_persist {γ : GName} {m : H V} (k : K) (v : V)
    (Heq : get? m k = .none) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) ==∗
      (γ ↪●MAP insert m k v) ∗ (γ ↪◯MAP[k]{.discard} v) := by
  iintro H
  imod ghost_map_insert k v Heq $$ H with ⟨$, G⟩
  iapply ghost_map_elem_persist $$ G

theorem ghost_map_delete {γ : GName} {m : H V} (k : K) (v : V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) -∗ (γ ↪◯MAP[k] v) ==∗ γ ↪●MAP delete m k := by
  unfold ghost_map_auth ghost_map_elem
  iintro H1 H2
  icombine H1 H2 as G
  imod iOwn_update (update_one_delete (k := k) (v1 := toAgree (⟨v⟩ : DiscreteO V))) $$ G with G
  iapply iOwn_ord_mono $$ G
  exact auth_ord_of_map_eq _ map_delete

theorem ghost_map_update {γ : GName} {m : H V} {k : K} {v : V} (w : V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) -∗ (γ ↪◯MAP[k] v) ==∗
      (γ ↪●MAP insert m k w) ∗ γ ↪◯MAP[k] w := by
  iintro auth_m frag_kv
  ihave >aux := ghost_map_delete $$ auth_m frag_kv
  ihave >⟨aux, $⟩ := ghost_map_insert _ w (get?_delete_eq rfl) $$ aux
  imodintro
  unfold ghost_map_auth
  iapply iOwn_ord_mono $$ aux
  exact auth_ord_of_map_eq _ (map_equiv insert_delete.symm)

/-! ### Big-op versions of the above lemmas -/

theorem ghost_map_lookup_big {γ : GName} {dq : DFrac} {m : H V} {dq' : DFrac} (m0 : H V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP{dq} m) -∗ ([∗map] k ↦ v ∈ m0, γ ↪◯MAP[k]{dq'} v) -∗
      ⌜m0 ⊆ m⌝ := by
  iintro H1 H2
  simp only [Subset, submap]
  iintro %k %v %Heq
  iapply ghost_map_lookup $$ H1 [H2]
  iapply BigSepM.bigSepM_lookup Heq $$ H2

theorem ghost_map_insert_big [DecidableEq K] {γ : GName} {m : H V} (m' : H V)
    (Hdisj : m' ##ₘ m) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) ==∗
      (γ ↪●MAP (m' ∪ m)) ∗ [∗map] k ↦ v ∈ m', γ ↪◯MAP[k] v := by
  unfold ghost_map_auth ghost_map_elem
  iintro H
  by_cases h : m' = ∅
  · imodintro
    isplitl [H]
    · iapply iOwn_ord_mono $$ H
      exact auth_ord_of_map_eq _ (map_equiv ((union_equiv h rfl).trans union_empty_left))
    · iapply (BigSepM.bigSepM_eqv_empty h).mpr; itrivial
  · rw [←(bigOpM_iOwn γ _ _ h).to_eq, ←iOwn_op.to_eq]
    imod iOwn_update (E := GhostMapG.elem) (update_big_alloc _
        (Std.PartialMap.map (fun x ↦ toAgree ⟨x⟩) m') (DFrac.own 1)
        (disjoint_map Hdisj) DFrac.valid_own_one
        (all_map fun _ _ => Agree.toAgree_valid)) $$ H with H
    icases H with ⟨H1, H2⟩
    imodintro
    isplitl [H1]
    · iapply iOwn_ord_mono $$ H1
      exact auth_ord_of_map_eq _ map_union
    · iapply iOwn_ord_mono $$ H2
      rw [BigOpM.bigOpM_map_eq]
      exact ord_refl _

theorem ghost_map_insert_persist_big [DecidableEq K] {γ : GName} {m : H V} (m' : H V)
    (Hdisj : m' ##ₘ m) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) ==∗
      (γ ↪●MAP (m' ∪ m)) ∗ [∗map] k ↦ v ∈ m', γ ↪◯MAP[k]{.discard} v := by
  iintro H
  imod ghost_map_insert_big m' Hdisj $$ H with ⟨$, H⟩
  iapply BigSepM.bigSepM_bupd
  iapply BigSepM.bigSepM_impl $$ H
  iintro !> %k %v %Heq H
  iapply ghost_map_elem_persist $$ H

theorem ghost_map_delete_big [DecidableEq K] {γ : GName} {m : H V} (m0 : H V) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) -∗ ([∗map] k ↦v ∈ m0, γ ↪◯MAP[k] v) ==∗
      (γ ↪●MAP (m \ m0)) := by
  iintro H1 H2
  imod ghost_map_elems_unseal $$ H2 with H2
  unfold ghost_map_auth
  iapply iOwn_update_op $$ [$H1 $H2]
  rw [← congrArg (op _) (BigOpM.bigOpM_map_eq _ _ m0)]
  refine (update_big_delete _ _).trans ?_
  rw [map_difference_map]
  exact Update.id

theorem ghost_map_update_big [DecidableEq K] {γ : GName} {m : H V} (m0 m1 : H V)
    (Heq : dom m0 = dom m1) :
    ⊢@{IProp I (GRes G) F} (γ ↪●MAP m) -∗ ([∗map] k ↦v ∈ m0, γ ↪◯MAP[k] v) ==∗
    (γ ↪●MAP (m1 ∪ m)) ∗ [∗map] k ↦ v ∈ m1, γ ↪◯MAP[k] v := by
  iintro H1 H2
  imod ghost_map_elems_unseal $$ H2 with H2
  by_cases h : m1 = ∅
  · imodintro
    isplitl [H1]
    · unfold ghost_map_auth
      iapply iOwn_ord_mono $$ H1
      exact auth_ord_of_map_eq _ (map_equiv ((union_equiv h rfl).trans union_empty_left))
    · iapply (BigSepM.bigSepM_eqv_empty h).mpr; itrivial
  · unfold ghost_map_elem ghost_map_auth
    icombine H1 H2 as H
    rw [←(bigOpM_iOwn γ _ _ h).to_eq, ←iOwn_op.to_eq]
    iapply iOwn_update $$ H
    rw [← congrArg (op _) (BigOpM.bigOpM_map_eq _ _ m0)]
    have Heq' : dom (Std.PartialMap.map (fun x : V => toAgree (DiscreteO.mk x)) m0) =
        dom (Std.PartialMap.map (fun x : V => toAgree (DiscreteO.mk x)) m1) := by
      rw [dom_map, dom_map, Heq]
    refine (update_big_replace _ _ _ Heq'
      (all_map fun _ _ => Agree.toAgree_valid)).trans ?_
    rw [← map_union, BigOpM.bigOpM_map_eq]
    exact Update.id

/-- A ghost map has the least rank. -/
instance HasRank.ghost_map_auth (γ : GName) (dq : DFrac) (m : H V) :
    HasRank (Lantana.ghost_map_auth γ dq m : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_map_auth; infer_instance

/-- An element of a ghost map has the least rank. -/
instance HasRank.ghost_map_elem (γ : GName) (dq : DFrac) (k : K) (v : V) :
    HasRank (Lantana.ghost_map_elem γ dq k v : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_map_elem; infer_instance

end lemmas

end Lantana

end
