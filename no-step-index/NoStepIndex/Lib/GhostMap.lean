module

public import Iris.Algebra.HeapView
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import NoStepIndex.ProgramLogic.IProp
public import NoStepIndex.Model.Ghost.Named

/-! # Ghost maps

Iris-Lean's ghost maps (`Iris.Instances.Lib.GhostMap`) in the base, at `iProp B GF`: the
authority `γ ↪●MAP{dq} m` (`ghostMapAuth γ dq m`) of the ghost map named `γ`, which is the finite
map `m : H V`, and its elements `γ ↪◯MAP[k]{dq} v` (`ghostMapElem γ dq k v`), each the fraction
`dq` of the key `k`, whose value is `v`. An element is in the map (`ghostMap_lookup`); the whole
authority inserts a key that the map does not have, and with the whole element of a key it deletes
the key or writes its value (`ghostMap_insert`, `ghostMap_delete`, `ghostMap_update`), and the
same for the keys of a map at once (the rules `…_big`). Fractions of an element agree on its
value, those of the authority on the map; discarded fractions are persistent. The algebra is
Iris-Lean's `HeapView K (Agree (DiscreteO V)) H` (`GhostMapR K V H`). The base has the ghost maps
from `K` to `V` when the finite maps from ghost names to it are a component of it
(`GhostMapIn K V H B`): a class, so that the type `H` of the finite maps is read off the base,
since an element does not mention it. Instance search finds it in a product of algebras. A ghost
map is first-order: its propositions have the rank `Rank.zero`, so an invariant of any rank
stores them. The conventions are those of `Lib/Token.lean`.

Not ported: the instances `Timeless` (the logic has no later), and `ghost_map_elems_unseal`, the
ownership of the elements of a map as the big operation of their fragments, which is the model's
`bigSepM_ownNamed` at the algebra of the ghost maps.

## Main statements
`ghostMap_alloc`, `ghostMap_lookup`, `ghostMap_insert`, `ghostMap_delete`, `ghostMap_update`,
`ghostMap_insert_big`, `ghostMap_delete_big`, `ghostMap_update_big`, `ghostMapElem_agree`,
`ghostMapAuth_agree` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Algebra ORA
open scoped Iris.Std.PartialMap

/-- The algebra of a ghost map from `K` to `V`, whose finite maps are of type `H`: Iris-Lean's view
of a finite map of agreements, with fractions of its authority and of its keys. -/
abbrev GhostMapR (K V : Type) (H : Type → Type) [LawfulFiniteMap H K] : Type :=
  HeapView K (Agree (DiscreteO V)) H

/-- The base `B` has the ghost maps from `K` to `V`: the finite maps from ghost names to
`GhostMapR K V H` are a component of it. The type `H` of the finite maps is read off `B`
(Iris-Lean's `GhostMapG`, a class of the ghost state of `iProp`). -/
class GhostMapIn (K V : Type) (H : outParam (Type → Type)) [LawfulFiniteMap H K] (B : Type)
    [UCMRA B] extends Component (GenMap (GhostMapR K V H)) B

namespace GhostMapIn

variable {K V : Type} {H : Type → Type} [LawfulFiniteMap H K] {B₁ B₂ : Type} [UCMRA B₁]
  [UCMRA B₂]

/-- The ghost state of the ghost maps has the ghost maps. -/
instance refl : GhostMapIn K V H (GenMap (GhostMapR K V H)) := { toComponent := Component.refl }

/-- A product has the ghost maps when its left factor has. -/
instance left [GhostMapIn K V H B₁] : GhostMapIn K V H (B₁ × B₂) :=
  { toComponent := Component.left }

/-- A product has the ghost maps when its right factor has. -/
instance right [GhostMapIn K V H B₂] : GhostMapIn K V H (B₁ × B₂) :=
  { toComponent := Component.right }

end GhostMapIn

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {K V : Type}
  {H : Type → Type} [LawfulFiniteMap H K] [GhostMapIn K V H B]

/-- The fraction `dq` of the authority of the ghost map named `γ`, which is `m` (Iris-Lean's
`ghost_map_auth`). -/
def ghostMapAuth (γ : GName) (dq : DFrac) (m : H V) : iProp B GF :=
  ownBaseNamed γ (HeapView.Auth dq (Std.PartialMap.map (fun v => toAgree ⟨v⟩) m) : GhostMapR K V H)

/-- The fraction `dq` of the key `k` of the ghost map named `γ`, whose value is `v` (Iris-Lean's
`ghost_map_elem`). -/
def ghostMapElem (γ : GName) (dq : DFrac) (k : K) (v : V) : iProp B GF :=
  ownBaseNamed γ (HeapView.Frag k dq (toAgree ⟨v⟩) : GhostMapR K V H)

@[inherit_doc ghostMapAuth]
notation γ " ↪●MAP{" dq "} " m => ghostMapAuth γ dq m
@[inherit_doc ghostMapAuth]
notation γ " ↪●MAP " m => ghostMapAuth γ (DFrac.own 1) m
@[inherit_doc ghostMapElem]
notation γ " ↪◯MAP[" k "]{" dq "} " v => ghostMapElem γ dq k v
@[inherit_doc ghostMapElem]
notation γ " ↪◯MAP[" k "] " v => ghostMapElem γ (DFrac.own 1) k v

variable {γ : GName} {dq dq₁ dq₂ : DFrac} {q q₁ q₂ : Qp} {m m₁ m₂ : H V} {k k₁ k₂ : K}
  {v v₁ v₂ : V} {P : GName → Prop}

/-! ## The elements -/

/-- An element lives in the base, so it fits at every rank. -/
instance HasRank.ghostMapElem (γ : GName) (dq : DFrac) (k : K) (v : V) :
    HasRank (ghostMapElem (H := H) γ dq k v : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A discarded fraction of an element is persistent (Iris-Lean's instance
`@[rocq_alias ghost_map_elem_persistent]`). -/
instance ghostMapElem_persistent : Persistent (γ ↪◯MAP[k]{.discard} v : iProp B GF) := by
  unfold ghostMapElem; infer_instance

/-- Fractions of one element split and combine. -/
theorem ghostMapElem_op :
    (γ ↪◯MAP[k]{dq₁ • dq₂} v) ⊣⊢ ((γ ↪◯MAP[k]{dq₁} v) ∗ (γ ↪◯MAP[k]{dq₂} v) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ)
    (by rw [← HeapView.frag_op_eqv, Agree.idemp]))).trans ownNamed_op

/-- The owned fractions of an element are fractional (Iris-Lean's `ghost_map_elem_fractional`). -/
instance ghostMapElem_fractional (γ : GName) (k : K) (v : V) :
    Fractional (fun q : Qp => (γ ↪◯MAP[k]{.own q} v : iProp B GF)) where
  fractional p q := ghostMapElem_op (dq₁ := .own p) (dq₂ := .own q)

/-- An owned fraction of an element, as a fractional proposition (Iris-Lean's instance
`@[rocq_alias ghost_map_elem_as_fractional]`). -/
instance asFractional_ghostMapElem {ioΦ ioq : InOut} (γ : GName) (k : K) (v : V) (q : Qp) :
    AsFractional (γ ↪◯MAP[k]{.own q} v : iProp B GF) ioΦ (fun q => γ ↪◯MAP[k]{.own q} v) ioq
      q where
  as_fractional := .rfl
  as_fractional_fractional := ghostMapElem_fractional γ k v

/-- The fraction of an element is valid (Iris-Lean's `ghost_map_elem_valid`). -/
theorem ghostMapElem_valid : (γ ↪◯MAP[k]{dq} v) ⊢ (⌜✓ dq⌝ : iProp B GF) :=
  ownNamed_valid.trans <| pure_mono fun h => (HeapView.frag_valid_iff.mp h).1

/-- Two fractions of one element sum to a valid fraction and agree on its value (Iris-Lean's
`ghost_map_elem_valid_2`). -/
theorem ghostMapElem_valid_2 :
    (γ ↪◯MAP[k]{dq₁} v₁) ∗ (γ ↪◯MAP[k]{dq₂} v₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝ : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h =>
    let ⟨hq, hv⟩ := HeapView.frag_op_valid_iff.mp h
    ⟨hq, congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp hv)⟩

/-- Two fractions of one element agree on its value (Iris-Lean's `ghost_map_elem_agree`). -/
theorem ghostMapElem_agree :
    (γ ↪◯MAP[k]{dq₁} v₁) ∗ (γ ↪◯MAP[k]{dq₂} v₂) ⊢ (⌜v₁ = v₂⌝ : iProp B GF) :=
  ghostMapElem_valid_2.trans <| pure_mono And.right

/-- Two fractions of one element combine, and agree on its value (Iris-Lean's
`ghost_map_elem_combine`). -/
theorem ghostMapElem_combine :
    (γ ↪◯MAP[k]{dq₁} v₁) ∗ (γ ↪◯MAP[k]{dq₂} v₂) ⊢
      ((γ ↪◯MAP[k]{dq₁ • dq₂} v₁) ∗ ⌜v₁ = v₂⌝ : iProp B GF) := by
  refine (and_intro ghostMapElem_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  refine (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans (sep_mono_left ?_)
  exact ghostMapElem_op.2

/-- `icombine` on two fractions of one element gives the validity of their sum and the agreement
of their values (Iris-Lean's `ghost_map_elem_combine_gives`). -/
instance combineSepGives_ghostMapElem :
    CombineSepGives (γ ↪◯MAP[k]{dq₁} v₁ : iProp B GF) (γ ↪◯MAP[k]{dq₂} v₂)
      iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := ghostMapElem_valid_2.trans persistently_pure.2

/-- `icombine` on two fractions of one element gives their sum, at the value of the first
(Iris-Lean's `ghost_map_elem_combine_as`). -/
instance combineSepAs_ghostMapElem :
    CombineSepAs (γ ↪◯MAP[k]{dq₁} v₁ : iProp B GF) (γ ↪◯MAP[k]{dq₂} v₂)
      (γ ↪◯MAP[k]{dq₁ • dq₂} v₁) where
  combine_sep_as := ghostMapElem_combine.trans sep_elim_left

/-- Two elements whose fractions sum to an invalid one are at distinct keys (Iris-Lean's
`ghost_map_elem_frac_ne`). -/
theorem ghostMapElem_frac_ne (h : ¬✓ (dq₁ • dq₂)) :
    (γ ↪◯MAP[k₁]{dq₁} v₁) ∗ (γ ↪◯MAP[k₂]{dq₂} v₂) ⊢ (⌜k₁ ≠ k₂⌝ : iProp B GF) :=
  (BI.imp_intro (pure_elim_right fun e => by
    subst e
    exact ghostMapElem_valid_2.trans (pure_elim' fun hv => absurd hv.1 h))).trans pure_imp.2

/-- A whole element and another element are at distinct keys (Iris-Lean's
`ghost_map_elem_ne`). -/
theorem ghostMapElem_ne :
    (γ ↪◯MAP[k₁] v₁) ∗ (γ ↪◯MAP[k₂]{dq} v₂) ⊢ (⌜k₁ ≠ k₂⌝ : iProp B GF) :=
  ghostMapElem_frac_ne fun hv => by
    have := DFrac.valid_own_op hv
    have : (1 : Qp).val = 1 := rfl
    grind

/-- A fraction of an element is discarded, and becomes persistent (Iris-Lean's
`ghost_map_elem_persist`). -/
theorem ghostMapElem_persist :
    (γ ↪◯MAP[k]{dq} v) ⊢ (|==> γ ↪◯MAP[k]{.discard} v : iProp B GF) :=
  ownNamed_update HeapView.update_frag_discard

/-- A discarded fraction of an element gives back an owned one (Iris-Lean's
`ghost_map_elem_unpersist`). -/
theorem ghostMapElem_unpersist :
    (γ ↪◯MAP[k]{.discard} v) ⊢ (|==> ∃ q, γ ↪◯MAP[k]{.own q} v : iProp B GF) :=
  (ownNamed_updateP HeapView.update_frag_acquire).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => γ ↪◯MAP[k]{.own q} v) q

/-! ## The authority -/

/-- The authority lives in the base, so it fits at every rank. -/
instance HasRank.ghostMapAuth (γ : GName) (dq : DFrac) (m : H V) :
    HasRank (ghostMapAuth γ dq m : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A discarded fraction of the authority is persistent (Iris-Lean's instance
`@[rocq_alias ghost_map_persistent]` states `Timeless` there). -/
instance ghostMapAuth_persistent : Persistent (γ ↪●MAP{.discard} m : iProp B GF) := by
  unfold ghostMapAuth; infer_instance

/-- Fractions of the authority split and combine. -/
theorem ghostMapAuth_op :
    (γ ↪●MAP{dq₁ • dq₂} m) ⊣⊢ ((γ ↪●MAP{dq₁} m) ∗ (γ ↪●MAP{dq₂} m) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ) HeapView.auth_dfrac_op_eqv)).trans
    ownNamed_op

/-- The owned fractions of the authority are fractional (Iris-Lean's
`ghost_map_auth_fractional`). -/
instance ghostMapAuth_fractional (γ : GName) (m : H V) :
    Fractional (fun q : Qp => (γ ↪●MAP{.own q} m : iProp B GF)) where
  fractional p q := ghostMapAuth_op (dq₁ := .own p) (dq₂ := .own q)

/-- An owned fraction of the authority, as a fractional proposition (Iris-Lean's instance
`@[rocq_alias ghost_map_auth_as_fractional]`). -/
instance asFractional_ghostMapAuth {ioΦ ioq : InOut} (γ : GName) (m : H V) (q : Qp) :
    AsFractional (γ ↪●MAP{.own q} m : iProp B GF) ioΦ (fun q => γ ↪●MAP{.own q} m) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghostMapAuth_fractional γ m

/-- The fraction of the authority is valid (Iris-Lean's `ghost_map_auth_valid`). -/
theorem ghostMapAuth_valid : (γ ↪●MAP{dq} m) ⊢ (⌜✓ dq⌝ : iProp B GF) :=
  ownNamed_valid.trans <| pure_mono HeapView.auth_valid_iff.mp

/-- Two fractions of the authority sum to a valid fraction and agree on the map (Iris-Lean's
`ghost_map_auth_valid_2`). -/
theorem ghostMapAuth_valid_2 :
    (γ ↪●MAP{dq₁} m₁) ∗ (γ ↪●MAP{dq₂} m₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ m₁ = m₂⌝ : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h =>
    let ⟨hq, hm⟩ := HeapView.auth_op_auth_valid_iff.mp h
    ⟨hq, LawfulPartialMap.equiv_iff_eq.mp fun k =>
      Option.map_injective (fun _ _ e => DiscreteO.eqv_inj (Agree.toAgree_inj e))
        (by simpa only [LawfulPartialMap.get?_map] using congrArg (get? · k) hm)⟩

/-- Two fractions of the authority agree on the map (Iris-Lean's `ghost_map_auth_agree`). -/
theorem ghostMapAuth_agree :
    (γ ↪●MAP{dq₁} m₁) ∗ (γ ↪●MAP{dq₂} m₂) ⊢ (⌜m₁ = m₂⌝ : iProp B GF) :=
  ghostMapAuth_valid_2.trans <| pure_mono And.right

/-- A fraction of the authority is discarded, and becomes persistent (Iris-Lean's
`ghost_map_auth_persist`). -/
theorem ghostMapAuth_persist : (γ ↪●MAP{dq} m) ⊢ (|==> γ ↪●MAP{.discard} m : iProp B GF) :=
  ownNamed_update HeapView.auth_dfrac_discard

/-- A discarded fraction of the authority gives back an owned one (Iris-Lean's
`ghost_map_auth_unpersist`). -/
theorem ghostMapAuth_unpersist :
    (γ ↪●MAP{.discard} m) ⊢ (|==> ∃ q, γ ↪●MAP{.own q} m : iProp B GF) :=
  (ownNamed_updateP HeapView.auth_dfrac_acquire).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => γ ↪●MAP{.own q} m) q

/-! ## The authority and the elements -/

/-- An element is in the map (Iris-Lean's `ghost_map_lookup`). -/
theorem ghostMap_lookup :
    (γ ↪●MAP{dq} m) ∗ (γ ↪◯MAP[k]{dq₂} v) ⊢ (⌜get? m k = some v⌝ : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h => by
    obtain ⟨_, -, -, hk, -, hv⟩ := HeapView.auth_op_frag_valid_total_discrete_iff h
    rw [LawfulPartialMap.get?_map] at hk
    cases e : get? m k with
    | none => simp [e] at hk
    | some w =>
      simp only [e, Option.map_some, Option.some.injEq] at hk
      subst hk
      exact congrArg some (congrArg DiscreteO.car (Agree.toAgree_included.mp hv)).symm

/-- `icombine` on the authority and an element gives that the element is in the map (Iris-Lean's
`ghost_map_lookup_combine_gives_1`). -/
instance combineSepGives_ghostMapAuth_ghostMapElem :
    CombineSepGives (γ ↪●MAP{dq} m : iProp B GF) (γ ↪◯MAP[k]{dq₂} v)
      iprop(⌜get? m k = some v⌝) where
  combine_sep_gives := ghostMap_lookup.trans persistently_pure.2

/-- `icombine` on an element and the authority gives that the element is in the map (Iris-Lean's
`ghost_map_lookup_combine_gives_2`). -/
instance combineSepGives_ghostMapElem_ghostMapAuth :
    CombineSepGives (γ ↪◯MAP[k]{dq₂} v : iProp B GF) (γ ↪●MAP{dq} m)
      iprop(⌜get? m k = some v⌝) where
  combine_sep_gives := sep_comm.1.trans <| ghostMap_lookup.trans persistently_pure.2

/-- The whole authority inserts a key that the map does not have, with the whole element
(Iris-Lean's `ghost_map_insert`). -/
theorem ghostMap_insert (k : K) (v : V) (h : get? m k = none) :
    (γ ↪●MAP m) ⊢ (iprop(|==> ((γ ↪●MAP Std.insert m k v) ∗ γ ↪◯MAP[k] v)) : iProp B GF) := by
  have hu := HeapView.update_one_alloc (dq := DFrac.own 1) (k := k) (v1 := toAgree ⟨v⟩)
    (m1 := Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (by rw [LawfulPartialMap.get?_map, h]; rfl) DFrac.valid_own_one Agree.toAgree_valid
  rw [← LawfulPartialMap.map_insert] at hu
  exact (ownNamed_update hu).trans (bupd_mono ownNamed_op.1)

/-- The whole authority inserts a key that the map does not have, with a persistent element
(Iris-Lean's `ghost_map_insert_persist`). -/
theorem ghostMap_insert_persist (k : K) (v : V) (h : get? m k = none) :
    (γ ↪●MAP m) ⊢
      (iprop(|==> ((γ ↪●MAP Std.insert m k v) ∗ γ ↪◯MAP[k]{.discard} v)) : iProp B GF) :=
  (ghostMap_insert k v h).trans <| (bupd_mono (sep_mono_right ghostMapElem_persist)).trans <|
    (bupd_mono bupd_frame_left).trans bupd_trans

/-- The whole authority and the whole element of a key delete the key (Iris-Lean's
`ghost_map_delete`). -/
theorem ghostMap_delete :
    (γ ↪●MAP m) ∗ (γ ↪◯MAP[k] v) ⊢ (|==> γ ↪●MAP Std.delete m k : iProp B GF) := by
  have hu := HeapView.update_one_delete (k := k) (v1 := toAgree (⟨v⟩ : DiscreteO V))
    (m1 := Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
  rw [← LawfulPartialMap.map_delete] at hu
  exact ownNamed_op.2.trans (ownNamed_update hu)

/-- The whole authority and the whole element of a key write its value (Iris-Lean's
`ghost_map_update`). -/
theorem ghostMap_update (w : V) :
    (γ ↪●MAP m) ∗ (γ ↪◯MAP[k] v) ⊢
      (iprop(|==> ((γ ↪●MAP Std.insert m k w) ∗ γ ↪◯MAP[k] w)) : iProp B GF) := by
  refine ghostMap_delete.trans <| (bupd_mono (ghostMap_insert k w
    (LawfulPartialMap.get?_delete_eq rfl))).trans <| bupd_trans.trans ?_
  rw [LawfulPartialMap.insert_delete]

/-! ## The authority and the elements of a map -/

/-- The elements of the map `m₀` are in the map of the authority (Iris-Lean's
`ghost_map_lookup_big`). -/
theorem ghostMap_lookup_big (m₀ : H V) :
    (γ ↪●MAP{dq} m) ∗ ([∗map] k ↦ v ∈ m₀, γ ↪◯MAP[k]{dq₂} v) ⊢ (⌜m₀ ⊆ m⌝ : iProp B GF) := by
  iintro ⟨Hm, Hm₀⟩
  simp only [Subset, PartialMap.submap]
  iintro %k %v %h
  iapply ghostMap_lookup
  isplitl [Hm]
  · iexact Hm
  · iapply BigSepM.bigSepM_lookup h $$ Hm₀

/-- The whole authority inserts the keys of a map `m'` that the map does not have, with their
whole elements (Iris-Lean's `ghost_map_insert_big`). -/
theorem ghostMap_insert_big [DecidableEq K] (m' : H V) (h : m' ##ₘ m) :
    (γ ↪●MAP m) ⊢
      (iprop(|==> ((γ ↪●MAP (m' ∪ m)) ∗ [∗map] k ↦ v ∈ m', γ ↪◯MAP[k] v)) : iProp B GF) := by
  have hu := update_big_alloc
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m') (DFrac.own 1)
    (LawfulPartialMap.disjoint_map h) DFrac.valid_own_one
    (LawfulPartialMap.all_map fun _ _ => Agree.toAgree_valid)
  rw [← LawfulPartialMap.map_union, BigOpM.bigOpM_map_eq] at hu
  exact (ownNamed_update hu).trans <| bupd_mono <|
    ownNamed_op.1.trans (sep_mono_right (ownNamed_bigOpM _ m'))

/-- The whole authority inserts the keys of a map `m'` that the map does not have, with
persistent elements (Iris-Lean's `ghost_map_insert_persist_big`). -/
theorem ghostMap_insert_persist_big [DecidableEq K] (m' : H V) (h : m' ##ₘ m) :
    (γ ↪●MAP m) ⊢
      (iprop(|==> ((γ ↪●MAP (m' ∪ m)) ∗ [∗map] k ↦ v ∈ m', γ ↪◯MAP[k]{.discard} v)) :
        iProp B GF) := by
  refine (ghostMap_insert_big m' h).trans <| (bupd_mono (sep_mono_right ?_)).trans <|
    (bupd_mono bupd_frame_left).trans bupd_trans
  exact (BigSepM.bigSepM_mono fun _ => ghostMapElem_persist).trans (BigSepM.bigSepM_bupd _)

/-- The whole authority and the whole elements of the keys of a map `m₀` delete the keys
(Iris-Lean's `ghost_map_delete_big`). -/
theorem ghostMap_delete_big [DecidableEq K] (m₀ : H V) :
    (γ ↪●MAP m) ∗ ([∗map] k ↦ v ∈ m₀, γ ↪◯MAP[k] v) ⊢ (|==> γ ↪●MAP (m \ m₀) : iProp B GF) := by
  have hu := update_big_delete
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m₀)
  rw [BigOpM.bigOpM_map_eq, LawfulPartialMap.map_difference_map] at hu
  exact (sep_mono_right (bigSepM_ownNamed _ m₀)).trans <| bupd_frame_left.trans <|
    (bupd_mono (ownNamed_op.2.trans (ownNamed_update hu))).trans bupd_trans

/-- The whole authority and the whole elements of the keys of a map `m₀` write them, with the
values of a map `m₁` of the same keys (Iris-Lean's `ghost_map_update_big`). -/
theorem ghostMap_update_big [DecidableEq K] (m₀ m₁ : H V)
    (h : PartialMap.dom m₀ = PartialMap.dom m₁) :
    (γ ↪●MAP m) ∗ ([∗map] k ↦ v ∈ m₀, γ ↪◯MAP[k] v) ⊢
      (iprop(|==> ((γ ↪●MAP (m₁ ∪ m)) ∗ [∗map] k ↦ v ∈ m₁, γ ↪◯MAP[k] v)) : iProp B GF) := by
  have hu := update_big_replace
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m₀)
    (Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m₁)
    (by rw [LawfulPartialMap.dom_map, LawfulPartialMap.dom_map, h])
    (LawfulPartialMap.all_map fun _ _ => Agree.toAgree_valid)
  rw [BigOpM.bigOpM_map_eq, BigOpM.bigOpM_map_eq, ← LawfulPartialMap.map_union] at hu
  refine (sep_mono_right (bigSepM_ownNamed _ m₀)).trans <| bupd_frame_left.trans <|
    (bupd_mono (ownNamed_op.2.trans (ownNamed_update hu))).trans <| bupd_trans.trans ?_
  exact bupd_mono (ownNamed_op.1.trans (sep_mono_right (ownNamed_bigOpM _ m₁)))

/-! ## Allocation -/

/-- A ghost map with no key at a fresh name that satisfies the infinite predicate `P` (Iris-Lean's
`ghost_map_alloc_strong_empty`, which asks of `P` an element above every number). -/
theorem ghostMap_alloc_strong_empty (hP : PredInfinite P) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∗ γ ↪●MAP (∅ : H V) : iProp B GF) :=
  (ownNamed_alloc_strong hP fun _ _ => HeapView.auth_valid_iff.mpr DFrac.valid_own_one :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∧ γ ↪●MAP (∅ : H V) : iProp B GF)).trans <|
      bupd_mono <| exists_mono fun _ => persistent_and_sep_mp

/-- A ghost map at a fresh name that satisfies the infinite predicate `P`: the whole authority of
the map `m` and the whole elements of its keys (Iris-Lean's `ghost_map_alloc_strong`, which asks
of `P` an element above every number). -/
theorem ghostMap_alloc_strong [DecidableEq K] (m : H V) (hP : PredInfinite P) :
    ⊢ (|==> ∃ γ, ⌜P γ⌝ ∗ (γ ↪●MAP m) ∗ [∗map] k ↦ v ∈ m, γ ↪◯MAP[k] v : iProp B GF) := by
  refine (ghostMap_alloc_strong_empty (K := K) (V := V) (B := B) (GF := GF) hP).trans <|
    (bupd_mono <| exists_mono fun γ =>
    sep_mono_right ?_).trans <| (bupd_mono <| exists_mono fun _ => bupd_frame_left).trans <|
      (bupd_mono <| exists_elim fun γ => bupd_mono (exists_intro γ)).trans bupd_trans
  have h := ghostMap_insert_big (γ := γ) (m := (∅ : H V)) (B := B) (GF := GF) m
    (LawfulPartialMap.disjoint_empty_right m)
  rwa [LawfulPartialMap.union_empty_right] at h

/-- A ghost map at a fresh name outside the list `G`: the whole authority of the map `m` and the
whole elements of its keys (Iris-Lean has none: its `ghost_map_alloc_strong` at a predicate that
leaves out the names of `G`). -/
theorem ghostMap_alloc_cofinite [DecidableEq K] (m : H V) (G : List GName) :
    ⊢ (|==> ∃ γ, ⌜γ ∉ G⌝ ∗ (γ ↪●MAP m) ∗ [∗map] k ↦ v ∈ m, γ ↪◯MAP[k] v : iProp B GF) :=
  ghostMap_alloc_strong m (PredInfinite.not_mem G)

/-- A ghost map at a fresh name: the whole authority of the map `m` and the whole elements of its
keys (Iris-Lean's `ghost_map_alloc`). -/
theorem ghostMap_alloc [DecidableEq K] (m : H V) :
    ⊢ (|==> ∃ γ, (γ ↪●MAP m) ∗ [∗map] k ↦ v ∈ m, γ ↪◯MAP[k] v : iProp B GF) :=
  (ghostMap_alloc_strong m PredInfinite.true).trans <| bupd_mono <| exists_mono fun _ =>
    sep_elim_right

/-- A ghost map with no key, at a fresh name (Iris-Lean's `ghost_map_alloc_empty`). -/
theorem ghostMap_alloc_empty : ⊢ (|==> ∃ γ, γ ↪●MAP (∅ : H V) : iProp B GF) :=
  ownNamed_alloc fun _ => HeapView.auth_valid_iff.mpr DFrac.valid_own_one

end NoStepIndex

end
