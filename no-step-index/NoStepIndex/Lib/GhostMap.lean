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
the key or writes its value (`ghostMap_insert`, `ghostMap_delete`, `ghostMap_update`). Fractions of
an element agree on its value, those of the authority on the map; discarded fractions are
persistent. The algebra is Iris-Lean's `HeapView K (Agree (DiscreteO V)) H` (`GhostMapR K V H`).
The base has the ghost maps from `K` to `V` when the finite maps from ghost names to it are a
component of it (`GhostMapIn K V H B`): a class, as Iris-Lean's `GhostMapG`, so that the type `H`
of the finite maps is read off the base, since an element does not mention it. Instance search
finds it in a product of algebras. A ghost map is first-order: its propositions have the rank
`Rank.zero`, so an invariant of any rank stores them.

## Main statements
`ghostMap_alloc_empty`, `ghostMap_lookup`, `ghostMap_insert`, `ghostMap_delete`,
`ghostMap_update`, `ghostMapElem_agree`, `ghostMapAuth_agree` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std ORA

/-- The algebra of a ghost map from `K` to `V`, whose finite maps are of type `H`: Iris-Lean's view
of a finite map of agreements, with fractions of its authority and of its keys. -/
abbrev GhostMapR (K V : Type) (H : Type → Type) [LawfulFiniteMap H K] : Type :=
  HeapView K (Agree (DiscreteO V)) H

/-- The base `B` has the ghost maps from `K` to `V`: the finite maps from ghost names to
`GhostMapR K V H` are a component of it. The type `H` of the finite maps is read off `B`. -/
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

/-- The fraction `dq` of the authority of the ghost map named `γ`, which is `m`. -/
def ghostMapAuth (γ : GName) (dq : DFrac) (m : H V) : iProp B GF :=
  ownBaseNamed γ (HeapView.Auth dq (Std.PartialMap.map (fun v => toAgree ⟨v⟩) m) : GhostMapR K V H)

/-- The fraction `dq` of the key `k` of the ghost map named `γ`, whose value is `v`. -/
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
  {v v₁ v₂ : V}

/-! ## The elements -/

/-- An element lives in the base, so it fits at every rank. -/
instance HasRank.ghostMapElem (γ : GName) (dq : DFrac) (k : K) (v : V) :
    HasRank (ghostMapElem (H := H) γ dq k v : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A discarded fraction of an element is persistent. -/
instance ghostMapElem_persistent : Persistent (γ ↪◯MAP[k]{.discard} v : iProp B GF) := by
  unfold ghostMapElem; infer_instance

/-- Fractions of one element split and combine. -/
theorem ghostMapElem_op :
    (γ ↪◯MAP[k]{dq₁ • dq₂} v) ⊣⊢ ((γ ↪◯MAP[k]{dq₁} v) ∗ (γ ↪◯MAP[k]{dq₂} v) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ)
    (by rw [← HeapView.frag_op_eqv, Agree.idemp]))).trans ownNamed_op

/-- The owned fractions of an element are fractional. -/
instance ghostMapElem_fractional (γ : GName) (k : K) (v : V) :
    Fractional (fun q : Qp => (γ ↪◯MAP[k]{.own q} v : iProp B GF)) where
  fractional p q := ghostMapElem_op (dq₁ := .own p) (dq₂ := .own q)

/-- An owned fraction of an element, as a fractional proposition. -/
instance asFractional_ghostMapElem {ioΦ ioq : InOut} (γ : GName) (k : K) (v : V) (q : Qp) :
    AsFractional (γ ↪◯MAP[k]{.own q} v : iProp B GF) ioΦ (fun q => γ ↪◯MAP[k]{.own q} v) ioq
      q where
  as_fractional := .rfl
  as_fractional_fractional := ghostMapElem_fractional γ k v

/-- The fraction of an element is valid. -/
theorem ghostMapElem_valid : (γ ↪◯MAP[k]{dq} v) ⊢ (⌜✓ dq⌝ : iProp B GF) :=
  ownNamed_valid.trans <| pure_mono fun h => (HeapView.frag_valid_iff.mp h).1

/-- Two fractions of one element sum to a valid fraction and agree on its value. -/
theorem ghostMapElem_valid_2 :
    (γ ↪◯MAP[k]{dq₁} v₁) ∗ (γ ↪◯MAP[k]{dq₂} v₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝ : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h =>
    let ⟨hq, hv⟩ := HeapView.frag_op_valid_iff.mp h
    ⟨hq, congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp hv)⟩

/-- Two fractions of one element agree on its value. -/
theorem ghostMapElem_agree :
    (γ ↪◯MAP[k]{dq₁} v₁) ∗ (γ ↪◯MAP[k]{dq₂} v₂) ⊢ (⌜v₁ = v₂⌝ : iProp B GF) :=
  ghostMapElem_valid_2.trans <| pure_mono And.right

/-- Two fractions of one element combine, and agree on its value. -/
theorem ghostMapElem_combine :
    (γ ↪◯MAP[k]{dq₁} v₁) ∗ (γ ↪◯MAP[k]{dq₂} v₂) ⊢
      ((γ ↪◯MAP[k]{dq₁ • dq₂} v₁) ∗ ⌜v₁ = v₂⌝ : iProp B GF) := by
  refine (and_intro ghostMapElem_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  refine (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans (sep_mono_left ?_)
  exact ghostMapElem_op.2

/-- `icombine` on two fractions of one element gives the validity of their sum and the agreement
of their values. -/
instance combineSepGives_ghostMapElem :
    CombineSepGives (γ ↪◯MAP[k]{dq₁} v₁ : iProp B GF) (γ ↪◯MAP[k]{dq₂} v₂)
      iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := ghostMapElem_valid_2.trans persistently_pure.2

/-- `icombine` on two fractions of one element gives their sum, at the value of the first. -/
instance combineSepAs_ghostMapElem :
    CombineSepAs (γ ↪◯MAP[k]{dq₁} v₁ : iProp B GF) (γ ↪◯MAP[k]{dq₂} v₂)
      (γ ↪◯MAP[k]{dq₁ • dq₂} v₁) where
  combine_sep_as := ghostMapElem_combine.trans sep_elim_left

/-- Two elements whose fractions sum to an invalid one are at distinct keys. -/
theorem ghostMapElem_frac_ne (h : ¬✓ (dq₁ • dq₂)) :
    (γ ↪◯MAP[k₁]{dq₁} v₁) ∗ (γ ↪◯MAP[k₂]{dq₂} v₂) ⊢ (⌜k₁ ≠ k₂⌝ : iProp B GF) :=
  (BI.imp_intro (pure_elim_right fun e => by
    subst e
    exact ghostMapElem_valid_2.trans (pure_elim' fun hv => absurd hv.1 h))).trans pure_imp.2

/-- A whole element and another element are at distinct keys. -/
theorem ghostMapElem_ne :
    (γ ↪◯MAP[k₁] v₁) ∗ (γ ↪◯MAP[k₂]{dq} v₂) ⊢ (⌜k₁ ≠ k₂⌝ : iProp B GF) :=
  ghostMapElem_frac_ne fun hv => by
    have := DFrac.valid_own_op hv
    have : (1 : Qp).val = 1 := rfl
    grind

/-- A fraction of an element is discarded, and becomes persistent. -/
theorem ghostMapElem_persist :
    (γ ↪◯MAP[k]{dq} v) ⊢ (|==> γ ↪◯MAP[k]{.discard} v : iProp B GF) :=
  ownNamed_update HeapView.update_frag_discard

/-- A discarded fraction of an element gives back an owned one. -/
theorem ghostMapElem_unpersist :
    (γ ↪◯MAP[k]{.discard} v) ⊢ (|==> ∃ q, γ ↪◯MAP[k]{.own q} v : iProp B GF) :=
  (ownOf_updateV fun z hz =>
    GenMap.singleton_updateP_valid HeapView.update_frag_acquire z hz).trans <|
    bupd_mono <| exists_elim fun _ => pure_elim_left fun ⟨_, ⟨q, e⟩, ey⟩ => by
      subst ey e; exact exists_intro (Ψ := fun q => γ ↪◯MAP[k]{.own q} v) q

/-! ## The authority -/

/-- The authority lives in the base, so it fits at every rank. -/
instance HasRank.ghostMapAuth (γ : GName) (dq : DFrac) (m : H V) :
    HasRank (ghostMapAuth γ dq m : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed γ _

/-- A discarded fraction of the authority is persistent. -/
instance ghostMapAuth_persistent : Persistent (γ ↪●MAP{.discard} m : iProp B GF) := by
  unfold ghostMapAuth; infer_instance

/-- Fractions of the authority split and combine. -/
theorem ghostMapAuth_op :
    (γ ↪●MAP{dq₁ • dq₂} m) ⊣⊢ ((γ ↪●MAP{dq₁} m) ∗ (γ ↪●MAP{dq₂} m) : iProp B GF) :=
  (BIBase.BiEntails.of_eq (congrArg (ownBaseNamed γ) HeapView.auth_dfrac_op_eqv)).trans
    ownNamed_op

/-- The owned fractions of the authority are fractional. -/
instance ghostMapAuth_fractional (γ : GName) (m : H V) :
    Fractional (fun q : Qp => (γ ↪●MAP{.own q} m : iProp B GF)) where
  fractional p q := ghostMapAuth_op (dq₁ := .own p) (dq₂ := .own q)

/-- An owned fraction of the authority, as a fractional proposition. -/
instance asFractional_ghostMapAuth {ioΦ ioq : InOut} (γ : GName) (m : H V) (q : Qp) :
    AsFractional (γ ↪●MAP{.own q} m : iProp B GF) ioΦ (fun q => γ ↪●MAP{.own q} m) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghostMapAuth_fractional γ m

/-- A ghost map with no key, at a fresh name. -/
theorem ghostMap_alloc_empty : ⊢ (|==> ∃ γ, γ ↪●MAP (∅ : H V) : iProp B GF) :=
  ownNamed_alloc fun _ => HeapView.auth_valid_iff.mpr DFrac.valid_own_one

/-- The fraction of the authority is valid. -/
theorem ghostMapAuth_valid : (γ ↪●MAP{dq} m) ⊢ (⌜✓ dq⌝ : iProp B GF) :=
  ownNamed_valid.trans <| pure_mono HeapView.auth_valid_iff.mp

/-- Two fractions of the authority sum to a valid fraction and agree on the map. -/
theorem ghostMapAuth_valid_2 :
    (γ ↪●MAP{dq₁} m₁) ∗ (γ ↪●MAP{dq₂} m₂) ⊢ (⌜✓ (dq₁ • dq₂) ∧ m₁ = m₂⌝ : iProp B GF) :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h =>
    let ⟨hq, hm⟩ := HeapView.auth_op_auth_valid_iff.mp h
    ⟨hq, LawfulPartialMap.equiv_iff_eq.mp fun k =>
      Option.map_injective (fun _ _ e => DiscreteO.eqv_inj (Agree.toAgree_inj e))
        (by simpa only [LawfulPartialMap.get?_map] using congrArg (get? · k) hm)⟩

/-- Two fractions of the authority agree on the map. -/
theorem ghostMapAuth_agree :
    (γ ↪●MAP{dq₁} m₁) ∗ (γ ↪●MAP{dq₂} m₂) ⊢ (⌜m₁ = m₂⌝ : iProp B GF) :=
  ghostMapAuth_valid_2.trans <| pure_mono And.right

/-- A fraction of the authority is discarded, and becomes persistent. -/
theorem ghostMapAuth_persist : (γ ↪●MAP{dq} m) ⊢ (|==> γ ↪●MAP{.discard} m : iProp B GF) :=
  ownNamed_update HeapView.auth_dfrac_discard

/-- A discarded fraction of the authority gives back an owned one. -/
theorem ghostMapAuth_unpersist :
    (γ ↪●MAP{.discard} m) ⊢ (|==> ∃ q, γ ↪●MAP{.own q} m : iProp B GF) :=
  (ownOf_updateV fun z hz =>
    GenMap.singleton_updateP_valid HeapView.auth_dfrac_acquire z hz).trans <|
    bupd_mono <| exists_elim fun _ => pure_elim_left fun ⟨_, ⟨q, e⟩, ey⟩ => by
      subst ey e; exact exists_intro (Ψ := fun q => γ ↪●MAP{.own q} m) q

/-! ## The authority and the elements -/

/-- An element is in the map. -/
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

/-- `icombine` on the authority and an element gives that the element is in the map. -/
instance combineSepGives_ghostMapAuth_ghostMapElem :
    CombineSepGives (γ ↪●MAP{dq} m : iProp B GF) (γ ↪◯MAP[k]{dq₂} v)
      iprop(⌜get? m k = some v⌝) where
  combine_sep_gives := ghostMap_lookup.trans persistently_pure.2

/-- `icombine` on an element and the authority gives that the element is in the map. -/
instance combineSepGives_ghostMapElem_ghostMapAuth :
    CombineSepGives (γ ↪◯MAP[k]{dq₂} v : iProp B GF) (γ ↪●MAP{dq} m)
      iprop(⌜get? m k = some v⌝) where
  combine_sep_gives := sep_comm.1.trans <| ghostMap_lookup.trans persistently_pure.2

/-- The whole authority inserts a key that the map does not have, with the whole element. -/
theorem ghostMap_insert (k : K) (v : V) (h : get? m k = none) :
    (γ ↪●MAP m) ⊢ (iprop(|==> ((γ ↪●MAP Std.insert m k v) ∗ γ ↪◯MAP[k] v)) : iProp B GF) := by
  have hu := HeapView.update_one_alloc (dq := DFrac.own 1) (k := k) (v1 := toAgree ⟨v⟩)
    (m1 := Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
    (by rw [LawfulPartialMap.get?_map, h]; rfl) DFrac.valid_own_one Agree.toAgree_valid
  rw [← LawfulPartialMap.map_insert] at hu
  exact (ownNamed_update hu).trans (bupd_mono ownNamed_op.1)

/-- The whole authority inserts a key that the map does not have, with a persistent element. -/
theorem ghostMap_insert_persist (k : K) (v : V) (h : get? m k = none) :
    (γ ↪●MAP m) ⊢
      (iprop(|==> ((γ ↪●MAP Std.insert m k v) ∗ γ ↪◯MAP[k]{.discard} v)) : iProp B GF) :=
  (ghostMap_insert k v h).trans <| (bupd_mono (sep_mono_right ghostMapElem_persist)).trans <|
    (bupd_mono bupd_frame_left).trans bupd_trans

/-- The whole authority and the whole element of a key delete the key. -/
theorem ghostMap_delete :
    (γ ↪●MAP m) ∗ (γ ↪◯MAP[k] v) ⊢ (|==> γ ↪●MAP Std.delete m k : iProp B GF) := by
  have hu := HeapView.update_one_delete (k := k) (v1 := toAgree (⟨v⟩ : DiscreteO V))
    (m1 := Std.PartialMap.map (fun v : V => toAgree (⟨v⟩ : DiscreteO V)) m)
  rw [← LawfulPartialMap.map_delete] at hu
  exact ownNamed_op.2.trans (ownNamed_update hu)

/-- The whole authority and the whole element of a key write its value. -/
theorem ghostMap_update (w : V) :
    (γ ↪●MAP m) ∗ (γ ↪◯MAP[k] v) ⊢
      (iprop(|==> ((γ ↪●MAP Std.insert m k w) ∗ γ ↪◯MAP[k] w)) : iProp B GF) := by
  refine ghostMap_delete.trans <| (bupd_mono (ghostMap_insert k w
    (LawfulPartialMap.get?_delete_eq rfl))).trans <| bupd_trans.trans ?_
  rw [LawfulPartialMap.insert_delete]

end NoStepIndex

end
