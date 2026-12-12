/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostMap
public import Iris.Algebra.ReservationMap
public import Iris.Std.HeapInstances
public import Iris.Std.Namespaces

/-! # The generalized heap

The points-to connective `l ↦{dq} v`, the state interpretation `genHeapInterp σ`, and the meta
data of locations (`metaToken l E`, `metaInfo l N x`), over two ghost maps and a reservation map
per location of a `genHeapGS L V G H` signature. Names and statements are those of Iris-Lean's
`Iris/BI/Lib/GenHeap.lean`, over `IProp I (GRes G) F`; the instance of `genHeapGS` is named `GH`
(`G` is the ghost signature). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.Std Iris.Algebra ORA BI ProofMode NoStepIndex Ghost

universe u

/-- The partial maps inside the reservation map of one location. -/
abbrev MetaResMap (x : Sort _) : Sort _ := Std.ExtTreeMap Pos x compare

/-- The camera of the meta data of one location. -/
abbrev MetaUR : Sort _ := ReservationMap (Agree (DiscreteO Pos)) MetaResMap

/-- The cameras of a generalized heap are in the signature `G`. -/
class genHeapPreS (L V : Type _) (G : GSig.{u}) (H : outParam <| Type _ → Type _)
    [Std.LawfulFiniteMap H L] where
  heap : GhostMapG G L V H
  metaInfo : GhostMapG G L GName H
  metaData : ElemG G MetaUR

attribute [reducible, instance] genHeapPreS.heap
attribute [reducible, instance] genHeapPreS.metaInfo
attribute [reducible, instance] genHeapPreS.metaData

/-- A generalized heap: its cameras and the ghost names of its two maps. -/
class genHeapGS
    (L V : outParam <| Type _) (G : outParam <| GSig.{u})
    (H : outParam <| Type _ → Type _) [Std.LawfulFiniteMap H L]
    extends genHeapPreS L V G H where
  heapName : GName
  metaName : GName

section definitions

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
  {L V : Type _}
variable {H : outParam <| Type _ → Type _} [Std.LawfulFiniteMap H L]
variable [GH : genHeapGS L V G H]

open Std.FiniteMap Std.PartialMap genHeapGS

/-- The state interpretation: the value map `σ`, and a map of ghost names for the meta data
whose domain is in that of `σ`. -/
def genHeapInterp (σ : H V) : IProp I (GRes G) F := iprop%
  ∃ m : H GName, ⌜∀ k, dom m k → dom σ k⌝ ∗ (heapName ↪●MAP σ) ∗ (metaName ↪●MAP m)

/-- The fraction `dq` of the location `l`, which holds `v`. -/
def pointsTo (l : L) (dq : DFrac) (v : V) : IProp I (GRes G) F := heapName ↪◯MAP[l]{dq} v

notation:50 l:50 " ↦{" dq "} " v:50 => pointsTo l dq v
notation:50 l:50 " ↦ " v:50 => pointsTo l (DFrac.own 1) v

/-- No meta data has been associated with the namespaces of `E` at `l`. -/
def metaToken (l : L) (E : CoPset) : IProp I (GRes G) F := iprop%
  ∃ γm, (metaName ↪◯MAP[l]{.discard} γm) ∗
    iOwn (E := genHeapPreS.metaData (L := L) (V := V)) γm (ReservationMap.mkToken E)

/-- The meta data `x` has been associated with the namespace `N` at `l`. -/
def metaInfo {A : Type _} [Pos.Countable A] (l : L) (N : Namespace) (x : A) :
    IProp I (GRes G) F := iprop%
  ∃ γm, (metaName ↪◯MAP[l]{.discard} γm) ∗
    iOwn (E := genHeapPreS.metaData (L := L) (V := V)) γm
      (.singleton (CoPset.pick (↑N)) (toAgree ⟨Pos.Countable.encode x⟩))

end definitions

section lemmas

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
variable {L V : Type _} {H : outParam <| Type _ → Type _} [Std.LawfulFiniteMap H L]
variable [genHeapGS L V G H]

open genHeapGS Std.PartialMap Std.FiniteMap

/-! ### General properties of `pointsTo` -/

variable {l : L} {dq dq₁ dq₂ : DFrac} {v v₁ v₂ : V} {q : Qp} {ioΦ ioq : InOut}

instance instFractionalPointsTo :
    Fractional (PROP := IProp I (GRes G) F) (l ↦{.own ·} v) :=
  inferInstanceAs (Fractional (PROP := IProp I (GRes G) F) (heapName ↪◯MAP[l]{.own ·} v))

instance instAsFractionalPointsTo :
    AsFractional (PROP := IProp I (GRes G) F) (l ↦{.own q} v) ioΦ (l ↦{.own ·} v) ioq q :=
  inferInstanceAs (AsFractional (PROP := IProp I (GRes G) F) (heapName ↪◯MAP[l]{.own q} v) ioΦ
    (heapName ↪◯MAP[l]{.own ·} v) ioq q)

theorem pointsTo_cmraValid : l ↦{dq} v ⊢@{IProp I (GRes G) F} ⌜✓ dq⌝ := by
  unfold pointsTo
  iintro H
  ihave %_ := ghost_map_elem_valid $$ H
  itrivial

theorem pointsTo_op_cmraValid :
    l ↦{dq₁} v₁ ∗ l ↦{dq₂} v₂ ⊢@{IProp I (GRes G) F} ⌜✓ (dq₁ • dq₂)⌝ ∧ ⌜v₁ = v₂⌝ := by
  unfold pointsTo
  iintro H
  ihave %_ := ghost_map_elem_valid_2 $$ H
  itrivial

theorem pointsTo_agree : l ↦{dq₁} v₁ ∗ l ↦{dq₂} v₂ ⊢@{IProp I (GRes G) F} ⌜v₁ = v₂⌝ := by
  unfold pointsTo
  iapply ghost_map_elem_agree

instance instCombineSepGivesPointsTo (l : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    CombineSepGives (PROP := IProp I (GRes G) F) (l ↦{dq₁} v₁) (l ↦{dq₂} v₂)
      iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) :=
  inferInstanceAs (CombineSepGives (PROP := IProp I (GRes G) F) (heapName ↪◯MAP[l]{dq₁} v₁)
    (heapName ↪◯MAP[l]{dq₂} v₂) _)

theorem pointsTo_combine :
    l ↦{dq₁} v₁ ∗ l ↦{dq₂} v₂ ⊢@{IProp I (GRes G) F} l ↦{dq₁ • dq₂} v₁ ∗ ⌜v₁ = v₂⌝ := by
  unfold pointsTo
  iintro ⟨H₁, H₂⟩
  iapply ghost_map_elem_combine $$ H₁ H₂

/-- Lower priority than `combineSepAsFractional`, which applies for `DFrac.own`. -/
instance (priority := default - 15) instCombineSepAsPointsTo
    (l : L) (dq₁ dq₂ : DFrac) (v₁ v₂ : V) :
    CombineSepAs (PROP := IProp I (GRes G) F) (l ↦{dq₁} v₁) (l ↦{dq₂} v₂) (l ↦{dq₁ • dq₂} v₁) :=
  inferInstanceAs (CombineSepAs (PROP := IProp I (GRes G) F) (heapName ↪◯MAP[l]{dq₁} v₁)
    (heapName ↪◯MAP[l]{dq₂} v₂) _)

theorem pointsTo_frac_ne {l₁ l₂ : L} {dq₁ dq₂ : DFrac} {v₁ v₂ : V}
    (Hk : ¬ ✓ (dq₁ • dq₂)) :
    ⊢@{IProp I (GRes G) F} l₁ ↦{dq₁} v₁ -∗ l₂ ↦{dq₂} v₂ -∗ ⌜l₁ ≠ l₂⌝ := by
  unfold pointsTo
  iapply ghost_map_elem_frac_ne (Hk := Hk)

theorem pointsTo_ne {l₁ l₂ : L} {dq₂ : DFrac} {v₁ v₂ : V} :
    ⊢@{IProp I (GRes G) F} l₁ ↦ v₁ -∗ l₂ ↦{dq₂} v₂ -∗ ⌜l₁ ≠ l₂⌝ := by
  unfold pointsTo
  iapply ghost_map_elem_ne

/-- Make a points-to read-only. -/
theorem pointsTo_persist {l : L} {dq : DFrac} {v : V} :
    ⊢@{IProp I (GRes G) F} l ↦{dq} v ==∗ l ↦{.discard} v := by
  unfold pointsTo
  iapply ghost_map_elem_persist

/-- Recover fractional ownership of a read-only points-to. -/
theorem pointsTo_unpersist {l : L} {v : V} :
    ⊢@{IProp I (GRes G) F} l ↦{.discard} v ==∗ ∃ q, l ↦{.own q} v := by
  unfold pointsTo
  iapply ghost_map_elem_unpersist

instance instPersistentPointsTo (l : L) (v : V) :
    BI.Persistent (PROP := IProp I (GRes G) F) (l ↦{.discard} v) := by
  unfold pointsTo
  infer_instance

/-! ### Framing support -/

instance (priority := high) instFramePointsTo (p : Bool) (l : L) (v : V) (q₁ q₂ r : Qp)
    [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp I (GRes G) F) p (l ↦{.own q₁} v) (l ↦{.own q₂} v) (l ↦{.own r} v) :=
  frame_fractional (l ↦{.own ·} v) q₁ q₂ r

/-! ### General properties of `metaInfo` and `metaToken` -/

instance instPersistentMeta {A : Type _} [Pos.Countable A] (l : L) (N : Namespace) (x : A) :
    BI.Persistent (PROP := IProp I (GRes G) F) (metaInfo l N x) := by
  unfold metaInfo
  refine @BI.exists_persistent _ _ _ _ ?_
  intro γm
  infer_instance

theorem metaToken_union_1 {l : L} {E1 E2 : CoPset} (he : E1 ## E2) :
    metaToken l (E1 ∪ E2) ⊢@{IProp I (GRes G) F} metaToken l E1 ∗ metaToken l E2 := by
  unfold metaToken
  iintro ⟨%γm, #Hγm, Hm⟩
  icases (congrArg (iOwn _) (ReservationMap.token_union he).symm) $$ Hm with Hm
  icases Hm with ⟨Hm1, Hm2⟩
  isplitl [Hm1]
  · iexists γm
    iframe Hγm Hm1
  · iexists γm
    iframe Hγm Hm2

theorem metaToken_union_2 {l : L} {E1 E2 : CoPset} :
    ⊢@{IProp I (GRes G) F} metaToken l E1 -∗ metaToken l E2 -∗ metaToken l (E1 ∪ E2) := by
  unfold metaToken
  iintro ⟨%γm1, #Hγm1, Hm1⟩ ⟨%γm2, #Hγm2, Hm2⟩
  icombine Hγm1 Hγm2 gives ⟨%_, %Heq⟩
  subst Heq
  icombine Hm1 Hm2 gives %Hvalid
  have hdisj : E1 ## E2 := ReservationMap.valid_token_op_iff_disj.mp Hvalid
  iexists γm1
  iframe Hγm1
  iapply (congrArg (iOwn _) (ReservationMap.token_union hdisj))
  iapply iOwn_op
  iframe

theorem metaToken_union {l : L} {E1 E2 : CoPset} (he : E1 ## E2) :
    metaToken l (E1 ∪ E2) ⊣⊢@{IProp I (GRes G) F} metaToken l E1 ∗ metaToken l E2 := by
  refine ⟨metaToken_union_1 he, ?_⟩
  iintro ⟨H1, H2⟩
  iapply metaToken_union_2 $$ H1 H2

theorem metaToken_valid_2 {l : L} {E1 E2 : CoPset} :
    ⊢@{IProp I (GRes G) F} metaToken l E1 -∗ metaToken l E2 -∗ ⌜E1 ## E2⌝ := by
  unfold metaToken
  iintro ⟨%γm1, #Hγm1, Hm1⟩ ⟨%γm2, #Hγm2, Hm2⟩
  icombine Hγm1 Hγm2 gives ⟨%_, %Heq⟩
  subst Heq
  icombine Hm1 Hm2 gives %Hvalid
  ipureintro
  exact ReservationMap.valid_token_op_iff_disj.mp Hvalid

instance instCombineSepGivesMetaToken (l : L) (E1 E2 : CoPset) :
    CombineSepGives (PROP := IProp I (GRes G) F) (metaToken l E1) (metaToken l E2)
      iprop(⌜E1 ## E2⌝) where
  combine_sep_gives := by
    iintro ⟨H1, H2⟩
    icases metaToken_valid_2 $$ H1 H2 with %H
    itrivial

theorem metaToken_ne {l₁ l₂ : L} {E : CoPset} (HE : E ≠ ∅) :
    ⊢@{IProp I (GRes G) F} metaToken l₁ ⊤ -∗ metaToken l₂ E -∗ ⌜l₁ ≠ l₂⌝ := by
  iintro H1 H2
  iintro %heq; subst heq
  icases metaToken_valid_2 $$ H1 H2 with %Hdisj
  ipureintro
  refine HE ?_
  ext p
  exact ⟨fun hp => (Hdisj p ⟨CoPset.mem_full, hp⟩).elim, fun hp => (CoPset.mem_empty hp).elim⟩

theorem metaToken_difference {l : L} {E1 E2 : CoPset} (he : E1 ⊆ E2) :
    metaToken l E2 ⊣⊢@{IProp I (GRes G) F} metaToken l E1 ∗ metaToken l (E2 \ E1) := by
  have heq : E1 ∪ (E2 \ E1) = E2 := LawfulSet.subset_union_diff he
  refine .trans (.of_eq ?_) (metaToken_union (l := l) LawfulSet.disjoint_diff_right)
  rw [heq]

theorem meta_agree {A : Type _} [Pos.Countable A] {l : L} {N : Namespace} {x1 x2 : A} :
    ⊢@{IProp I (GRes G) F} metaInfo l N x1 -∗ metaInfo l N x2 -∗ ⌜x1 = x2⌝ := by
  unfold metaInfo
  iintro ⟨%γm1, #Hγm1, Hm1⟩ ⟨%γm2, #Hγm2, Hm2⟩
  icombine Hγm1 Hγm2 gives ⟨%_, %Heq⟩
  subst Heq
  icombine Hm1 Hm2 gives %Hvalid
  ipureintro
  rw [(ReservationMap.singleton_op _ _ _).symm
    , ReservationMap.valid_singleton, toAgree_op_valid_iff_eq] at Hvalid
  exact Pos.encode_inj (DiscreteO.eqv_inj Hvalid)

theorem meta_set {A : Type _} [Pos.Countable A] {l : L} {E : CoPset} {N : Namespace} (x : A)
    (he : (↑N : CoPset) ⊆ E) : (metaToken l E : IProp I (GRes G) F) ==∗ metaInfo l N x := by
  unfold metaToken metaInfo
  iintro ⟨%γm, #Hγm, Hm⟩
  imod iOwn_update (ReservationMap.alloc (a := toAgree (⟨Pos.Countable.encode x⟩ : DiscreteO Pos))
    (he _ (coPpick_nclose N)) Agree.toAgree_valid) $$ Hm with Hm
  imodintro
  iexists γm
  iframe Hγm Hm

theorem meta_metaToken_valid {A : Type _} [Pos.Countable A] {l : L} {N : Namespace} {x : A}
    {E : CoPset} :
    ⊢@{IProp I (GRes G) F} metaInfo l N x -∗ metaToken l E -∗ ⌜¬ (↑N : CoPset) ⊆ E⌝ := by
  unfold metaInfo metaToken
  iintro ⟨%γm1, #Hγm1, Hm1⟩ ⟨%γm2, #Hγm2, Hm2⟩
  icombine Hγm1 Hγm2 gives ⟨%_, %heq⟩
  subst heq
  icombine Hm1 Hm2 gives %Hvalid
  ipureintro
  intro hsub
  cases ReservationMap.disj_of_valid_data_op_token _ E Hvalid (CoPset.pick (↑N)) with
  | inl hnone =>
    rw [LawfulPartialMap.get?_singleton_eq rfl] at hnone
    cases hnone
  | inr hnin => exact hnin (hsub _ (coPpick_nclose N))

theorem meta_metaToken_valid' {A : Type _} [Pos.Countable A] {l : L} {N : Namespace} {x : A}
    {E : CoPset} (he : (↑N : CoPset) ⊆ E) :
    ⊢@{IProp I (GRes G) F} metaInfo l N x -∗ metaToken l E -∗ False := by
  iintro H1 H2
  icases meta_metaToken_valid $$ H1 H2 with %hnot
  exact (hnot he).elim

instance instCombineSepGivesMetaMetaToken1 {A : Type _} [Pos.Countable A]
    (l : L) (N : Namespace) (x : A) (E : CoPset) :
    CombineSepGives (PROP := IProp I (GRes G) F) (metaInfo l N x) (metaToken l E)
      iprop(⌜¬ (↑N : CoPset) ⊆ E⌝) where
  combine_sep_gives := by
    iintro ⟨H1, H2⟩
    icases meta_metaToken_valid $$ H1 H2 with %H
    itrivial

instance instCombineSepGivesMetaMetaToken2 {A : Type _} [Pos.Countable A]
    (l : L) (N : Namespace) (x : A) (E : CoPset) :
    CombineSepGives (PROP := IProp I (GRes G) F) (metaToken l E) (metaInfo l N x)
      iprop(⌜¬ (↑N : CoPset) ⊆ E⌝) where
  combine_sep_gives := by
    iintro ⟨H1, H2⟩
    icases meta_metaToken_valid $$ H2 H1 with %H
    itrivial

/-! ### Update lemmas -/

section updateLemmas

/-- The state interpretation transports along a pointwise equivalence of the value heap. -/
theorem genHeapInterp_eqv {σ₁ σ₂ : H V} (h : σ₁ ≡ₘ σ₂) :
    genHeapInterp σ₁ ⊢@{IProp I (GRes G) F} genHeapInterp σ₂ := equiv_iff_eq.mp h ▸ .rfl

theorem genHeap_alloc [DecidableEq L] {σ : H V} {l : L} {v : V} (Hσl : get? σ l = .none) :
    genHeapInterp σ ⊢@{IProp I (GRes G) F}
      |==> (genHeapInterp (insert σ l v) ∗ l ↦ v ∗ metaToken l ⊤) := by
  unfold genHeapInterp pointsTo metaToken
  iintro ⟨%m, %Hdom, Hσ, Hm⟩
  have Hml : get? m l = .none := by
    rcases h : get? m l with _ | _
    · rfl
    · exact absurd (Hdom l (by simp [dom, h])) (by simp [dom, Hσl])
  imod ghost_map_insert l v Hσl $$ Hσ with ⟨Hσ, Hl⟩
  imod (iOwn_alloc (E := genHeapPreS.metaData L V)
    (ReservationMap.mkToken ⊤) ReservationMap.valid_token) with ⟨%γm, Hγm⟩
  imod ghost_map_insert_persist l γm Hml $$ Hm with ⟨Hm, Hlm⟩
  imodintro
  iframe Hl
  isplitl [Hσ Hm]
  · iexists (insert m l γm)
    iframe
    ipureintro
    exact fun k hk =>
      LawfulPartialMap.dom_insert_iff.mpr <|
        (LawfulPartialMap.dom_insert_iff.mp hk).imp_right (Hdom k)
  iexists γm; iframe Hlm Hγm

theorem genHeap_alloc_big [DecidableEq L] (σ' σ : H V) (Hdisj : σ' ##ₘ σ) :
    genHeapInterp σ ⊢@{IProp I (GRes G) F} |==>
      (genHeapInterp (σ' ∪ σ) ∗ ([∗map] l↦v ∈ σ', l ↦ v) ∗
        ([∗map] l↦_v ∈ σ', metaToken l ⊤)) := by
  revert σ Hdisj
  induction σ' using LawfulFiniteMap.induction_on with
  | hemp =>
    intro σ _
    iintro Hσ
    imodintro
    isplitl [Hσ]
    · iapply genHeapInterp_eqv (equiv_iff_eq.mpr LawfulPartialMap.union_empty_left.symm) $$ Hσ
    isplit <;> (iapply BigSepM.bigSepM_empty; itrivial)
  | hins l v σ'' Hl IH =>
    intro σ Hdisj
    obtain ⟨Hσl, Hdisj'⟩ := (LawfulPartialMap.disjoint_insert_left_iff Hl).mp Hdisj
    have Hunion_l : get? (σ'' ∪ σ) l = .none :=
      LawfulPartialMap.get?_union_none.mpr ⟨Hl, Hσl⟩
    iintro Hσ
    imod IH σ Hdisj' $$ Hσ with ⟨Hint, Hpts, Htok⟩
    imod genHeap_alloc Hunion_l $$ Hint with ⟨Hint', Hl_pts, Hl_tok⟩
    imodintro
    isplitl [Hint']
    · iapply genHeapInterp_eqv (equiv_iff_eq.mpr LawfulPartialMap.union_insert_left) $$ Hint'
    isplitl [Hl_pts Hpts]
    · iapply (BigSepM.bigSepM_insert Hl) $$ [$Hpts $Hl_pts]
    iapply (BigSepM.bigSepM_insert (Φ := fun l _ => iprop(metaToken l ⊤)) Hl) $$ [$Hl_tok $Htok]

theorem genHeap_valid {σ : H V} {l : L} {dq : DFrac} {v : V} :
    (genHeapInterp σ : IProp I (GRes G) F) ∗ l ↦{dq} v ==∗ ⌜get? σ l = .some v⌝ := by
  unfold genHeapInterp pointsTo
  iintro ⟨⟨%m, -, Hσ, -⟩, Hl⟩
  iapply ghost_map_lookup $$ Hσ Hl

theorem genHeap_update [DecidableEq L] {σ : H V} {l : L} {v₁ v₂ : V} :
    (genHeapInterp σ : IProp I (GRes G) F) ∗ l ↦ v₁ ==∗
      genHeapInterp (insert σ l v₂) ∗ l ↦ v₂ := by
  unfold genHeapInterp pointsTo
  iintro ⟨⟨%m, %Hdom, Hσ, Hm⟩, Hl⟩
  imod ghost_map_update v₂ $$ Hσ Hl with ⟨Hσ, Hl⟩
  imodintro
  iframe Hl
  iexists m
  iframe
  ipureintro
  exact fun k hk => LawfulPartialMap.dom_insert_iff.mpr (.inr (Hdom k hk))

end updateLemmas

/-! ### Ranks -/

/-- A points-to has the least rank. -/
instance HasRank.genHeap_pointsTo (l : L) (dq : DFrac) (v : V) :
    HasRank (Lantana.pointsTo l dq v : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.pointsTo; infer_instance

/-- The state interpretation has the least rank. -/
instance HasRank.genHeapInterp (σ : H V) :
    HasRank (Lantana.genHeapInterp σ : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.genHeapInterp; infer_instance

/-- A meta token has the least rank. -/
instance HasRank.metaToken (l : L) (E : CoPset) :
    HasRank (Lantana.metaToken l E : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.metaToken; infer_instance

/-- Meta data has the least rank. -/
instance HasRank.metaInfo {A : Type _} [Pos.Countable A] (l : L) (N : Namespace) (x : A) :
    HasRank (Lantana.metaInfo l N x : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.metaInfo; infer_instance

end lemmas

/-! ### Initialization lemmas -/

section init

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
variable {L V : Type _} {H : Type _ → Type _} [Std.LawfulFiniteMap H L]

open Std.PartialMap Std.FiniteMap

/-- A generalized heap from its cameras and an initial heap, with the ghost names explicit. -/
theorem genHeap_init_names [DecidableEq L] [genHeapPreS L V G H] (σ : H V) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γh γm : GName,
      genHeapInterp (GH := (⟨γh, γm⟩ : genHeapGS L V G H)) σ ∗
      ([∗map] l ↦ v ∈ σ,
        pointsTo (GH := (⟨γh, γm⟩ : genHeapGS L V G H)) l (.own 1) v) ∗
      ([∗map] l ↦ _v ∈ σ,
        metaToken (GH := (⟨γh, γm⟩ : genHeapGS L V G H)) l ⊤) := by
  imod (ghost_map_alloc_empty (K := L) (V := V)) with ⟨%γh, Hh⟩
  imod (ghost_map_alloc_empty (K := L) (V := GName)) with ⟨%γm, Hm⟩
  letI GH : genHeapGS L V G H := ⟨γh, γm⟩
  ihave Hinterp0 : genHeapInterp (GH := GH) ∅ $$ [Hh Hm]
  · unfold genHeapInterp
    iexists (∅ : H GName)
    isplitr
    · ipureintro
      intro k hk
      simp [dom, LawfulPartialMap.get?_empty] at hk
    iframe Hh Hm
  imod genHeap_alloc_big σ ∅ (LawfulPartialMap.disjoint_empty_right _) $$ Hinterp0
    with ⟨Hinterp, Hpts, Htok⟩
  imodintro
  iexists γh, γm
  iframe Hpts Htok
  iapply genHeapInterp_eqv (equiv_iff_eq.mpr LawfulPartialMap.union_empty_right) $$ Hinterp

/-- A generalized heap from its cameras and an initial heap. -/
theorem genHeap_init [DecidableEq L] [genHeapPreS L V G H] (σ : H V) :
    ⊢@{IProp I (GRes G) F} |==> ∃ GH : genHeapGS L V G H,
      genHeapInterp (GH := GH) σ ∗
      ([∗map] l ↦ v ∈ σ, pointsTo (GH := GH) l (.own 1) v) ∗
      ([∗map] l ↦ _v ∈ σ, metaToken (GH := GH) l ⊤) := by
  imod genHeap_init_names σ with ⟨%γh, %γm, H⟩
  imodintro
  iexists (⟨γh, γm⟩ : genHeapGS L V G H)
  iexact H

end init

end Lantana

end
