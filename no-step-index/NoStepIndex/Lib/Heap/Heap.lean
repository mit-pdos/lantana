module

public import Iris.Algebra.HeapView
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import NoStepIndex.IProp
public import NoStepIndex.Model.Ghost.Base

/-! # The heap

Iris-Lean's heap (`Iris.BI.Lib.GenHeap`) in the base, at `iProp B GF`. The algebra is Iris-Lean's
view of a finite map of agreements, `HeapView Loc (Agree (DiscreteO Val)) H` (`HeapR Loc Val H`),
that of a ghost map (`GhostMapR`), with no ghost name: the base has the heap when the algebra is a
component of it (`HeapIn Loc Val H B`), a class, so that the types of the locations, of the values
and of the finite maps are read off the base. The heap interpretation owns the whole authority at
the heap `σ : H Val` (`heapInterp σ`), and a points-to assertion the fraction `dq` of the location
`l`, which holds `v` (`pointsTo l dq v`): an owned fraction `DFrac.own q`, or the discarded one
`DFrac.discard`, which is persistent. Every law is a law of the view: lookup at any fraction,
validity and agreement, split and combine, persistence, and the update and the allocation of a
location or of the locations of a finite map. Everything lives in the base, so it fits at every
rank and has the rank `Rank.zero`. The section on initial resources gives those of a run: a valid
base that owns the heap interpretation of `σ` and the whole points-to assertions of a list of
distinct locations at their contents in `σ` (`heapInit`, `ownBase_heapInit`, `exists_heap_init`).
The notation `l ↦{dq} v` is HeapLang's (`HeapLang/Basic.lean`), whose values are optional.

Not ported: the instances `Timeless` (the logic has no later), and the meta data of a location
(`metaToken`, `metaInfo`).

## Main statements
`pointsTo_lookup`, `heap_update`, `heap_alloc`, `heap_alloc_big`, `pointsTo_valid_2`,
`pointsTo_persist`, `pointsTo_unpersist`, `exists_heap_init` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Algebra ORA
open scoped Iris.Std.PartialMap
open Ordinals (Ordinal)

/-! ## The heap algebra in the base -/

/-- The heap algebra of the locations `Loc` and the values `Val`, whose finite maps are of type
`H`: Iris-Lean's view of a finite map of agreements, with fractions of its authority and of its
locations. -/
abbrev HeapR (Loc Val : Type) (H : Type → Type) [LawfulFiniteMap H Loc] : Type :=
  HeapView Loc (Agree (DiscreteO Val)) H

/-- The base `B` has a heap: the heap algebra `HeapR Loc Val H` is a component of it. The types of
the locations, of the values and of the finite maps are read off `B` (Iris-Lean's `genHeapGS`, a
class of the ghost names of the heap). -/
class HeapIn (Loc Val : outParam Type) (H : outParam (Type → Type)) [LawfulFiniteMap H Loc]
    (B : Type) [UCMRA B] extends Component (HeapR Loc Val H) B

namespace HeapIn

variable {Loc Val : Type} {H : Type → Type} [LawfulFiniteMap H Loc] {B₁ B₂ : Type} [UCMRA B₁]
  [UCMRA B₂]

/-- The heap algebra has a heap. -/
instance refl : HeapIn Loc Val H (HeapR Loc Val H) := { toComponent := Component.refl }

/-- A product has a heap when its left factor has. -/
instance left [HeapIn Loc Val H B₁] : HeapIn Loc Val H (B₁ × B₂) :=
  { toComponent := Component.left }

/-- A product has a heap when its right factor has. -/
instance right [HeapIn Loc Val H B₂] : HeapIn Loc Val H (B₁ × B₂) :=
  { toComponent := Component.right }

end HeapIn

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {Loc Val : Type}
  {H : Type → Type} [LawfulFiniteMap H Loc] [HeapIn Loc Val H B]

/-! ## The heap interpretation and the points-to assertions -/

/-- The physical heap is `σ`: the whole authority of the heap algebra at `σ` (Iris-Lean's
`genHeapInterp`). -/
def heapInterp (σ : H Val) : iProp B GF :=
  ownBaseIn (HeapView.Auth (.own 1) (Std.PartialMap.map (fun v => toAgree ⟨v⟩) σ) : HeapR Loc Val H)

/-- The fraction `dq` of the location `l`, which holds `v`: a fragment of the heap algebra
(Iris-Lean's `pointsTo`). -/
def pointsTo (l : Loc) (dq : DFrac) (v : Val) : iProp B GF :=
  ownBaseIn (HeapView.Frag l dq (toAgree ⟨v⟩) : HeapR Loc Val H)

/-! ## The points-to assertions -/

section PointsTo

variable {l l₁ l₂ : Loc} {dq dq₁ dq₂ : DFrac} {q q₁ q₂ : Qp} {v v₁ v₂ : Val}

/-- A discarded fraction of a location is persistent (Iris-Lean's `instPersistentPointsTo`). -/
instance pointsTo_persistent : Persistent (pointsTo l .discard v : iProp B GF) := by
  unfold pointsTo; infer_instance

/-- Fractions of one location split and combine. -/
theorem pointsTo_op :
    (pointsTo l (dq₁ • dq₂) v : iProp B GF) ⊣⊢ pointsTo l dq₁ v ∗ pointsTo l dq₂ v :=
  (BIBase.BiEntails.of_eq (congrArg ownBaseIn
    (by rw [← HeapView.frag_op_eqv, Agree.idemp]))).trans ownOf_op

/-- The owned fractions of a location are fractional (Iris-Lean's `instFractionalPointsTo`). -/
instance pointsTo_fractional (l : Loc) (v : Val) :
    Fractional (fun q : Qp => (pointsTo l (.own q) v : iProp B GF)) where
  fractional p q := pointsTo_op (dq₁ := .own p) (dq₂ := .own q)

/-- An owned fraction of a location, as a fractional proposition (Iris-Lean's
`instAsFractionalPointsTo`). -/
instance asFractional_pointsTo {ioΦ ioq : InOut} (l : Loc) (v : Val) (q : Qp) :
    AsFractional (pointsTo l (.own q) v : iProp B GF) ioΦ (fun q => pointsTo l (.own q) v) ioq
      q where
  as_fractional := .rfl
  as_fractional_fractional := pointsTo_fractional l v

/-- The fraction of a location is valid (Iris-Lean's `pointsTo_cmraValid`). -/
theorem pointsTo_valid : pointsTo l dq v ⊢ (⌜✓ dq⌝ : iProp B GF) :=
  ownOf_valid.trans <| pure_mono fun h => (HeapView.frag_valid_iff.mp h).1

/-- Two fractions of one location sum to a valid fraction and agree on its content (Iris-Lean's
`pointsTo_op_cmraValid`). -/
theorem pointsTo_valid_2 :
    pointsTo l dq₁ v₁ ∗ pointsTo l dq₂ v₂ ⊢ (⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hq, hv⟩ := HeapView.frag_op_valid_iff.mp h
    ⟨hq, congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp hv)⟩

/-- Two fractions of one location agree on its content (Iris-Lean's `pointsTo_agree`). -/
theorem pointsTo_agree : pointsTo l dq₁ v₁ ∗ pointsTo l dq₂ v₂ ⊢ (⌜v₁ = v₂⌝ : iProp B GF) :=
  pointsTo_valid_2.trans <| pure_mono And.right

/-- Two fractions of one location combine, and agree on its content (Iris-Lean's
`pointsTo_combine`). -/
theorem pointsTo_combine :
    pointsTo l dq₁ v₁ ∗ pointsTo l dq₂ v₂ ⊢
      (pointsTo l (dq₁ • dq₂) v₁ ∗ ⌜v₁ = v₂⌝ : iProp B GF) := by
  refine (and_intro pointsTo_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans (sep_mono_left pointsTo_op.2)

/-- `icombine` on two fractions of one location gives the validity of their sum and the agreement
of their contents (Iris-Lean's `instCombineSepGivesPointsTo`). -/
instance combineSepGives_pointsTo :
    CombineSepGives (pointsTo l dq₁ v₁ : iProp B GF) (pointsTo l dq₂ v₂)
      iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := pointsTo_valid_2.trans persistently_pure.2

/-- `icombine` on two fractions of one location gives their sum, at the content of the first.
Below the instance of fractional propositions, which applies to two owned fractions whose contents
are written alike (Iris-Lean's `instCombineSepAsPointsTo`). -/
instance (priority := default - 15) combineSepAs_pointsTo :
    CombineSepAs (pointsTo l dq₁ v₁ : iProp B GF) (pointsTo l dq₂ v₂)
      (pointsTo l (dq₁ • dq₂) v₁) where
  combine_sep_as := pointsTo_combine.trans sep_elim_left

/-- Two locations whose fractions sum to an invalid one are distinct (Iris-Lean's
`pointsTo_frac_ne`). -/
theorem pointsTo_frac_ne (h : ¬✓ (dq₁ • dq₂)) :
    pointsTo l₁ dq₁ v₁ ∗ pointsTo l₂ dq₂ v₂ ⊢ (⌜l₁ ≠ l₂⌝ : iProp B GF) :=
  (BI.imp_intro (pure_elim_right fun e => by
    subst e
    exact pointsTo_valid_2.trans (pure_elim' fun hv => absurd hv.1 h))).trans pure_imp.2

/-- The whole of a location and a fraction of another are of distinct locations (Iris-Lean's
`pointsTo_ne`). -/
theorem pointsTo_ne :
    pointsTo l₁ (.own 1) v₁ ∗ pointsTo l₂ dq₂ v₂ ⊢ (⌜l₁ ≠ l₂⌝ : iProp B GF) :=
  pointsTo_frac_ne fun hv => by
    have := DFrac.valid_own_op hv
    have : (1 : Qp).val = 1 := rfl
    grind

/-- A fraction of a location is discarded, and becomes persistent (Iris-Lean's
`pointsTo_persist`). -/
theorem pointsTo_persist : pointsTo l dq v ⊢ (|==> pointsTo l .discard v : iProp B GF) :=
  ownOf_update HeapView.update_frag_discard

/-- A discarded fraction of a location gives back an owned one (Iris-Lean's
`pointsTo_unpersist`). -/
theorem pointsTo_unpersist :
    pointsTo l .discard v ⊢ (|==> ∃ q, pointsTo l (.own q) v : iProp B GF) :=
  (ownOf_updateP HeapView.update_frag_acquire).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => pointsTo l (.own q) v) q

/-- `iframe` takes an owned fraction of a location out of a larger one (Iris-Lean's
`instFramePointsTo`). -/
instance (priority := high) frame_pointsTo (p : Bool) [FrameFractionalQp q₁ q₂ q] :
    Frame p (pointsTo l (.own q₁) v : iProp B GF) (pointsTo l (.own q₂) v)
      (pointsTo l (.own q) v) :=
  frame_fractional (fun q => pointsTo l (.own q) v) q₁ q₂ q

end PointsTo

/-! ## Lookup, update and allocation -/

section Heap

variable {σ : H Val} {l : Loc} {dq : DFrac} {v : Val}

/-- Lookup: any fraction of a location reads its content in the heap (Iris-Lean's
`genHeap_valid`). -/
theorem pointsTo_lookup :
    heapInterp σ ∗ pointsTo l dq v ⊢ (⌜get? σ l = some v⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h => by
    obtain ⟨_, -, -, hk, -, hv⟩ := HeapView.auth_op_frag_valid_total_discrete_iff h
    rw [LawfulPartialMap.get?_map] at hk
    cases e : get? σ l with
    | none => simp [e] at hk
    | some w =>
      simp only [e, Option.map_some, Option.some.injEq] at hk
      subst hk
      exact congrArg some (congrArg DiscreteO.car (Agree.toAgree_included.mp hv)).symm

/-- Update: the whole of a location writes it (Iris-Lean's `genHeap_update`). -/
theorem heap_update (w : Val) :
    heapInterp σ ∗ pointsTo l (.own 1) v ⊢
      (|==> (heapInterp (Std.insert σ l w) ∗ pointsTo l (.own 1) w) : iProp B GF) := by
  have hu := HeapView.update_replace (H := H) (k := l) (v1 := toAgree (⟨v⟩ : DiscreteO Val))
    (m1 := Std.PartialMap.map (fun v : Val => toAgree (⟨v⟩ : DiscreteO Val)) σ)
    (v2 := toAgree ⟨w⟩) Agree.toAgree_valid
  rw [← LawfulPartialMap.map_insert] at hu
  exact ownOf_op.2.trans ((ownOf_update hu).trans (bupd_mono ownOf_op.1))

/-- Allocation: a location that the heap does not have is allocated, with the whole of it
(Iris-Lean's `genHeap_alloc`). -/
theorem heap_alloc (v : Val) (h : get? σ l = none) :
    heapInterp σ ⊢ (|==> (heapInterp (Std.insert σ l v) ∗ pointsTo l (.own 1) v) : iProp B GF) := by
  have hu := HeapView.update_one_alloc (dq := DFrac.own 1) (k := l) (v1 := toAgree ⟨v⟩)
    (m1 := Std.PartialMap.map (fun v : Val => toAgree (⟨v⟩ : DiscreteO Val)) σ)
    (by rw [LawfulPartialMap.get?_map, h]; rfl) DFrac.valid_own_one Agree.toAgree_valid
  rw [← LawfulPartialMap.map_insert] at hu
  exact (ownOf_update hu).trans (bupd_mono ownOf_op.1)

/-- Allocation of the locations of a finite map that the heap does not have, with the whole of
each (Iris-Lean's `genHeap_alloc_big`). -/
theorem heap_alloc_big [DecidableEq Loc] (σ' σ : H Val) (h : σ' ##ₘ σ) :
    heapInterp σ ⊢
      (|==> (heapInterp (σ' ∪ σ) ∗ [∗map] l ↦ v ∈ σ', pointsTo l (.own 1) v) : iProp B GF) := by
  have hu := update_big_alloc
    (Std.PartialMap.map (fun v : Val => toAgree (⟨v⟩ : DiscreteO Val)) σ)
    (Std.PartialMap.map (fun v : Val => toAgree (⟨v⟩ : DiscreteO Val)) σ') (DFrac.own 1)
    (LawfulPartialMap.disjoint_map h) DFrac.valid_own_one
    (LawfulPartialMap.all_map fun _ _ => Agree.toAgree_valid)
  rw [← LawfulPartialMap.map_union, BigOpM.bigOpM_map_eq] at hu
  exact (ownOf_update hu).trans <| bupd_mono <|
    ownOf_op.1.trans (sep_mono_right (ownOf_bigOpM _ σ').1)

end Heap

/-! ## Ranks: everything lives in the base -/

section Rank

/-- The heap interpretation fits at every rank. -/
theorem fits_heapInterp (r : Ordinal.{0}) (σ : H Val) : Fits r (heapInterp σ : iProp B GF) :=
  fits_ownBaseIn r _

/-- A points-to assertion fits at every rank. -/
theorem fits_pointsTo (r : Ordinal.{0}) (l : Loc) {dq : DFrac} (v : Val) :
    Fits r (pointsTo l dq v : iProp B GF) :=
  fits_ownBaseIn r _

/-- The heap interpretation has the least rank. -/
instance HasRank.heapInterp (σ : H Val) : HasRank (heapInterp σ : iProp B GF) Rank.zero :=
  HasRank.ownBaseIn _

/-- A points-to assertion has the least rank. -/
instance HasRank.pointsTo (l : Loc) (dq : DFrac) (v : Val) :
    HasRank (pointsTo l dq v : iProp B GF) Rank.zero :=
  HasRank.ownBaseIn _

end Rank

/-! ## Initial resources -/

section Init

variable {σ : H Val} {ls : List Loc}

/-- The whole fragments of the locations of `ls` that `σ` has, at their contents. -/
def heapFrags (σ : H Val) : List Loc → H (DFrac × Agree (DiscreteO Val))
  | [] => ∅
  | l :: ls => match get? σ l with
    | some v => Std.insert (heapFrags σ ls) l (.own 1, toAgree ⟨v⟩)
    | none => heapFrags σ ls

/-- A location of the fragments is the whole of a location of `σ`, at its content. -/
theorem get?_heapFrags {k : Loc} {fv : DFrac × Agree (DiscreteO Val)} :
    ∀ {ls : List Loc}, get? (heapFrags σ ls) k = some fv →
      ∃ v, get? σ k = some v ∧ fv = (.own 1, toAgree ⟨v⟩)
  | [], h => by simp [heapFrags, LawfulPartialMap.get?_empty] at h
  | l :: ls, h => by
    simp only [heapFrags] at h
    split at h
    · next v hv =>
      by_cases e : l = k
      · subst e
        rw [LawfulPartialMap.get?_insert_eq rfl] at h
        exact ⟨v, hv, (Option.some.inj h).symm⟩
      · rw [LawfulPartialMap.get?_insert_ne e] at h
        exact get?_heapFrags h
    · exact get?_heapFrags h

/-- The fragments have no location outside `ls`. -/
theorem get?_heapFrags_of_not_mem {k : Loc} :
    ∀ {ls : List Loc}, k ∉ ls → get? (heapFrags σ ls) k = none
  | [], _ => LawfulPartialMap.get?_empty _
  | l :: ls, h => by
    have hl : l ≠ k := fun e => h (e ▸ List.mem_cons_self)
    have ih : get? (heapFrags σ ls) k = none :=
      get?_heapFrags_of_not_mem fun h' => h (List.mem_cons_of_mem _ h')
    simp only [heapFrags]
    split
    · rw [LawfulPartialMap.get?_insert_ne hl, ih]
    · exact ih

/-- The whole authority of `σ` with the fragments of `ls` is valid. -/
theorem auth_op_heapFrags_valid :
    ✓ ((HeapView.Auth (.own 1)
      (Std.PartialMap.map (fun v : Val => toAgree (⟨v⟩ : DiscreteO Val)) σ) : HeapR Loc Val H) •
        ◯V heapFrags σ ls) := by
  refine View.auth_op_frag_valid_iff.mpr ⟨DFrac.valid_own_one, fun n k fv h => ?_⟩
  obtain ⟨v, hv, rfl⟩ := get?_heapFrags h
  refine ⟨toAgree ⟨v⟩, .own 1, ?_, ⟨DFrac.valid_own_one, Agree.toAgree_valid.validN⟩, none,
    ordN_refl _⟩
  rw [LawfulPartialMap.get?_map, hv]; rfl

/-- The fragments of the distinct locations of `ls` that `σ` has are their whole points-to
assertions. -/
theorem ownBaseIn_heapFrags : ∀ {ls : List Loc}, ls.Nodup → (∀ l ∈ ls, get? σ l ≠ none) →
    (ownBaseIn (◯V heapFrags σ ls : HeapR Loc Val H) : iProp B GF) ⊢
      [∗list] l ∈ ls, ∃ v, ⌜get? σ l = some v⌝ ∗ pointsTo l (.own 1) v
  | [], _, _ => ownOf_unit.1.trans BigSepL.bigSepL_nil.2
  | l :: ls, hnd, hls => by
    obtain ⟨hl, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hls l List.mem_cons_self)
    have e : (◯V heapFrags σ (l :: ls) : HeapR Loc Val H) =
        (HeapView.Frag l (.own 1) (toAgree ⟨v⟩) : HeapR Loc Val H) • ◯V heapFrags σ ls := by
      simp only [heapFrags, hv, HeapView.Frag]
      rw [Heap.insert_eq_singleton_op_singleton (get?_heapFrags_of_not_mem hl)]
      rfl
    rw [e]
    refine ownOf_op.1.trans <| (sep_mono (?_ : (pointsTo l (.own 1) v : iProp B GF) ⊢ _)
      (ownBaseIn_heapFrags hnd fun l' h => hls l' (List.mem_cons_of_mem _ h))).trans
        (BigSepL.bigSepL_cons (Φ := fun _ l => iprop(∃ v, ⌜get? σ l = some v⌝ ∗
          (pointsTo l (.own 1) v : iProp B GF)))).2
    iintro Hl
    iexists v
    iframe %hv Hl

end Init

/-! ## Initial resources at a product -/

section InitProd

variable {B' : Type} [UCMRA B'] {σ : H Val} {ls : List Loc} {b' : B'}

/-- The initial base resource of a run: the whole authority of the heap `σ`, the fragments of the
locations of `ls` at their contents in `σ`, and the element `b'` of the rest `B'` of the base. -/
def heapInit (σ : H Val) (ls : List Loc) (b' : B') : HeapR Loc Val H × B' :=
  ((HeapView.Auth (.own 1)
    (Std.PartialMap.map (fun v : Val => toAgree (⟨v⟩ : DiscreteO Val)) σ) : HeapR Loc Val H) •
      ◯V heapFrags σ ls, b')

/-- The initial base resource is valid when the rest `b'` is. -/
theorem heapInit_valid (σ : H Val) (ls : List Loc) (hb' : ✓ b') : ✓ heapInit σ ls b' :=
  ⟨auth_op_heapFrags_valid, hb'⟩

/-- The initial base resource owns the heap interpretation of `σ`, the whole points-to assertions
of the distinct locations of `ls` that `σ` has, at their contents, and `b'`. -/
theorem ownBase_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, get? σ l ≠ none) :
    (ownBase (heapInit σ ls b') : iProp (HeapR Loc Val H × B') GF) ⊢
      heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜get? σ l = some v⌝ ∗ pointsTo l (.own 1) v) ∗
        ownBaseIn b' :=
  (ownBase_pair _ _).1.trans <|
    (sep_mono_left (ownOf_op.1.trans (sep_mono_right (ownBaseIn_heapFrags hnd hls)))).trans
      sep_assoc.1

/-- A valid base resource that owns the heap interpretation of `σ`, the whole points-to
assertions of the distinct locations of `ls` that `σ` has, at their contents, and `b'`:
`heapInit`. -/
theorem exists_heap_init (σ : H Val) (hnd : ls.Nodup) (hls : ∀ l ∈ ls, get? σ l ≠ none)
    (hb' : ✓ b') : ∃ b : HeapR Loc Val H × B', ✓ b ∧
      ((ownBase b : iProp (HeapR Loc Val H × B') GF) ⊢
        heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜get? σ l = some v⌝ ∗ pointsTo l (.own 1) v) ∗
          ownBaseIn b') :=
  ⟨heapInit σ ls b', heapInit_valid σ ls hb', ownBase_heapInit hnd hls⟩

/-- A valid base resource that owns the heap interpretation of `σ` and the whole points-to
assertion of one location `l` at its content `v`. -/
theorem exists_heap_init_one {l : Loc} {v : Val} (hσ : get? σ l = some v) :
    ∃ b : HeapR Loc Val H × B', ✓ b ∧
      ((ownBase b : iProp (HeapR Loc Val H × B') GF) ⊢ heapInterp σ ∗ pointsTo l (.own 1) v) := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (GF := GF) (b' := (unit : B')) σ (ls := [l])
    (List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩)
    (fun l' hl' => by rw [List.mem_singleton.1 hl', hσ]; exact Option.some_ne_none _) unit_valid
  refine ⟨b, hb, hinit.trans ?_⟩
  iintro ⟨HSI, Hls, -⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hls with ⟨%v', %hv', Hl⟩
  rw [hσ] at hv'
  cases hv'
  iframe HSI Hl

end InitProd

end NoStepIndex

end
