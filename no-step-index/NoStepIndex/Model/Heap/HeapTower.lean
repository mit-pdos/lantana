module

public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.Model.Heap.Heap
public import NoStepIndex.Model.Tower.HasRank
public import NoStepIndex.Model.Ghost.Base

/-! # The heap in the tower

The model of the heap interface `HeapG` (`NoStepIndex/Model/Heap/Heap.lean`) in the propositions of
the tower, for any base `B` that has the heap algebra `HeapCam Loc Val`
(`NoStepIndex/Model/Heap/HeapCam.lean`) as a component (`HeapIn Loc Val B`, a component in the sense
of `NoStepIndex/Model/Ghost/Base.lean` from which the types of locations and values are read), and
any ghost state `GF`:

* `heapInterp σ` owns `HeapCam.auth σ`: the authority of `σ` at every location;
* `pointsToFrac l q v` owns `HeapCam.fragFrac l q v`, and so `pointsTo l v` (the fraction `1`)
  owns `HeapCam.frag l v`.

All the laws of `HeapG` hold unconditionally (`instHeapG`): lookup, validity of the fraction and
agreement from validity, split and combine from the composition of fragments, update and
allocation as frame-preserving updates of the component (`ownBaseIn_update`). Everything here
lives in the base, so it fits at every rank (`fits_heapInterp`, `fits_pointsToFrac`, ...) and
has the rank `Rank.zero` for rank inference (`HasRank.heapInterp`, `HasRank.pointsToFrac`, ...).

The last section gives the initial resources of a run: for a heap `σ` and a list `ls` of
distinct locations allocated in `σ`, the valid element `HeapCam.auth σ • HeapCam.frags σ ls`
owns the heap interpretation of `σ` and the points-to assertions of `ls`
(`ownBaseIn_heapInit`). At a base that is a product `HeapCam Loc Val × G`, the valid base
`heapInit σ ls g` owns these and the element `g` of `G` (`ownBase_heapInit`);
`exists_heap_init_one` is the case of one cell. From these, points-to assertions of different
values do not entail each other (`not_pointsTo_entails`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u v

/-! ## The heap algebra in the base -/

/-- The base `B` has a heap: the heap algebra `HeapCam Loc Val` is a component of it. The types
of locations and values are read off `B`. -/
class HeapIn (Loc Val : outParam (Type v)) (B : Type v) [UCMRA B]
    extends BaseIn (HeapCam Loc Val) B

namespace HeapIn

variable {Loc Val B₁ B₂ : Type v} [UCMRA B₁] [UCMRA B₂]

/-- The heap algebra has a heap. -/
instance refl : HeapIn Loc Val (HeapCam Loc Val) := { toBaseIn := BaseIn.refl }

/-- A product has a heap when its left factor has. -/
instance left [HeapIn Loc Val B₁] : HeapIn Loc Val (B₁ × B₂) := { toBaseIn := BaseIn.left }

/-- A product has a heap when its right factor has. -/
instance right [HeapIn Loc Val B₂] : HeapIn Loc Val (B₁ × B₂) := { toBaseIn := BaseIn.right }

end HeapIn

/-! ## The instance -/

section Instance

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {Loc Val : Type v} [HeapIn Loc Val B]

/-- The heap of the tower: the heap algebra, a component of the base. -/
instance instHeapG : HeapG (IProp I B GF) Loc Val where
  heapInterp σ := ownBaseIn (HeapCam.auth σ)
  pointsToFrac l q v := ownBaseIn (HeapCam.fragFrac l q v)
  pointsToFrac_lookup :=
    ownBaseIn_op.2.trans <| ownBaseIn_valid.trans <|
      pure_mono HeapCam.lookup_of_valid_auth_op_fragFrac
  pointsToFrac_valid := ownBaseIn_valid.trans <| pure_mono HeapCam.fragFrac_valid_iff.mp
  pointsToFrac_agree :=
    ownBaseIn_op.2.trans <| ownBaseIn_valid.trans <|
      pure_mono HeapCam.eq_of_valid_fragFrac_op_fragFrac
  pointsToFrac_add {l q₁ q₂ v} := by
    change ownBaseIn _ ⊣⊢ ownBaseIn _ ∗ ownBaseIn _
    rw [← HeapCam.fragFrac_op_fragFrac]
    exact ownBaseIn_op
  heap_update {σ l v} w :=
    ownBaseIn_op.2.trans <| (ownBaseIn_update
      (HeapCam.auth_op_frag_update (Heap.set_self σ l _) fun _ h => Heap.set_of_ne σ _ h)).trans <|
        bupd_mono ownBaseIn_op.1
  heap_alloc {σ l} v hσ :=
    (ownBaseIn_update
      (HeapCam.auth_alloc_update hσ (Heap.set_self σ l _) fun _ h => Heap.set_of_ne σ _ h)).trans <|
        bupd_mono ownBaseIn_op.1

variable {σ : Heap Loc Val} {l : Loc} {v : Val}

/-- The unfolding of the heap interpretation. -/
theorem heapInterp_eq :
    (HeapG.heapInterp σ : IProp I B GF) = ownBaseIn (HeapCam.auth σ) := rfl

/-- The unfolding of the fractional points-to assertion. -/
theorem pointsToFrac_eq (q : Qp) :
    (HeapG.pointsToFrac l q v : IProp I B GF) = ownBaseIn (HeapCam.fragFrac l q v) := rfl

/-- The unfolding of the points-to assertion. -/
theorem pointsTo_eq : (HeapG.pointsTo l v : IProp I B GF) = ownBaseIn (HeapCam.frag l v) := rfl

end Instance

/-! ## Ranks: everything lives in the base -/

section Rank

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {Loc Val : Type v} [HeapIn Loc Val B]

/-- The heap interpretation fits at every rank. -/
theorem fits_heapInterp (r : I) (σ : Heap Loc Val) :
    Fits r (HeapG.heapInterp σ : IProp I B GF) :=
  fits_ownBaseIn r _

/-- A fractional points-to assertion fits at every rank. -/
theorem fits_pointsToFrac (r : I) (l : Loc) (q : Qp) (v : Val) :
    Fits r (HeapG.pointsToFrac l q v : IProp I B GF) :=
  fits_ownBaseIn r _

/-- A points-to assertion fits at every rank. -/
theorem fits_pointsTo (r : I) (l : Loc) (v : Val) : Fits r (HeapG.pointsTo l v : IProp I B GF) :=
  fits_pointsToFrac r l 1 v

namespace HasRank

/-- The heap interpretation has the least rank. -/
instance heapInterp (σ : Heap Loc Val) :
    HasRank (HeapG.heapInterp σ : IProp I B GF) Rank.zero :=
  ⟨fits_heapInterp _ σ⟩

/-- A fractional points-to assertion has the least rank. -/
instance pointsToFrac (l : Loc) (q : Qp) (v : Val) :
    HasRank (HeapG.pointsToFrac l q v : IProp I B GF) Rank.zero :=
  ⟨fits_pointsToFrac _ l q v⟩

/-- A points-to assertion has the least rank. -/
instance pointsTo (l : Loc) (v : Val) : HasRank (HeapG.pointsTo l v : IProp I B GF) Rank.zero :=
  ⟨fits_pointsTo _ l v⟩

end HasRank

/-- Rank inference sees through the heap assertions, at a base with further first-order ghost
state. -/
example {G : Type v} [UCMRA G] (σ : Heap Loc Val) (l : Loc) (v : Val) (g : G) :
    HasRank (iprop(HeapG.heapInterp σ ∗ HeapG.pointsTo l v ∗ ownBaseIn g) :
      IProp I (HeapCam Loc Val × G) GF) Rank.zero := inferInstance

end Rank

/-! ## Initial resources -/

section Init

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {Loc Val : Type v} [HeapIn Loc Val B]
  {σ : Heap Loc Val} {ls : List Loc}

/-- The fragments of a list of distinct allocated locations own their points-to assertions. -/
theorem ownBaseIn_frags (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBaseIn (HeapCam.frags σ ls) : IProp I B GF) ⊢
      [∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v := by
  induction ls with
  | nil =>
    rw [HeapCam.frags_nil]
    exact ownBaseIn_unit_emp.1.trans BigSepL.bigSepL_nil.2
  | cons l ls ih =>
    obtain ⟨hl, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hls l List.mem_cons_self)
    rw [HeapCam.frags_cons hl hv]
    refine ownBaseIn_op.1.trans <| (sep_mono ?_ (ih hnd fun l' h => hls l'
      (List.mem_cons_of_mem _ h))).trans (BigSepL.bigSepL_cons
        (Φ := fun _ l => iprop(∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v))).2
    iintro H
    iexists v
    isplitr
    · ipureintro; exact hv
    · iexact H

/-- The initial resources of the heap: the authority of `σ` and the fragments of a list `ls` of
distinct locations allocated in `σ` give the heap interpretation of `σ` and the points-to
assertions of the locations of `ls`. -/
theorem ownBaseIn_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBaseIn (HeapCam.auth σ • HeapCam.frags σ ls) : IProp I B GF) ⊢
      HeapG.heapInterp σ ∗ [∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v :=
  ownBaseIn_op.1.trans <| sep_mono .rfl (ownBaseIn_frags hnd hls)

end Init

/-! ## Initial resources at a product -/

section InitProd

variable {I : Type u} [Rank I] {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
  {Loc Val G : Type v} [UCMRA G] {σ : Heap Loc Val} {ls : List Loc} {g : G}

/-- The initial base resource of a run: the authority of the heap `σ`, the fragments of the
locations of `ls` at their content in `σ`, and the element `g` of the rest of the base. -/
def heapInit (σ : Heap Loc Val) (ls : List Loc) (g : G) : HeapCam Loc Val × G :=
  (HeapCam.auth σ • HeapCam.frags σ ls, g)

/-- The initial base resource is valid if its second component is. -/
theorem heapInit_valid (σ : Heap Loc Val) (ls : List Loc) (hg : ✓ g) : ✓ heapInit σ ls g :=
  ⟨HeapCam.auth_op_frags_valid σ ls, hg⟩

/-- The initial resources: for a heap `σ`, a list `ls` of distinct locations allocated in `σ`
and an element `g`, ownership of the base `heapInit σ ls g` gives the heap interpretation of
`σ`, the points-to assertions of the locations of `ls`, and `g`. -/
theorem ownBase_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBase (heapInit σ ls g) : IProp I (HeapCam Loc Val × G) GF) ⊢
      HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
        ownBaseIn g :=
  (ownBase_pair _ _).1.trans <| (sep_mono_left (ownBaseIn_heapInit hnd hls)).trans sep_assoc.1

/-- The initial resources, as an existence statement: some valid base owns the heap
interpretation of `σ`, the points-to assertions of `ls` and `g`. -/
theorem exists_heap_init (σ : Heap Loc Val) (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none)
    (hg : ✓ g) : ∃ b : HeapCam Loc Val × G, ✓ b ∧
      ((ownBase b : IProp I (HeapCam Loc Val × G) GF) ⊢
        HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
          ownBaseIn g) :=
  ⟨heapInit σ ls g, heapInit_valid σ ls hg, ownBase_heapInit hnd hls⟩

/-- The initial resources for one cell: some valid base owns the heap interpretation of `σ` and
the points-to assertion of the location `l`, at its content in `σ`. -/
theorem exists_heap_init_one {l : Loc} {v : Val} (hσ : σ l = some v) :
    ∃ b : HeapCam Loc Val × G, ✓ b ∧
      ((ownBase b : IProp I (HeapCam Loc Val × G) GF) ⊢
        HeapG.heapInterp σ ∗ HeapG.pointsTo l v) := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := I) (GF := GF) (g := (unit : G)) σ (ls := [l])
    (List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩)
    (fun l' hl' => by rw [List.mem_singleton.1 hl', hσ]; exact Option.some_ne_none _) unit_valid
  refine ⟨b, hb, hinit.trans ?_⟩
  iintro ⟨HSI, Hls, -⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hls with ⟨%v', %hv', Hl⟩
  rw [hσ] at hv'
  cases hv'
  isplitl [HSI]
  · iexact HSI
  · iexact Hl

/-- Points-to assertions of different values do not entail each other: the valid world of the
heap that holds `v` at `l` owns `l ↦ v`, and its authority disagrees with `l ↦ w`. -/
theorem not_pointsTo_entails {l : Loc} {v w : Val} (h : v ≠ w) :
    ¬((HeapG.pointsTo l v : IProp I (HeapCam Loc Val × G) GF) ⊢ HeapG.pointsTo l w) := by
  intro hvw
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := G) (GF := GF)
    (σ := fun _ => some v) (l := l) rfl
  have H := hinit.trans ((sep_mono_right hvw).trans HeapG.pointsTo_lookup)
  exact h (Option.some.inj (H _ ⟨World.base_valid_iff.2 hb, ord_refl _⟩).1)

end InitProd

end NoStepIndex

end

end
