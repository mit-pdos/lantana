module

public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.Model.Heap.Heap
public import NoStepIndex.Model.Tower.HasRank
public import NoStepIndex.Model.Ghost.Base

/-! # The heap in the tower

The model of the heap interface `HeapG` in the tower, for any base that has the heap algebra
`HeapCam Loc Val` as a component (`HeapIn Loc Val B`): the heap interpretation owns the authority
and a points-to assertion owns a fragment. All the laws hold unconditionally (`instHeapG`), and
everything lives in the base, so it fits at every rank and has the rank `Rank.zero`. The last
section gives the initial resources of a run: a valid base that owns the heap interpretation of
`σ` and the points-to assertions of a list of locations (`ownBase_heapInit`, `exists_heap_init`).
-/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u v

/-! ## The heap algebra in the base -/

/-- The base `B` has a heap: the heap algebra `HeapCam Loc Val` is a component of it. The types
of locations and values are read off `B`. -/
class HeapIn (Loc Val : outParam (Type v)) (B : Type v) [UCMRA B]
    extends Component (HeapCam Loc Val) B

namespace HeapIn

variable {Loc Val B₁ B₂ : Type v} [UCMRA B₁] [UCMRA B₂]

/-- The heap algebra has a heap. -/
instance refl : HeapIn Loc Val (HeapCam Loc Val) := { toComponent := Component.refl }

/-- A product has a heap when its left factor has. -/
instance left [HeapIn Loc Val B₁] : HeapIn Loc Val (B₁ × B₂) :=
  { toComponent := Component.left }

/-- A product has a heap when its right factor has. -/
instance right [HeapIn Loc Val B₂] : HeapIn Loc Val (B₁ × B₂) :=
  { toComponent := Component.right }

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
    ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono HeapCam.lookup_of_valid_auth_op_fragFrac
  pointsToFrac_valid := ownOf_valid.trans <| pure_mono HeapCam.fragFrac_valid_iff.mp
  pointsToFrac_agree :=
    ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono HeapCam.eq_of_valid_fragFrac_op_fragFrac
  pointsToFrac_add {l q₁ q₂ v} := by
    change ownBaseIn _ ⊣⊢ ownBaseIn _ ∗ ownBaseIn _
    rw [← HeapCam.fragFrac_op_fragFrac]
    exact ownOf_op
  heap_update {σ l v} v' :=
    ownOf_op.2.trans <| (ownOf_update
      (HeapCam.auth_op_frag_update (Heap.set_self σ l _) fun _ h => Heap.set_of_ne σ _ h)).trans <|
        bupd_mono ownOf_op.1
  heap_alloc {σ l} v hσ :=
    (ownOf_update
      (HeapCam.auth_alloc_update hσ (Heap.set_self σ l _) fun _ h => Heap.set_of_ne σ _ h)).trans <|
        bupd_mono ownOf_op.1

end Instance

/-! ## Ranks: everything lives in the base -/

section Rank

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {Loc Val : Type v} [HeapIn Loc Val B]

theorem fits_heapInterp (r : I) (σ : Heap Loc Val) :
    Fits r (HeapG.heapInterp σ : IProp I B GF) :=
  fits_ownBaseIn r _

theorem fits_pointsToFrac (r : I) (l : Loc) (q : Qp) (v : Val) :
    Fits r (HeapG.pointsToFrac l q v : IProp I B GF) :=
  fits_ownBaseIn r _

theorem fits_pointsTo (r : I) (l : Loc) (v : Val) : Fits r (HeapG.pointsTo l v : IProp I B GF) :=
  fits_pointsToFrac r l 1 v

namespace HasRank

instance heapInterp (σ : Heap Loc Val) :
    HasRank (HeapG.heapInterp σ : IProp I B GF) Rank.zero :=
  ⟨fits_heapInterp _ σ⟩

instance pointsToFrac (l : Loc) (q : Qp) (v : Val) :
    HasRank (HeapG.pointsToFrac l q v : IProp I B GF) Rank.zero :=
  ⟨fits_pointsToFrac _ l q v⟩

instance pointsTo (l : Loc) (v : Val) : HasRank (HeapG.pointsTo l v : IProp I B GF) Rank.zero :=
  ⟨fits_pointsTo _ l v⟩

end HasRank

end Rank

/-! ## Initial resources -/

section Init

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {Loc Val : Type v} [HeapIn Loc Val B]
  {σ : Heap Loc Val} {ls : List Loc}

theorem ownBaseIn_frags (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBaseIn (HeapCam.frags σ ls) : IProp I B GF) ⊢
      [∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v := by
  induction ls with
  | nil =>
    rw [HeapCam.frags_nil]
    exact ownOf_unit.1.trans BigSepL.bigSepL_nil.2
  | cons l ls ih =>
    obtain ⟨hl, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hls l List.mem_cons_self)
    rw [HeapCam.frags_cons hl hv]
    refine ownOf_op.1.trans <| (sep_mono ?_ (ih hnd fun l' h => hls l'
      (List.mem_cons_of_mem _ h))).trans (BigSepL.bigSepL_cons
        (Φ := fun _ l => iprop(∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v))).2
    iintro H
    iexists v
    isplitr
    · ipureintro; exact hv
    · iexact H

theorem ownBaseIn_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBaseIn (HeapCam.auth σ • HeapCam.frags σ ls) : IProp I B GF) ⊢
      HeapG.heapInterp σ ∗ [∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v :=
  ownOf_op.1.trans <| sep_mono .rfl (ownBaseIn_frags hnd hls)

end Init

/-! ## Initial resources at a product -/

section InitProd

variable {I : Type u} [Rank I] {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
  {Loc Val B' : Type v} [UCMRA B'] {σ : Heap Loc Val} {ls : List Loc} {b' : B'}

/-- The initial base resource of a run: the authority of the heap `σ`, the fragments of the
locations of `ls` at their content in `σ`, and the element `b'` of the rest `B'` of the base. -/
def heapInit (σ : Heap Loc Val) (ls : List Loc) (b' : B') : HeapCam Loc Val × B' :=
  (HeapCam.auth σ • HeapCam.frags σ ls, b')

theorem heapInit_valid (σ : Heap Loc Val) (ls : List Loc) (hb' : ✓ b') : ✓ heapInit σ ls b' :=
  ⟨HeapCam.auth_op_frags_valid σ ls, hb'⟩

theorem ownBase_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBase (heapInit σ ls b') : IProp I (HeapCam Loc Val × B') GF) ⊢
      HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
        ownBaseIn b' :=
  (ownBase_pair _ _).1.trans <| (sep_mono_left (ownBaseIn_heapInit hnd hls)).trans sep_assoc.1

theorem exists_heap_init (σ : Heap Loc Val) (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none)
    (hb' : ✓ b') : ∃ b : HeapCam Loc Val × B', ✓ b ∧
      ((ownBase b : IProp I (HeapCam Loc Val × B') GF) ⊢
        HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
          ownBaseIn b') :=
  ⟨heapInit σ ls b', heapInit_valid σ ls hb', ownBase_heapInit hnd hls⟩

theorem exists_heap_init_one {l : Loc} {v : Val} (hσ : σ l = some v) :
    ∃ b : HeapCam Loc Val × B', ✓ b ∧
      ((ownBase b : IProp I (HeapCam Loc Val × B') GF) ⊢
        HeapG.heapInterp σ ∗ HeapG.pointsTo l v) := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := I) (GF := GF) (b' := (unit : B')) σ (ls := [l])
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

end InitProd

end NoStepIndex

end
