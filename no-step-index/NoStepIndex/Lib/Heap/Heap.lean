module

public import NoStepIndex.IProp
public import NoStepIndex.Lib.Heap.HeapCam
public import NoStepIndex.Model.Ghost.Base
public import Iris.ProofMode
public import Iris.BI.Lib.Fractional

/-! # The heap

The heap of the program logic, for any base that has the heap algebra `HeapCam Loc Val` as a
component (`HeapIn Loc Val B`). A heap is a function from locations to optional values. The heap
interpretation owns the authority of the heap algebra and a points-to assertion a fragment, in the
base (`heapInterp`, `pointsToFrac`, `pointsTo`), so every law is a law of the algebra: lookup,
validity, agreement, split and combine, update and allocation. The points-to assertion is
fractional; only the whole one, at the fraction `1`, writes the location and is obtained by
allocation. Everything lives in the base, so it fits at every rank and has the rank `Rank.zero`.
The sections on initial resources give those of a run: a valid base that owns the heap
interpretation of `σ` and the points-to assertions of a list of distinct locations at their
contents in `σ` (`heapInit`, `ownBase_heapInit`, `exists_heap_init`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Ordinals (Ordinal)

/-! ## Heaps -/

/-- Heaps as functions; `none` is an unallocated location. -/
abbrev Heap (Loc Val : Type _) := Loc → Option Val

/-- The heap `σ` with the content of `l` replaced by `o`. -/
def Heap.set {Loc Val : Type _} (σ : Heap Loc Val) (l : Loc) (o : Option Val) : Heap Loc Val :=
  open Classical in fun l' => if l' = l then o else σ l'

/-- The replaced location holds `o`. -/
theorem Heap.set_self {Loc Val : Type _} (σ : Heap Loc Val) (l : Loc) (o : Option Val) :
    σ.set l o l = o := by
  simp [Heap.set]

/-- The other locations keep their contents. -/
theorem Heap.set_of_ne {Loc Val : Type _} (σ : Heap Loc Val) {l l' : Loc} (o : Option Val)
    (h : l' ≠ l) : σ.set l o l' = σ l' := by
  simp [Heap.set, h]

/-! ## The heap algebra in the base -/

/-- The base `B` has a heap: the heap algebra `HeapCam Loc Val` is a component of it. The types
of locations and values are read off `B`. -/
class HeapIn (Loc Val : outParam Type) (B : Type) [UCMRA B]
    extends Component (HeapCam Loc Val) B

namespace HeapIn

variable {Loc Val B₁ B₂ : Type} [UCMRA B₁] [UCMRA B₂]

/-- The heap algebra has a heap. -/
instance refl : HeapIn Loc Val (HeapCam Loc Val) := { toComponent := Component.refl }

/-- A product has a heap when its left factor has. -/
instance left [HeapIn Loc Val B₁] : HeapIn Loc Val (B₁ × B₂) :=
  { toComponent := Component.left }

/-- A product has a heap when its right factor has. -/
instance right [HeapIn Loc Val B₂] : HeapIn Loc Val (B₁ × B₂) :=
  { toComponent := Component.right }

end HeapIn

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {Loc Val : Type}
  [HeapIn Loc Val B]

/-! ## The heap interpretation and the points-to assertions -/

/-- The physical heap is `σ`: the authority of the heap algebra at `σ`. -/
def heapInterp (σ : Heap Loc Val) : iProp B GF :=
  ownBaseIn (HeapCam.auth σ)

/-- The fraction `q` of the location `l`, which holds `v`: a fragment of the heap algebra. -/
def pointsToFrac (l : Loc) (q : Qp) (v : Val) : iProp B GF :=
  ownBaseIn (HeapCam.fragFrac l q v)

/-- The whole points-to assertion: exclusive ownership of the location `l`, which holds `v` (the
fraction `1`). -/
abbrev pointsTo (l : Loc) (v : Val) : iProp B GF :=
  pointsToFrac l 1 v

/-! ## The laws -/

section Laws

variable {σ : Heap Loc Val} {l l' : Loc} {q q₁ q₂ : Qp} {v v' : Val}

/-- Lookup: any fraction of a location reads its content in the heap. -/
theorem pointsToFrac_lookup :
    heapInterp σ ∗ pointsToFrac l q v ⊢ (⌜σ l = some v⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono HeapCam.lookup_of_valid_auth_op_fragFrac

/-- A fraction of a location is valid (at most `1`). -/
theorem pointsToFrac_valid : pointsToFrac l q v ⊢ (⌜✓ q⌝ : iProp B GF) :=
  ownOf_valid.trans <| pure_mono HeapCam.fragFrac_valid_iff.mp

/-- Two fractions of one location agree on its content. -/
theorem pointsToFrac_agree :
    pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v' ⊢ (⌜v = v'⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono HeapCam.eq_of_valid_fragFrac_op_fragFrac

/-- Fractions of one location with one content split and combine. -/
theorem pointsToFrac_add :
    (pointsToFrac l (q₁ + q₂) v : iProp B GF) ⊣⊢ pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v := by
  rw [pointsToFrac, pointsToFrac, pointsToFrac, ← HeapCam.fragFrac_op_fragFrac]
  exact ownOf_op

/-- Update: the whole of a location writes it. -/
theorem heap_update (v' : Val) :
    heapInterp σ ∗ pointsTo l v ⊢
      (|==> (heapInterp (σ.set l (some v')) ∗ pointsTo l v') : iProp B GF) :=
  ownOf_op.2.trans <| (ownOf_update (HeapCam.auth_op_frag_update (Heap.set_self σ l _)
    fun _ h => Heap.set_of_ne σ _ h)).trans <| bupd_mono ownOf_op.1

/-- Allocation: an unallocated location is allocated, with the whole of it. -/
theorem heap_alloc (v : Val) (hσ : σ l = none) :
    heapInterp σ ⊢ (|==> (heapInterp (σ.set l (some v)) ∗ pointsTo l v) : iProp B GF) :=
  (ownOf_update (HeapCam.auth_alloc_update hσ (Heap.set_self σ l _)
    fun _ h => Heap.set_of_ne σ _ h)).trans <| bupd_mono ownOf_op.1

/-- Lookup with the whole of a location. -/
theorem pointsTo_lookup : heapInterp σ ∗ pointsTo l v ⊢ (⌜σ l = some v⌝ : iProp B GF) :=
  pointsToFrac_lookup

/-- Two fractions of one location sum to at most `1` and agree on its content. -/
theorem pointsToFrac_valid_2 :
    pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v' ⊢
      (⌜✓ (q₁ + q₂) ∧ v = v'⌝ : iProp B GF) := by
  refine (and_intro pointsToFrac_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact pointsToFrac_add.2.trans <| pointsToFrac_valid.trans <| pure_mono fun h => ⟨h, rfl⟩

/-- Two fractions of one location combine into their sum, and agree on its content. -/
theorem pointsToFrac_combine :
    pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v' ⊢
      (pointsToFrac l (q₁ + q₂) v ∗ ⌜v = v'⌝ : iProp B GF) := by
  refine (and_intro pointsToFrac_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact pointsToFrac_add.2.trans (sep_emp.2.trans (sep_mono_right (pure_intro rfl)))

/-- The whole of a location excludes every other fraction of it. -/
theorem pointsTo_exclusive_frac :
    pointsTo l v ∗ pointsToFrac l q v' ⊢ (False : iProp B GF) :=
  pointsToFrac_valid_2.trans <| pure_elim' fun ⟨h, _⟩ => by
    have := q.2
    simp only [Iris.Qp.valid_iff, Iris.Qp.val_add, Iris.Qp.val_one] at h
    grind

/-- The whole of a location is exclusive. -/
theorem pointsTo_exclusive : pointsTo l v ∗ pointsTo l v' ⊢ (False : iProp B GF) :=
  pointsTo_exclusive_frac

/-- The whole of a location is two halves. -/
theorem pointsTo_split :
    (pointsTo l v : iProp B GF) ⊣⊢
      pointsToFrac l (1 : Qp).half v ∗ pointsToFrac l (1 : Qp).half v := by
  have h := pointsToFrac_add (B := B) (GF := GF) (l := l) (q₁ := (1 : Qp).half)
    (q₂ := (1 : Qp).half) (v := v)
  rwa [Iris.Qp.half_add_half] at h

/-- Two fractions of one location that sum to `1` combine into the whole, and agree on its
content. -/
theorem pointsTo_combine (h : q₁ + q₂ = 1) :
    pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v' ⊢
      (pointsTo l v ∗ ⌜v = v'⌝ : iProp B GF) := by
  have e := pointsToFrac_combine (B := B) (GF := GF) (l := l) (q₁ := q₁) (q₂ := q₂) (v := v)
    (v' := v')
  rwa [h] at e

/-- The wholes of two locations are of distinct locations. -/
theorem pointsTo_ne : pointsTo l v ∗ pointsTo l' v' ⊢ (⌜l ≠ l'⌝ : iProp B GF) :=
  (BI.imp_intro (pure_elim_right fun h => by
    subst h
    exact pointsTo_exclusive.trans false_elim)).trans pure_imp.2

end Laws

/-! ## Ranks: everything lives in the base -/

section Rank

/-- The heap interpretation fits at every rank. -/
theorem fits_heapInterp (r : Ordinal.{0}) (σ : Heap Loc Val) :
    Fits r (heapInterp σ : iProp B GF) :=
  fits_ownBaseIn r _

/-- A fraction of a location fits at every rank. -/
theorem fits_pointsToFrac (r : Ordinal.{0}) (l : Loc) (q : Qp) (v : Val) :
    Fits r (pointsToFrac l q v : iProp B GF) :=
  fits_ownBaseIn r _

/-- The whole of a location fits at every rank. -/
theorem fits_pointsTo (r : Ordinal.{0}) (l : Loc) (v : Val) :
    Fits r (pointsTo l v : iProp B GF) :=
  fits_pointsToFrac r l 1 v

/-- The heap interpretation has the least rank. -/
instance HasRank.heapInterp (σ : Heap Loc Val) :
    HasRank (heapInterp σ : iProp B GF) Rank.zero :=
  ⟨fits_heapInterp _ σ⟩

/-- A points-to assertion has the least rank. -/
instance HasRank.pointsToFrac (l : Loc) (q : Qp) (v : Val) :
    HasRank (pointsToFrac l q v : iProp B GF) Rank.zero :=
  ⟨fits_pointsToFrac _ l q v⟩

end Rank

/-! ## Initial resources -/

section Init

variable {σ : Heap Loc Val} {ls : List Loc}

/-- The fragments of the distinct allocated locations of `ls` at their contents in `σ` are
their points-to assertions. -/
theorem ownBaseIn_frags (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBaseIn (HeapCam.frags σ ls) : iProp B GF) ⊢
      [∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ pointsTo l v := by
  induction ls with
  | nil =>
    rw [HeapCam.frags_nil]
    exact ownOf_unit.1.trans BigSepL.bigSepL_nil.2
  | cons l ls ih =>
    obtain ⟨hl, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hls l List.mem_cons_self)
    rw [HeapCam.frags_cons hl hv]
    refine ownOf_op.1.trans <| (sep_mono (?_ : (pointsTo l v : iProp B GF) ⊢ _)
      (ih hnd fun l' h => hls l' (List.mem_cons_of_mem _ h))).trans (BigSepL.bigSepL_cons
        (Φ := fun _ l => iprop(∃ v, ⌜σ l = some v⌝ ∗ pointsTo l v))).2
    iintro H
    iexists v
    iframe %hv H

/-- The authority of `σ` with the fragments of the distinct allocated locations of `ls` is the
heap interpretation of `σ` and their points-to assertions. -/
theorem ownBaseIn_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBaseIn (HeapCam.auth σ • HeapCam.frags σ ls) : iProp B GF) ⊢
      heapInterp σ ∗ [∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ pointsTo l v :=
  ownOf_op.1.trans <| sep_mono .rfl (ownBaseIn_frags hnd hls)

end Init

/-! ## Initial resources at a product -/

section InitProd

variable {B' : Type} [UCMRA B'] {σ : Heap Loc Val} {ls : List Loc} {b' : B'}

/-- The initial base resource of a run: the authority of the heap `σ`, the fragments of the
locations of `ls` at their content in `σ`, and the element `b'` of the rest `B'` of the base. -/
def heapInit (σ : Heap Loc Val) (ls : List Loc) (b' : B') : HeapCam Loc Val × B' :=
  (HeapCam.auth σ • HeapCam.frags σ ls, b')

/-- The initial base resource is valid when the rest `b'` is. -/
theorem heapInit_valid (σ : Heap Loc Val) (ls : List Loc) (hb' : ✓ b') : ✓ heapInit σ ls b' :=
  ⟨HeapCam.auth_op_frags_valid σ ls, hb'⟩

/-- The initial base resource owns the heap interpretation of `σ`, the points-to assertions of
the distinct allocated locations of `ls` at their contents, and `b'`. -/
theorem ownBase_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBase (heapInit σ ls b') : iProp (HeapCam Loc Val × B') GF) ⊢
      heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ pointsTo l v) ∗ ownBaseIn b' :=
  (ownBase_pair _ _).1.trans <| (sep_mono_left (ownBaseIn_heapInit hnd hls)).trans sep_assoc.1

/-- A valid base resource that owns the heap interpretation of `σ`, the points-to assertions of
the distinct allocated locations of `ls` at their contents, and `b'`: `heapInit`. -/
theorem exists_heap_init (σ : Heap Loc Val) (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none)
    (hb' : ✓ b') : ∃ b : HeapCam Loc Val × B', ✓ b ∧
      ((ownBase b : iProp (HeapCam Loc Val × B') GF) ⊢
        heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ pointsTo l v) ∗ ownBaseIn b') :=
  ⟨heapInit σ ls b', heapInit_valid σ ls hb', ownBase_heapInit hnd hls⟩

/-- A valid base resource that owns the heap interpretation of `σ` and the points-to assertion
of one location `l` at its content `v`. -/
theorem exists_heap_init_one {l : Loc} {v : Val} (hσ : σ l = some v) :
    ∃ b : HeapCam Loc Val × B', ✓ b ∧
      ((ownBase b : iProp (HeapCam Loc Val × B') GF) ⊢ heapInterp σ ∗ pointsTo l v) := by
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

/-! ## The proof mode on the points-to assertions

The instances that the ghost variables and the elements of a ghost map have (`Lib/GhostVar.lean`,
`Lib/GhostMap.lean`), for the points-to assertions, as Iris-Lean's `Iris.BI.Lib.GenHeap` gives
them: the fractions of a location are fractional, `icombine` combines two of them, and `iframe`
takes one out of a larger one. They apply to the whole points-to assertion, an abbreviation. -/

section ProofMode
open Iris.ProofMode

variable {l : Loc} {q q₁ q₂ : Qp} {v v₁ v₂ : Val}

/-- The fractions of a location are fractional (Iris-Lean's `instFractionalPointsTo`). -/
instance pointsToFrac_fractional (l : Loc) (v : Val) :
    Fractional (fun q : Qp => (pointsToFrac l q v : iProp B GF)) where
  fractional _ _ := pointsToFrac_add

/-- A fraction of a location, as a fractional proposition (Iris-Lean's
`instAsFractionalPointsTo`). -/
instance asFractional_pointsToFrac {ioΦ ioq : InOut} (l : Loc) (v : Val) (q : Qp) :
    AsFractional (pointsToFrac l q v : iProp B GF) ioΦ (fun q => pointsToFrac l q v) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := pointsToFrac_fractional l v

/-- `icombine` on two fractions of one location gives the validity of their sum and the agreement
of their contents (Iris-Lean's `instCombineSepGivesPointsTo`). -/
instance combineSepGives_pointsToFrac :
    CombineSepGives (pointsToFrac l q₁ v₁ : iProp B GF) (pointsToFrac l q₂ v₂)
      iprop(⌜✓ (q₁ + q₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := pointsToFrac_valid_2.trans persistently_pure.2

/-- `icombine` on two fractions of one location gives their sum, at the content of the first.
Below the instance of fractional propositions, which applies when the two contents are written
alike (Iris-Lean's `instCombineSepAsPointsTo`). -/
instance (priority := default - 15) combineSepAs_pointsToFrac :
    CombineSepAs (pointsToFrac l q₁ v₁ : iProp B GF) (pointsToFrac l q₂ v₂)
      (pointsToFrac l (q₁ + q₂) v₁) where
  combine_sep_as := pointsToFrac_combine.trans sep_elim_left

/-- `iframe` takes a fraction of a location out of a larger one (Iris-Lean's
`instFramePointsTo`). -/
instance (priority := high) frame_pointsToFrac (p : Bool) [FrameFractionalQp q₁ q₂ q] :
    Frame p (pointsToFrac l q₁ v : iProp B GF) (pointsToFrac l q₂ v) (pointsToFrac l q v) :=
  frame_fractional (fun q => pointsToFrac l q v) q₁ q₂ q

end ProofMode

end NoStepIndex

end
