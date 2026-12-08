import NoStepIndex.Algebra.HeapCam
import NoStepIndex.Program.Heap
import NoStepIndex.Tower.HasRank

/-! # The heap in the tower

The model of the heap interface `HeapG` (`NoStepIndex/Program/Heap.lean`) in the propositions of
the tower, with the base algebra `B := HeapCam Loc Val × G`: the heap algebra
(`NoStepIndex/Algebra/HeapCam.lean`) for arbitrary types `Loc` and `Val`, next to an arbitrary
unital algebra `G` of further first-order ghost state.

* `heapInterp σ` owns the base `(HeapCam.auth σ, unit)`: the authority of `σ` at every location;
* `pointsTo l v` owns the base `(HeapCam.frag l v, unit)`;
* `ownG g` owns the base `(unit, g)`.

All four laws of `HeapG` hold unconditionally (`instHeapG`): lookup and exclusivity from validity,
update and allocation as frame-preserving updates of the base (`World.base_update`). Everything
here lives in the base, so it fits at every rank (`fits_heapInterp`, ...) and has the rank
`Rank.zero` for rank inference (`HasRank.heapInterp`, ...).

The last section gives the initial resources of a run: for a heap `σ` and a list `ls` of
distinct locations allocated in `σ`, the valid base `heapInit σ ls g` owns the heap
interpretation of `σ`, the points-to assertions of `ls` and `ownG g` (`ownM_heapInit`);
`exists_heap_init_one` is the case of one cell. From these, points-to assertions of different
values do not entail each other (`not_pointsTo_entails`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u

/-! ## Updates of the base -/

section Base

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- An update of the base is an update of its base world. -/
theorem World.base_update {b b' : B} (h : b ~~> b') :
    (World.base b : World I B U) ~~> World.base b' :=
  Update.prod (World.base b) h Update.id

end Base

/-! ## The instance -/

section Instance

variable {I : Type u} [Rank I] {Loc Val G : Type u} [UCMRA G] {U : Type u → Type u}

/-- The base of the heap algebra and further ghost state `G` composes componentwise. -/
private theorem pair_op_pair (a₁ a₂ : HeapCam Loc Val) (g₁ g₂ : G) :
    ((a₁, g₁) • (a₂, g₂) : HeapCam Loc Val × G) = (a₁ • a₂, g₁ • g₂) := rfl

/-- Lookup in the base: the authority and a fragment of `l` agree on the content of `l`. -/
private theorem lookup_of_valid_base {σ : Heap Loc Val} {l : Loc} {v : Val}
    (hv : ✓ ((World.base (HeapCam.auth σ, unit) : World I (HeapCam Loc Val × G) U) •
      World.base (HeapCam.frag l v, unit))) : σ l = some v := by
  rw [World.base_op, World.base_valid_iff, pair_op_pair] at hv
  exact HeapCam.lookup_of_valid_auth_op_frag hv.1

/-- The heap of the tower: the heap algebra in the base, next to further ghost state `G`. -/
instance instHeapG : HeapG (IProp I (HeapCam Loc Val × G) U) Loc Val where
  heapInterp σ := ownM (World.base (HeapCam.auth σ, unit))
  pointsTo l v := ownM (World.base (HeapCam.frag l v, unit))
  pointsTo_lookup :=
    (ownM_op _ _).2.trans <| (ownM_valid _).trans <| pure_mono lookup_of_valid_base
  pointsTo_exclusive := by
    refine (ownM_op _ _).2.trans (ownM_invalid _ fun hv => ?_)
    rw [World.base_op, World.base_valid_iff, pair_op_pair] at hv
    exact HeapCam.not_valid_frag_op_frag hv.1
  heap_update {σ l v} w := by
    have hup : (World.base (HeapCam.auth σ, unit) • World.base (HeapCam.frag l v, unit) :
        World I (HeapCam Loc Val × G) U) ~~>
          World.base (HeapCam.auth (σ.set l (some w)), unit) •
            World.base (HeapCam.frag l w, unit) := by
      rw [World.base_op, World.base_op, pair_op_pair, pair_op_pair]
      exact World.base_update (Update.prod _
        (HeapCam.auth_op_frag_update (Heap.set_self σ l _) fun _ h => Heap.set_of_ne σ _ h)
        Update.id)
    exact (ownM_op _ _).2.trans <| (bupd_ownM_update hup).trans <| bupd_mono (ownM_op _ _).1
  heap_alloc {σ l} v hσ := by
    have hup : (World.base (HeapCam.auth σ, unit) : World I (HeapCam Loc Val × G) U) ~~>
          World.base (HeapCam.auth (σ.set l (some v)), unit) •
            World.base (HeapCam.frag l v, unit) := by
      rw [World.base_op, pair_op_pair, unit_left_id]
      exact World.base_update (Update.prod _
        (HeapCam.auth_alloc_update hσ (Heap.set_self σ l _) fun _ h => Heap.set_of_ne σ _ h)
        Update.id)
    exact (bupd_ownM_update hup).trans <| bupd_mono (ownM_op _ _).1

variable {σ : Heap Loc Val} {l : Loc} {v : Val}

/-- The unfolding of the heap interpretation. -/
theorem heapInterp_eq :
    (HeapG.heapInterp σ : IProp I (HeapCam Loc Val × G) U) =
      ownM (World.base (HeapCam.auth σ, unit)) := rfl

/-- The unfolding of the points-to assertion. -/
theorem pointsTo_eq :
    (HeapG.pointsTo l v : IProp I (HeapCam Loc Val × G) U) =
      ownM (World.base (HeapCam.frag l v, unit)) := rfl

end Instance

/-! ## Further ghost state -/

section Ghost

variable {I : Type u} [Rank I] {Loc Val G : Type u} [UCMRA G] {U : Type u → Type u}

/-- Ownership of the ghost resource `g` of `G`, in the base. (The rank type `I`, the heap types
`Loc` and `Val` and the labels `U` are implicit: they are read off the expected type.) -/
def ownG (g : G) : IProp I (HeapCam Loc Val × G) U := ownM (World.base (unit, g))

variable {g g₁ g₂ g' : G}

/-- Ownership of a composition is the separating conjunction of the ownerships. -/
theorem ownG_op (g₁ g₂ : G) :
    (ownG (g₁ • g₂) : IProp I (HeapCam Loc Val × G) U) ⊣⊢ ownG g₁ ∗ ownG g₂ := by
  have e : (World.base (unit, g₁ • g₂) : World I (HeapCam Loc Val × G) U) =
      (World.base (unit, g₁) • World.base (unit, g₂) : World I (HeapCam Loc Val × G) U) := by
    rw [World.base_op, pair_op_pair, unit_left_id]
  unfold ownG
  rw [e]
  exact ownM_op _ _

/-- Owned ghost resources are valid. -/
theorem ownG_valid (g : G) : (ownG g : IProp I (HeapCam Loc Val × G) U) ⊢ ⌜✓ g⌝ :=
  (ownM_valid _).trans <| pure_mono fun hv => (World.base_valid_iff.mp hv).2

/-- A frame-preserving update of `G` is a basic update of its ownership. -/
theorem ownG_update (h : g ~~> g') :
    (ownG g : IProp I (HeapCam Loc Val × G) U) ⊢ |==> ownG g' :=
  bupd_ownM_update (World.base_update (Update.prod _ Update.id h))

/-- The unit of `G` is always owned. -/
theorem ownG_unit : ⊢ (ownG (unit : G) : IProp I (HeapCam Loc Val × G) U) :=
  emp_entails_iff.mpr ⟨unit_valid, ord_refl _⟩

end Ghost

/-! ## Ranks: everything lives in the base -/

section Rank

variable {I : Type u} [Rank I] {Loc Val G : Type u} [UCMRA G] {U : Type u → Type u}

/-- The heap interpretation fits at every rank. -/
theorem fits_heapInterp (r : I) (σ : Heap Loc Val) :
    Fits r (HeapG.heapInterp σ : IProp I (HeapCam Loc Val × G) U) :=
  fits_ownM (livesBelow_base r _)

/-- A points-to assertion fits at every rank. -/
theorem fits_pointsTo (r : I) (l : Loc) (v : Val) :
    Fits r (HeapG.pointsTo l v : IProp I (HeapCam Loc Val × G) U) :=
  fits_ownM (livesBelow_base r _)

/-- Ownership of further ghost state fits at every rank. -/
theorem fits_ownG (r : I) (g : G) : Fits r (ownG g : IProp I (HeapCam Loc Val × G) U) :=
  fits_ownM (livesBelow_base r _)

namespace HasRank

/-- The heap interpretation has the least rank. -/
instance heapInterp (σ : Heap Loc Val) :
    HasRank (HeapG.heapInterp σ : IProp I (HeapCam Loc Val × G) U) Rank.zero :=
  ⟨fits_heapInterp _ σ⟩

/-- A points-to assertion has the least rank. -/
instance pointsTo (l : Loc) (v : Val) :
    HasRank (HeapG.pointsTo l v : IProp I (HeapCam Loc Val × G) U) Rank.zero :=
  ⟨fits_pointsTo _ l v⟩

/-- Ownership of further ghost state has the least rank. -/
instance ownG (g : G) :
    HasRank (NoStepIndex.ownG g : IProp I (HeapCam Loc Val × G) U) Rank.zero :=
  ⟨fits_ownG _ g⟩

end HasRank

/-- Rank inference sees through the heap assertions. -/
example (σ : Heap Loc Val) (l : Loc) (v : Val) (g : G) :
    HasRank (iprop(HeapG.heapInterp σ ∗ HeapG.pointsTo l v ∗ ownG g) :
      IProp I (HeapCam Loc Val × G) U) Rank.zero := inferInstance

end Rank

/-! ## Initial resources -/

section Init

variable {I : Type u} [Rank I] {Loc Val G : Type u} [UCMRA G] {U : Type u → Type u}

/-- The initial base resource of a run: the authority of the heap `σ`, the fragments of the
locations of `ls` at their content in `σ`, and the ghost resource `g`. -/
def heapInit (σ : Heap Loc Val) (ls : List Loc) (g : G) : HeapCam Loc Val × G :=
  (HeapCam.auth σ • HeapCam.frags σ ls, g)

variable {σ : Heap Loc Val} {ls : List Loc} {g : G}

/-- The initial base resource is valid if its ghost resource is. -/
theorem heapInit_valid (σ : Heap Loc Val) (ls : List Loc) (hg : ✓ g) : ✓ heapInit σ ls g :=
  ⟨HeapCam.auth_op_frags_valid σ ls, hg⟩

/-- The fragments of a list of distinct allocated locations own their points-to assertions. -/
theorem ownM_frags (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    ownM (World.base (HeapCam.frags σ ls, unit) : World I (HeapCam Loc Val × G) U) ⊢
      [∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v := by
  induction ls with
  | nil =>
    rw [HeapCam.frags_nil]
    exact BigSepL.bigSepL_nil.2
  | cons l ls ih =>
    obtain ⟨hl, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hls l List.mem_cons_self)
    have hsplit : (World.base (HeapCam.frags σ (l :: ls), unit) :
        World I (HeapCam Loc Val × G) U) =
          (World.base (HeapCam.frag l v, unit) • World.base (HeapCam.frags σ ls, unit) :
            World I (HeapCam Loc Val × G) U) := by
      rw [World.base_op, HeapCam.frags_cons hl hv, pair_op_pair, unit_left_id]
    rw [hsplit]
    refine (ownM_op _ _).1.trans <| (sep_mono ?_ (ih hnd fun l' h => hls l'
      (List.mem_cons_of_mem _ h))).trans (BigSepL.bigSepL_cons
        (Φ := fun _ l => iprop(∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v))).2
    iintro H
    iexists v
    isplitr
    · ipureintro; exact hv
    · iexact H

/-- The initial resources: for a heap `σ`, a list `ls` of distinct locations allocated in `σ`
and a ghost resource `g`, ownership of the base `heapInit σ ls g` gives the heap interpretation
of `σ`, the points-to assertions of the locations of `ls`, and `ownG g`. -/
theorem ownM_heapInit (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    ownM (World.base (heapInit σ ls g) : World I (HeapCam Loc Val × G) U) ⊢
      HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
        ownG g := by
  have hsplit : (World.base (heapInit σ ls g) : World I (HeapCam Loc Val × G) U) =
      (World.base (HeapCam.auth σ, unit) •
        (World.base (HeapCam.frags σ ls, unit) • World.base (unit, g)) :
          World I (HeapCam Loc Val × G) U) := by
    rw [World.base_op, World.base_op, pair_op_pair, pair_op_pair, unit_right_id, unit_left_id,
      unit_left_id]
    rfl
  rw [hsplit]
  exact (ownM_op _ _).1.trans <| sep_mono .rfl <| (ownM_op _ _).1.trans <|
    sep_mono (ownM_frags hnd hls) .rfl

/-- The initial resources, as an existence statement: some valid base owns the heap
interpretation of `σ`, the points-to assertions of `ls` and `ownG g`. -/
theorem exists_heap_init (σ : Heap Loc Val) (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none)
    (hg : ✓ g) : ∃ b : HeapCam Loc Val × G, ✓ b ∧
      (ownM (World.base b : World I (HeapCam Loc Val × G) U) ⊢
        HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
          ownG g) :=
  ⟨heapInit σ ls g, heapInit_valid σ ls hg, ownM_heapInit hnd hls⟩

/-- The initial resources for one cell: some valid base owns the heap interpretation of `σ` and
the points-to assertion of the location `l`, at its content in `σ`. -/
theorem exists_heap_init_one {l : Loc} {v : Val} (hσ : σ l = some v) :
    ∃ b : HeapCam Loc Val × G, ✓ b ∧
      (ownM (World.base b : World I (HeapCam Loc Val × G) U) ⊢
        HeapG.heapInterp σ ∗ HeapG.pointsTo l v) := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := I) (U := U) (g := (unit : G)) σ (ls := [l])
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
    ¬((HeapG.pointsTo l v : IProp I (HeapCam Loc Val × G) U) ⊢ HeapG.pointsTo l w) := by
  intro hvw
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := G) (U := U)
    (σ := fun _ => some v) (l := l) rfl
  have H := hinit.trans ((sep_mono_right hvw).trans HeapG.pointsTo_lookup)
  exact h (Option.some.inj (H _ ⟨World.base_valid_iff.2 hb, ord_refl _⟩).1)

end Init

end NoStepIndex

end
