import NoStepIndex.Algebra.RegCam
import NoStepIndex.Program.Tokens
import NoStepIndex.Tower.Heap

/-! # Tokens in the tower

The model of the token interface `TokenG` (`NoStepIndex/Program/Tokens.lean`) in the
propositions of the tower, with the base algebra `HeapCam Loc Val × RegCam H` of
`NoStepIndex/Tower/Heap.lean`: the further ghost state `G` of the heap is the registry algebra
`RegCam H` (`NoStepIndex/Algebra/RegCam.lean`), for an arbitrary type `H` of instance data.
Through `ownG`:

* `tokAuth γ hs` owns `RegCam.auth γ hs`;
* `tok γ h` owns `RegCam.tok γ h`, its own core, so it is persistent;
* `tokFree γs` owns `RegCam.free γs`.

The laws of `TokenG` hold unconditionally (`instTokenG`): the registration of a token from
validity, registration as a frame-preserving update of the base, and taking a registry from an
equation of the algebra. Everything here lives in the base, so it fits at every rank
(`fits_tokAuth`, `fits_tok`, `fits_tokFree`) and has the rank `Rank.zero` for rank inference
(`HasRank.tokAuth`, `HasRank.tok`, `HasRank.tokFree`): a token is held by code of any rank.

The last section gives the initial resources of a run with tokens: the valid base
`heapInit σ ls (RegCam.free [])` owns the heap interpretation of `σ`, the points-to assertions of
`ls` and `tokFree []` (`ownM_heapInit_tokFree`, `exists_heap_init_tokFree`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u

/-! ## The instance -/

section Instance

variable {I : Type u} [Rank I] {Loc Val H : Type u} {U : Type u → Type u}

/-- The base world of a persistent base resource is persistent (for the tokens). -/
instance World.base_coreId {B : Type u} [UCMRA B] (b : B) [CoreId b] :
    CoreId (World.base b : World I B U) :=
  Prod.instCoreIdPair

/-- The tokens of the tower: the registry algebra as the further ghost state of the heap. -/
instance instTokenG : TokenG (IProp I (HeapCam Loc Val × RegCam H) U) H where
  tokAuth γ hs := ownG (RegCam.auth γ hs)
  tok γ h := ownG (RegCam.tok γ h)
  tokFree γs := ownG (RegCam.free γs)
  tok_persistent γ h := ownM_persistent _
  tokAuth_tok :=
    (ownG_op _ _).2.trans <| (ownG_valid _).trans <| pure_mono RegCam.mem_of_valid_auth_op_tok
  tokAuth_alloc h :=
    (ownG_update (RegCam.auth_update_tok h)).trans <| bupd_mono (ownG_op _ _).1
  tokFree_take hγ := by
    show ownG _ ⊢ ownG _ ∗ ownG _
    rw [RegCam.free_eq_op_auth hγ]
    exact (ownG_op _ _).1

variable {γ : Nat} {γs : List Nat} {h : H} {hs : List H}

/-- The unfolding of the authority of a registry. -/
theorem tokAuth_eq :
    (tokAuth γ hs : IProp I (HeapCam Loc Val × RegCam H) U) = ownG (RegCam.auth γ hs) := rfl

/-- The unfolding of a token. -/
theorem tok_eq : (tok γ h : IProp I (HeapCam Loc Val × RegCam H) U) = ownG (RegCam.tok γ h) :=
  rfl

/-- The unfolding of the free registries. -/
theorem tokFree_eq :
    (tokFree γs : IProp I (HeapCam Loc Val × RegCam H) U) = ownG (RegCam.free γs) := rfl

end Instance

/-! ## Ranks: everything lives in the base -/

section Rank

variable {I : Type u} [Rank I] {Loc Val H : Type u} {U : Type u → Type u}

/-- The authority of a registry fits at every rank. -/
theorem fits_tokAuth (r : I) (γ : Nat) (hs : List H) :
    Fits r (tokAuth γ hs : IProp I (HeapCam Loc Val × RegCam H) U) :=
  fits_ownG r _

/-- A token fits at every rank. -/
theorem fits_tok (r : I) (γ : Nat) (h : H) :
    Fits r (tok γ h : IProp I (HeapCam Loc Val × RegCam H) U) :=
  fits_ownG r _

/-- The free registries fit at every rank. -/
theorem fits_tokFree (r : I) (γs : List Nat) :
    Fits r (tokFree γs : IProp I (HeapCam Loc Val × RegCam H) U) :=
  fits_ownG r _

namespace HasRank

/-- The authority of a registry has the least rank. -/
instance tokAuth (γ : Nat) (hs : List H) :
    HasRank (NoStepIndex.tokAuth γ hs : IProp I (HeapCam Loc Val × RegCam H) U) Rank.zero :=
  ⟨fits_tokAuth _ γ hs⟩

/-- A token has the least rank. -/
instance tok (γ : Nat) (h : H) :
    HasRank (NoStepIndex.tok γ h : IProp I (HeapCam Loc Val × RegCam H) U) Rank.zero :=
  ⟨fits_tok _ γ h⟩

/-- The free registries have the least rank. -/
instance tokFree (γs : List Nat) :
    HasRank (NoStepIndex.tokFree γs : IProp I (HeapCam Loc Val × RegCam H) U) Rank.zero :=
  ⟨fits_tokFree _ γs⟩

end HasRank

/-- Rank inference sees through the tokens. -/
example (γ : Nat) (hs : List H) (h : H) (l : Loc) (v : Val) :
    HasRank (iprop(tokAuth γ hs ∗ tok γ h ∗ HeapG.pointsTo l v ∗ tokFree [γ]) :
      IProp I (HeapCam Loc Val × RegCam H) U) Rank.zero := inferInstance

end Rank

/-! ## Initial resources -/

section Init

variable {I : Type u} [Rank I] {Loc Val H : Type u} {U : Type u → Type u}
  {σ : Heap Loc Val} {ls : List Loc}

/-- The initial base resource with tokens is valid. -/
theorem heapInit_tokFree_valid (σ : Heap Loc Val) (ls : List Loc) :
    ✓ heapInit σ ls (RegCam.free [] : RegCam H) :=
  heapInit_valid σ ls (RegCam.free_valid [])

/-- The initial resources with tokens: for a heap `σ` and a list `ls` of distinct locations
allocated in `σ`, ownership of the base `heapInit σ ls (RegCam.free [])` gives the heap
interpretation of `σ`, the points-to assertions of the locations of `ls`, and `tokFree []`. -/
theorem ownM_heapInit_tokFree (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    ownM (World.base (heapInit σ ls (RegCam.free [])) :
        World I (HeapCam Loc Val × RegCam H) U) ⊢
      HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
        tokFree [] :=
  ownM_heapInit hnd hls

/-- The initial resources with tokens, as an existence statement: some valid base owns the heap
interpretation of `σ`, the points-to assertions of `ls` and `tokFree []`. -/
theorem exists_heap_init_tokFree (σ : Heap Loc Val) (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ l ≠ none) : ∃ b : HeapCam Loc Val × RegCam H, ✓ b ∧
      (ownM (World.base b : World I (HeapCam Loc Val × RegCam H) U) ⊢
        HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
          tokFree []) :=
  ⟨heapInit σ ls (RegCam.free []), heapInit_tokFree_valid σ ls, ownM_heapInit_tokFree hnd hls⟩

end Init

end NoStepIndex

end
