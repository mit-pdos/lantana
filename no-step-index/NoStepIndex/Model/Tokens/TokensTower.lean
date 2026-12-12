import NoStepIndex.Model.Tokens.RegCam
import NoStepIndex.Model.Tokens.Tokens
import NoStepIndex.Model.Heap.HeapTower

/-! # Tokens in the tower

The model of the token interface `TokenG` (`NoStepIndex/Model/Tokens/Tokens.lean`) in the
propositions of the tower, with the base algebra `HeapCam Loc Val × G` of
`NoStepIndex/Model/Heap/HeapTower.lean`, when the further ghost state `G` of the heap contains the
registry algebra `RegCam H` (`NoStepIndex/Model/Tokens/RegCam.lean`), for an arbitrary type `H` of
instance data: `RegCamIn H G`, an injection of `RegCam H` into `G` that preserves composition,
validity, frame-preserving updates and the elements that are their own core. The registry algebra
itself is an instance (`RegCamIn.self`), and so is its product with any further ghost state
(`RegCamIn.prod`). Through `ownG` of the injection `RegCamIn.inj`:

* `tokAuth γ hs` owns `RegCam.auth γ hs`;
* `tok γ h` owns `RegCam.tok γ h`, its own core, so it is persistent;
* `tkt γ h` owns `RegCam.tkt γ h` (the ticket interface `TicketG`), exclusive;
* `tokFree γs` owns `RegCam.free γs`.

The laws of `TokenG` and of `TicketG` hold unconditionally (`instTokenG`, `instTicketG`): the
registration of a token from validity, registration (with a ticket, for an instance not
registered yet) as a frame-preserving update of the base, the exclusivity of a ticket from
validity, and taking a registry from an equation of the algebra. Everything here lives in the
base, so it fits at every rank (`fits_tokAuth`, `fits_tok`, `fits_tkt`, `fits_tokFree`) and has the
rank `Rank.zero` for rank inference (`HasRank.tokAuth`, `HasRank.tok`, `HasRank.tkt`,
`HasRank.tokFree`): a token and a ticket are held by code of any rank.

The last section gives the initial resources of a run with tokens: the valid base
`heapInit σ ls (RegCamIn.inj (RegCam.free []))` owns the heap interpretation of `σ`, the
points-to assertions of `ls` and `tokFree []` (`ownM_heapInit_tokFree`,
`exists_heap_init_tokFree`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u v

/-! ## The registry algebra in the ghost state -/

/-- The registry algebra `RegCam H` is a component of the ghost state `G`: an injection that
preserves composition, preserves and reflects validity, and preserves frame-preserving updates
and the elements that are their own core. The type `H` of instance data is read off `G`. -/
class RegCamIn (H : outParam (Type u)) (G : Type u) [UCMRA G] where
  /-- The injection of the registry algebra. -/
  inj : RegCam H → G
  /-- The injection preserves composition. -/
  inj_op (a b : RegCam H) : inj (a • b) = inj a • inj b
  /-- The injection preserves and reflects validity. -/
  valid_inj_iff {a : RegCam H} : ✓ inj a ↔ ✓ a
  /-- The injection preserves frame-preserving updates. -/
  inj_update {a b : RegCam H} : a ~~> b → inj a ~~> inj b
  /-- The injection preserves the elements that are their own core. -/
  coreId_inj (a : RegCam H) [CoreId a] : CoreId (inj a)

namespace RegCamIn

variable {H : Type u}

/-- The registry algebra is a component of itself. -/
instance self : RegCamIn H (RegCam H) where
  inj a := a
  inj_op _ _ := rfl
  valid_inj_iff := .rfl
  inj_update h := h
  coreId_inj _ h := h

/-- The registry algebra is a component of its product with any further ghost state. -/
instance prod {G : Type u} [UCMRA G] : RegCamIn H (RegCam H × G) where
  inj a := (a, unit)
  inj_op _ _ := Prod.ext rfl unit_left_id.symm
  valid_inj_iff := ⟨fun h => h.1, fun h => ⟨h, unit_valid⟩⟩
  inj_update h := Update.prod _ h Update.id
  coreId_inj _ _ := inferInstance

end RegCamIn

/-! ## The instance -/

section Instance

variable {I : Type u} [Rank I] {Loc Val H G : Type v} [UCMRA G] [RegCamIn H G]
  {U : Type (max u v) → Type (max u v)}

/-- Ownership of the injection of a composition of the registry algebra is the separating
conjunction of the ownerships. -/
theorem ownG_inj_op (a b : RegCam H) :
    (ownG (RegCamIn.inj (a • b) : G) : IProp I (HeapCam Loc Val × G) U) ⊣⊢
      ownG (RegCamIn.inj a : G) ∗ ownG (RegCamIn.inj b : G) := by
  rw [RegCamIn.inj_op]
  exact ownG_op _ _

/-- An owned element of the registry algebra is valid. -/
theorem ownG_inj_valid (a : RegCam H) :
    (ownG (RegCamIn.inj a : G) : IProp I (HeapCam Loc Val × G) U) ⊢ ⌜✓ a⌝ :=
  (ownG_valid _).trans <| pure_mono RegCamIn.valid_inj_iff.1

/-- A frame-preserving update of the registry algebra is a basic update of its ownership. -/
theorem ownG_inj_update {a b : RegCam H} (h : a ~~> b) :
    (ownG (RegCamIn.inj a : G) : IProp I (HeapCam Loc Val × G) U) ⊢
      |==> ownG (RegCamIn.inj b : G) :=
  ownG_update (RegCamIn.inj_update h)

/-- The tokens of the tower: the registry algebra in the further ghost state of the heap. -/
instance instTokenG : TokenG (IProp I (HeapCam Loc Val × G) U) H where
  tokAuth γ hs := ownG (RegCamIn.inj (RegCam.auth γ hs) : G)
  tok γ h := ownG (RegCamIn.inj (RegCam.tok γ h) : G)
  tokFree γs := ownG (RegCamIn.inj (RegCam.free γs) : G)
  tok_persistent γ h := have := RegCamIn.coreId_inj (G := G) (RegCam.tok γ h); ownM_persistent _
  tokAuth_tok :=
    (ownG_inj_op _ _).2.trans <| (ownG_inj_valid _).trans <|
      pure_mono RegCam.mem_of_valid_auth_op_tok
  tokAuth_alloc h :=
    (ownG_inj_update (RegCam.auth_update_tok h)).trans <| bupd_mono (ownG_inj_op _ _).1
  tokFree_take hγ := by
    show ownG _ ⊢ ownG _ ∗ ownG _
    rw [RegCam.free_eq_op_auth hγ]
    exact (ownG_inj_op _ _).1

/-- The tickets of the tower: the tickets of the registry algebra. -/
instance instTicketG : TicketG (IProp I (HeapCam Loc Val × G) U) H where
  tkt γ h := ownG (RegCamIn.inj (RegCam.tkt γ h) : G)
  tkt_exclusive :=
    (ownG_inj_op _ _).2.trans <| (ownG_inj_valid _).trans <|
      pure_elim' fun hv => (RegCam.not_valid_tkt_op_tkt hv).elim
  tokAuth_alloc_tkt hh :=
    (ownG_inj_update (RegCam.auth_update_tok_tkt hh)).trans <| bupd_mono <|
      (ownG_inj_op _ _).1.trans <| (sep_mono_left (ownG_inj_op _ _).1).trans sep_assoc.1

variable {γ : Nat} {γs : List Nat} {h : H} {hs : List H}

/-- The unfolding of the authority of a registry. -/
theorem tokAuth_eq :
    (tokAuth γ hs : IProp I (HeapCam Loc Val × G) U) =
      ownG (RegCamIn.inj (RegCam.auth γ hs) : G) := rfl

/-- The unfolding of a token. -/
theorem tok_eq :
    (tok γ h : IProp I (HeapCam Loc Val × G) U) = ownG (RegCamIn.inj (RegCam.tok γ h) : G) :=
  rfl

/-- The unfolding of a ticket. -/
theorem tkt_eq :
    (tkt γ h : IProp I (HeapCam Loc Val × G) U) = ownG (RegCamIn.inj (RegCam.tkt γ h) : G) :=
  rfl

/-- The unfolding of the free registries. -/
theorem tokFree_eq :
    (tokFree γs : IProp I (HeapCam Loc Val × G) U) =
      ownG (RegCamIn.inj (RegCam.free γs) : G) := rfl

end Instance

/-! ## Ranks: everything lives in the base -/

section Rank

variable {I : Type u} [Rank I] {Loc Val H G : Type v} [UCMRA G] [RegCamIn H G]
  {U : Type (max u v) → Type (max u v)}

/-- The authority of a registry fits at every rank. -/
theorem fits_tokAuth (r : I) (γ : Nat) (hs : List H) :
    Fits r (tokAuth γ hs : IProp I (HeapCam Loc Val × G) U) :=
  fits_ownG r _

/-- A token fits at every rank. -/
theorem fits_tok (r : I) (γ : Nat) (h : H) :
    Fits r (tok γ h : IProp I (HeapCam Loc Val × G) U) :=
  fits_ownG r _

/-- A ticket fits at every rank. -/
theorem fits_tkt (r : I) (γ : Nat) (h : H) :
    Fits r (tkt γ h : IProp I (HeapCam Loc Val × G) U) :=
  fits_ownG r _

/-- The free registries fit at every rank. -/
theorem fits_tokFree (r : I) (γs : List Nat) :
    Fits r (tokFree γs : IProp I (HeapCam Loc Val × G) U) :=
  fits_ownG r _

namespace HasRank

/-- The authority of a registry has the least rank. -/
instance tokAuth (γ : Nat) (hs : List H) :
    HasRank (NoStepIndex.tokAuth γ hs : IProp I (HeapCam Loc Val × G) U) Rank.zero :=
  ⟨fits_tokAuth _ γ hs⟩

/-- A token has the least rank. -/
instance tok (γ : Nat) (h : H) :
    HasRank (NoStepIndex.tok γ h : IProp I (HeapCam Loc Val × G) U) Rank.zero :=
  ⟨fits_tok _ γ h⟩

/-- A ticket has the least rank. -/
instance tkt (γ : Nat) (h : H) :
    HasRank (NoStepIndex.tkt γ h : IProp I (HeapCam Loc Val × G) U) Rank.zero :=
  ⟨fits_tkt _ γ h⟩

/-- The free registries have the least rank. -/
instance tokFree (γs : List Nat) :
    HasRank (NoStepIndex.tokFree γs : IProp I (HeapCam Loc Val × G) U) Rank.zero :=
  ⟨fits_tokFree _ γs⟩

end HasRank

/-- Rank inference sees through the tokens. -/
example (γ : Nat) (hs : List H) (h : H) (l : Loc) (v : Val) :
    HasRank (iprop(tokAuth γ hs ∗ tok γ h ∗ tkt γ h ∗ HeapG.pointsTo l v ∗ tokFree [γ]) :
      IProp I (HeapCam Loc Val × G) U) Rank.zero := inferInstance

/-- Tokens next to further ghost state `G'`: the registry algebra as a component of a product. -/
example {G' : Type v} [UCMRA G'] (γ : Nat) (h : H) :
    HasRank (iprop(tok γ h ∗ tokFree [γ]) :
      IProp I (HeapCam Loc Val × (RegCam H × G')) U) Rank.zero := inferInstance

end Rank

/-! ## Initial resources -/

section Init

variable {I : Type u} [Rank I] {Loc Val H G : Type v} [UCMRA G] [RegCamIn H G]
  {U : Type (max u v) → Type (max u v)}
  {σ : Heap Loc Val} {ls : List Loc}

/-- The initial base resource with tokens is valid. -/
theorem heapInit_tokFree_valid (σ : Heap Loc Val) (ls : List Loc) :
    ✓ heapInit σ ls (RegCamIn.inj (RegCam.free [] : RegCam H) : G) :=
  heapInit_valid σ ls (RegCamIn.valid_inj_iff.2 (RegCam.free_valid []))

/-- The initial resources with tokens: for a heap `σ` and a list `ls` of distinct locations
allocated in `σ`, ownership of the base `heapInit σ ls (RegCamIn.inj (RegCam.free []))` gives the
heap interpretation of `σ`, the points-to assertions of the locations of `ls`, and
`tokFree []`. -/
theorem ownM_heapInit_tokFree (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    ownM (World.base (heapInit σ ls (RegCamIn.inj (RegCam.free [] : RegCam H) : G)) :
        World I (HeapCam Loc Val × G) U) ⊢
      HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
        tokFree [] :=
  ownM_heapInit hnd hls

/-- The initial resources with tokens, as an existence statement: some valid base owns the heap
interpretation of `σ`, the points-to assertions of `ls` and `tokFree []`. -/
theorem exists_heap_init_tokFree (σ : Heap Loc Val) (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ l ≠ none) : ∃ b : HeapCam Loc Val × G, ✓ b ∧
      (ownM (World.base b : World I (HeapCam Loc Val × G) U) ⊢
        HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
          tokFree []) :=
  ⟨heapInit σ ls (RegCamIn.inj (RegCam.free [])), heapInit_tokFree_valid σ ls,
    ownM_heapInit_tokFree hnd hls⟩

end Init

end NoStepIndex

end
