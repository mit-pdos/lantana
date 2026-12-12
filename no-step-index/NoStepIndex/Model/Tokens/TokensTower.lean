module

public import NoStepIndex.Model.Tokens.RegCam
public import NoStepIndex.Model.Tokens.Tokens
public import NoStepIndex.Model.Heap.HeapTower

/-! # Tokens in the tower

The model of the token interface `TokenG` (`NoStepIndex/Model/Tokens/Tokens.lean`) in the
propositions of the tower, for any base `B` that has the registry algebra `RegCam H`
(`NoStepIndex/Model/Tokens/RegCam.lean`) as a component (`TokenIn H B`, a component in the sense of
`NoStepIndex/Model/Ghost/Base.lean` from which the type `H` of instance data is read), and any
ghost state `GF`:

* `tokAuth γ hs` owns `RegCam.auth γ hs`;
* `tok γ h` owns `RegCam.tok γ h`, its own core, so it is persistent;
* `tkt γ h` owns `RegCam.tkt γ h` (the ticket interface `TicketG`), exclusive;
* `tokFree γs` owns `RegCam.free γs`.

The laws of `TokenG` and of `TicketG` hold unconditionally (`instTokenG`, `instTicketG`): the
registration of a token from validity, registration (with a ticket, for an instance not
registered yet) as a frame-preserving update of the component, the exclusivity of a ticket from
validity, and taking a registry from an equation of the algebra. Everything here lives in the
base, so it fits at every rank (`fits_tokAuth`, `fits_tok`, `fits_tkt`, `fits_tokFree`) and has the
rank `Rank.zero` for rank inference (`HasRank.tokAuth`, `HasRank.tok`, `HasRank.tkt`,
`HasRank.tokFree`): a token and a ticket are held by code of any rank.

The last section gives the initial resources of a run with tokens, at a base that is a product
of the heap algebra and a base with tokens: the valid base
`heapInit σ ls (BaseIn.inj (RegCam.free []))` owns the heap interpretation of `σ`, the points-to
assertions of `ls` and `tokFree []` (`ownBase_heapInit_tokFree`, `exists_heap_init_tokFree`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u v

/-! ## The registry algebra in the base -/

/-- The base `B` has tokens: the registry algebra `RegCam H` is a component of it. The type `H`
of instance data is read off `B`. -/
class TokenIn (H : outParam (Type v)) (B : Type v) [UCMRA B] extends BaseIn (RegCam H) B

namespace TokenIn

variable {H B₁ B₂ : Type v} [UCMRA B₁] [UCMRA B₂]

/-- The registry algebra has tokens. -/
instance refl : TokenIn H (RegCam H) := { toBaseIn := BaseIn.refl }

/-- A product has tokens when its left factor has. -/
instance left [TokenIn H B₁] : TokenIn H (B₁ × B₂) := { toBaseIn := BaseIn.left }

/-- A product has tokens when its right factor has. -/
instance right [TokenIn H B₂] : TokenIn H (B₁ × B₂) := { toBaseIn := BaseIn.right }

end TokenIn

/-! ## The instance -/

section Instance

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {H : Type v} [TokenIn H B]

/-- The tokens of the tower: the registry algebra, a component of the base. -/
instance instTokenG : TokenG (IProp I B GF) H where
  tokAuth γ hs := ownBaseIn (RegCam.auth γ hs)
  tok γ h := ownBaseIn (RegCam.tok γ h)
  tokFree γs := ownBaseIn (RegCam.free γs : RegCam H)
  tok_persistent γ h := inferInstanceAs (Persistent (ownBaseIn (RegCam.tok γ h)))
  tokAuth_tok :=
    ownBaseIn_op.2.trans <| ownBaseIn_valid.trans <| pure_mono RegCam.mem_of_valid_auth_op_tok
  tokAuth_alloc h :=
    (ownBaseIn_update (RegCam.auth_update_tok h)).trans <| bupd_mono ownBaseIn_op.1
  tokFree_take hγ := by
    change ownBaseIn _ ⊢ ownBaseIn _ ∗ ownBaseIn _
    rw [RegCam.free_eq_op_auth hγ]
    exact ownBaseIn_op.1

/-- The tickets of the tower: the tickets of the registry algebra. -/
instance instTicketG : TicketG (IProp I B GF) H where
  tkt γ h := ownBaseIn (RegCam.tkt γ h)
  tkt_exclusive :=
    ownBaseIn_op.2.trans <| ownBaseIn_valid.trans <|
      pure_elim' fun hv => (RegCam.not_valid_tkt_op_tkt hv).elim
  tokAuth_alloc_tkt hh :=
    (ownBaseIn_update (RegCam.auth_update_tok_tkt hh)).trans <| bupd_mono <|
      ownBaseIn_op.1.trans <| (sep_mono_left ownBaseIn_op.1).trans sep_assoc.1

variable {γ : Nat} {γs : List Nat} {h : H} {hs : List H}

/-- The unfolding of the authority of a registry. -/
theorem tokAuth_eq : (tokAuth γ hs : IProp I B GF) = ownBaseIn (RegCam.auth γ hs) := rfl

/-- The unfolding of a token. -/
theorem tok_eq : (tok γ h : IProp I B GF) = ownBaseIn (RegCam.tok γ h) := rfl

/-- The unfolding of a ticket. -/
theorem tkt_eq : (tkt γ h : IProp I B GF) = ownBaseIn (RegCam.tkt γ h) := rfl

/-- The unfolding of the free registries. -/
theorem tokFree_eq :
    (tokFree γs : IProp I B GF) = ownBaseIn (RegCam.free γs : RegCam H) := rfl

end Instance

/-! ## Ranks: everything lives in the base -/

section Rank

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {H : Type v} [TokenIn H B]

/-- The authority of a registry fits at every rank. -/
theorem fits_tokAuth (r : I) (γ : Nat) (hs : List H) : Fits r (tokAuth γ hs : IProp I B GF) :=
  fits_ownBaseIn r _

/-- A token fits at every rank. -/
theorem fits_tok (r : I) (γ : Nat) (h : H) : Fits r (tok γ h : IProp I B GF) :=
  fits_ownBaseIn r _

/-- A ticket fits at every rank. -/
theorem fits_tkt (r : I) (γ : Nat) (h : H) : Fits r (tkt γ h : IProp I B GF) :=
  fits_ownBaseIn r _

/-- The free registries fit at every rank. -/
theorem fits_tokFree (r : I) (γs : List Nat) : Fits r (tokFree γs : IProp I B GF) :=
  fits_ownBaseIn r _

namespace HasRank

/-- The authority of a registry has the least rank. -/
instance tokAuth (γ : Nat) (hs : List H) :
    HasRank (NoStepIndex.tokAuth γ hs : IProp I B GF) Rank.zero :=
  ⟨fits_tokAuth _ γ hs⟩

/-- A token has the least rank. -/
instance tok (γ : Nat) (h : H) : HasRank (NoStepIndex.tok γ h : IProp I B GF) Rank.zero :=
  ⟨fits_tok _ γ h⟩

/-- A ticket has the least rank. -/
instance tkt (γ : Nat) (h : H) : HasRank (NoStepIndex.tkt γ h : IProp I B GF) Rank.zero :=
  ⟨fits_tkt _ γ h⟩

/-- The free registries have the least rank. -/
instance tokFree (γs : List Nat) :
    HasRank (NoStepIndex.tokFree γs : IProp I B GF) Rank.zero :=
  ⟨fits_tokFree _ γs⟩

end HasRank

/-- Rank inference sees through the tokens, next to a heap. -/
example {Loc Val : Type v} (γ : Nat) (hs : List H) (h : H) (l : Loc) (v : Val) :
    HasRank (iprop(tokAuth γ hs ∗ tok γ h ∗ tkt γ h ∗ HeapG.pointsTo l v ∗ tokFree [γ]) :
      IProp I (HeapCam Loc Val × RegCam H) GF) Rank.zero := inferInstance

/-- Tokens next to further first-order ghost state `G'`: a component of a product. -/
example {Loc Val G' : Type v} [UCMRA G'] (γ : Nat) (h : H) :
    HasRank (iprop(tok γ h ∗ tokFree [γ]) :
      IProp I (HeapCam Loc Val × (RegCam H × G')) GF) Rank.zero := inferInstance

end Rank

/-! ## Initial resources -/

section Init

variable {I : Type u} [Rank I] {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
  {Loc Val H G : Type v} [UCMRA G] [TokenIn H G] {σ : Heap Loc Val} {ls : List Loc}

/-- The initial base resource with tokens is valid. -/
theorem heapInit_tokFree_valid (σ : Heap Loc Val) (ls : List Loc) :
    ✓ heapInit σ ls (BaseIn.inj (RegCam.free [] : RegCam H) : G) :=
  heapInit_valid σ ls (BaseIn.valid_inj_iff.2 (RegCam.free_valid []))

/-- The initial resources with tokens: for a heap `σ` and a list `ls` of distinct locations
allocated in `σ`, ownership of the base `heapInit σ ls (BaseIn.inj (RegCam.free []))` gives the
heap interpretation of `σ`, the points-to assertions of the locations of `ls`, and
`tokFree []`. -/
theorem ownBase_heapInit_tokFree (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ l ≠ none) :
    (ownBase (heapInit σ ls (BaseIn.inj (RegCam.free [] : RegCam H) : G)) :
        IProp I (HeapCam Loc Val × G) GF) ⊢
      HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
        tokFree [] :=
  ownBase_heapInit hnd hls

/-- The initial resources with tokens, as an existence statement: some valid base owns the heap
interpretation of `σ`, the points-to assertions of `ls` and `tokFree []`. -/
theorem exists_heap_init_tokFree (σ : Heap Loc Val) (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ l ≠ none) : ∃ b : HeapCam Loc Val × G, ✓ b ∧
      ((ownBase b : IProp I (HeapCam Loc Val × G) GF) ⊢
        HeapG.heapInterp σ ∗ ([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ HeapG.pointsTo l v) ∗
          tokFree []) :=
  ⟨heapInit σ ls (BaseIn.inj (RegCam.free [])), heapInit_tokFree_valid σ ls,
    ownBase_heapInit_tokFree hnd hls⟩

end Init

end NoStepIndex

end

end
