/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Ghost.Res
public import NoStepIndex.Tower.HasRank
public import NoStepIndex.Tower.Registry

/-! # Ownership of ghost state

`iOwn γ a : IProp I (GRes G) U` owns the element `a` of a camera of the ghost signature `G` at
the ghost name `γ`, in the base of the world. Its laws carry Iris-Lean's names: composition
(`iOwn_op`), validity as a pure fact (`iOwn_valid`, `iOwn_valid_op`), persistence of core
elements, allocation (`iOwn_alloc*`), updates (`iOwn_update*`), and the proof-mode instances.
Ownership lives in the base, so it fits at every rank (`fits_iOwn`, `HasRank.iOwn`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.Std ORA Pred ProofMode

universe u v

/-! ## Base worlds -/

namespace World

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

theorem base_ord_mono {b₁ b₂ : B} (h : b₁ ≼ₒ b₂) : (base b₁ : World I B U) ≼ₒ base b₂ :=
  ⟨h, ord_refl _⟩

/-- A non-deterministic update of the base is one of its base world. -/
theorem base_updateP {b : B} {P : B → Prop} (h : b ~~>: P) :
    (base b : World I B U) ~~>: fun w => ∃ b', w = base b' ∧ P b' :=
  UpdateP.prod (Q := (· = unit)) h (UpdateP.id rfl) fun b' _ hb' e => ⟨b', by rw [e]; rfl, hb'⟩

instance base_coreId (b : B) [CoreId b] : CoreId (base b : World I B U) :=
  ⟨by rw [pcore_eq, base_core, core_eqv_self]⟩

end World

/-! ## Ownership -/

section iOwn

variable {I : Type u} [Rank I] {U : Type u → Type u} {G : GSig.{u}} {A : Type v} [ORA A]
  [E : ElemG G A]

/-- Ownership of the element `a` of the camera `A` at the ghost name `γ`. -/
@[irreducible] def iOwn (γ : GName) (a : A) : IProp I (GRes G) U :=
  ownM (World.base (iSingleton G γ a))

variable {γ : GName}

theorem iOwn_op {a₁ a₂ : A} : iOwn γ (a₁ • a₂) ⊣⊢@{IProp I (GRes G) U} iOwn γ a₁ ∗ iOwn γ a₂ := by
  unfold iOwn
  rw [← iSingleton_op, ← World.base_op]
  exact ownM_op _ _

theorem iOwn_ord_mono {a₁ a₂ : A} (h : a₂ ≼ₒ a₁) :
    iOwn γ a₁ ⊢@{IProp I (GRes G) U} iOwn γ a₂ := by
  unfold iOwn
  exact ownM_ord_mono (World.base_ord_mono (iSingleton_ord_mono h))

theorem iOwn_mono {a₁ a₂ : A} (h : a₂ ≼ a₁) : iOwn γ a₁ ⊢@{IProp I (GRes G) U} iOwn γ a₂ := by
  obtain ⟨c, rfl⟩ := h
  exact iOwn_op.1.trans sep_elim_left

theorem iOwn_valid {a : A} : iOwn γ a ⊢@{IProp I (GRes G) U} ⌜✓ a⌝ := by
  unfold iOwn
  exact (ownM_valid _).trans <| pure_mono fun h =>
    iSingleton_valid_iff.mp (World.base_valid_iff.mp h)

theorem iOwn_valid_op {a₁ a₂ : A} :
    iOwn γ a₁ ∗ iOwn γ a₂ ⊢@{IProp I (GRes G) U} ⌜✓ (a₁ • a₂)⌝ :=
  iOwn_op.2.trans iOwn_valid

theorem iOwn_valid_r {a : A} : iOwn γ a ⊢@{IProp I (GRes G) U} iOwn γ a ∗ ⌜✓ a⌝ :=
  persistent_entails_left iOwn_valid

theorem iOwn_valid_l {a : A} : iOwn γ a ⊢@{IProp I (GRes G) U} ⌜✓ a⌝ ∗ iOwn γ a :=
  persistent_entails_right iOwn_valid

instance iOwn_persistent {a : A} [CoreId a] : Persistent (iOwn γ a : IProp I (GRes G) U) := by
  unfold iOwn; infer_instance

/-! ### Allocation -/

/-- `emp` is ownership of the unit base. -/
private theorem emp_entails_ownM_base_unit :
    emp ⊢@{IProp I (GRes G) U} ownM (World.base UORA.unit) := .rfl

theorem iOwn_alloc_strong_dep (f : GName → A) (P : GName → Prop)
    (HP : ∀ N, ∃ k, N ≤ k ∧ P k) (Hf : ∀ γ, P γ → ✓ (f γ)) :
    ⊢@{IProp I (GRes G) U} |==> ∃ γ, ⌜P γ⌝ ∗ iOwn γ (f γ) := by
  unfold iOwn
  refine emp_entails_ownM_base_unit.trans <| (bupd_ownM_updateP _ _
    (World.base_updateP (iSingleton_alloc_updateP HP Hf))).trans <| bupd_mono <|
      exists_elim fun _ => pure_elim_left fun hw => ?_
  obtain ⟨_, rfl, γ, hγ, rfl⟩ := hw
  exact exists_intro_trans γ (persistent_entails_right (pure_intro hγ))

private theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem exists_ge_not_mem (l : List GName) (N : Nat) : ∃ k, N ≤ k ∧ k ∉ l :=
  ⟨max N (l.foldr max 0 + 1), Nat.le_max_left _ _, fun h => by
    have := le_foldr_max h; omega⟩

theorem iOwn_alloc_cofinite_dep (f : GName → A) (l : List GName) (Hf : ∀ γ, γ ∉ l → ✓ (f γ)) :
    ⊢@{IProp I (GRes G) U} |==> ∃ γ, ⌜γ ∉ l⌝ ∗ iOwn γ (f γ) :=
  iOwn_alloc_strong_dep f (· ∉ l) (exists_ge_not_mem l) Hf

theorem iOwn_alloc_strong (a : A) (P : GName → Prop) (HP : ∀ N, ∃ k, N ≤ k ∧ P k) (Ha : ✓ a) :
    ⊢@{IProp I (GRes G) U} |==> ∃ γ, ⌜P γ⌝ ∗ iOwn γ a :=
  iOwn_alloc_strong_dep (fun _ => a) P HP fun _ _ => Ha

theorem iOwn_alloc_cofinite (a : A) (l : List GName) (Ha : ✓ a) :
    ⊢@{IProp I (GRes G) U} |==> ∃ γ, ⌜γ ∉ l⌝ ∗ iOwn γ a :=
  iOwn_alloc_cofinite_dep (fun _ => a) l fun _ _ => Ha

theorem iOwn_alloc_dep (f : GName → A) (Ha : ∀ γ, ✓ (f γ)) :
    ⊢@{IProp I (GRes G) U} |==> ∃ γ, iOwn γ (f γ) :=
  (iOwn_alloc_strong_dep f (fun _ => True) (fun N => ⟨N, Nat.le_refl N, trivial⟩)
    fun γ _ => Ha γ).trans (bupd_mono (exists_mono fun _ => sep_elim_right))

theorem iOwn_alloc (a : A) (Ha : ✓ a) : ⊢@{IProp I (GRes G) U} |==> ∃ γ, iOwn γ a :=
  iOwn_alloc_dep (fun _ => a) fun _ => Ha

/-! ### Updates -/

theorem iOwn_updateP {P : A → Prop} {a : A} (h : a ~~>: P) :
    iOwn γ a ⊢@{IProp I (GRes G) U} |==> ∃ a', ⌜P a'⌝ ∗ iOwn γ a' := by
  unfold iOwn
  refine (bupd_ownM_updateP _ _ (World.base_updateP (iSingleton_updateP h))).trans <|
    bupd_mono <| exists_elim fun _ => pure_elim_left fun hw => ?_
  obtain ⟨_, rfl, a', rfl, ha'⟩ := hw
  exact exists_intro_trans a' (persistent_entails_right (pure_intro ha'))

theorem iOwn_update {a a' : A} (h : a ~~> a') :
    iOwn γ a ⊢@{IProp I (GRes G) U} |==> iOwn γ a' := by
  refine (iOwn_updateP (UpdateP.of_update h)).trans (bupd_mono ?_)
  iintro ⟨%m, %hm, Hown⟩
  subst hm
  iexact Hown

theorem iOwn_update_op {a₁ a₂ a' : A} (h : a₁ • a₂ ~~> a') :
    iOwn γ a₁ ∗ iOwn γ a₂ ⊢@{IProp I (GRes G) U} |==> iOwn γ a' :=
  iOwn_op.2.trans (iOwn_update h)

theorem iOwn_unit {ε : A} [IsUnit ε] : ⊢@{IProp I (GRes G) U} |==> iOwn γ ε := by
  unfold iOwn
  exact emp_entails_ownM_base_unit.trans
    (bupd_ownM_update (World.base_update unit_update_iSingleton))

/-! ### Proof-mode instances -/

set_option synthInstance.checkSynthOrder false in
instance intoSep_own {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂] :
    IntoSep (iOwn γ a : IProp I (GRes G) U) (iOwn γ b₁) (iOwn γ b₂) where
  into_sep := by rw [h.is_op]; exact iOwn_op.1

set_option synthInstance.checkSynthOrder false in
instance intoAnd_own {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂] :
    IntoAnd false (iOwn γ a : IProp I (GRes G) U) (iOwn γ b₁) (iOwn γ b₂) where
  into_and := by
    rw [h.is_op]
    exact and_intro (iOwn_mono ⟨b₂, rfl⟩) (iOwn_mono ⟨b₁, comm⟩)

set_option synthInstance.checkSynthOrder false in
instance fromSep_own {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂] :
    FromSep (iOwn γ a : IProp I (GRes G) U) (iOwn γ b₁) (iOwn γ b₂) where
  from_sep := by rw [h.is_op]; exact iOwn_op.2

set_option synthInstance.checkSynthOrder false in
instance combineSepAs_iOwn {a b₁ b₂ : A} [h : IsOp .merge a b₁ b₂] :
    CombineSepAs (iOwn γ b₁ : IProp I (GRes G) U) (iOwn γ b₂) (iOwn γ a) where
  combine_sep_as := by rw [h.is_op]; exact iOwn_op.2

instance combineSepGives_iOwn {a₁ a₂ : A} :
    CombineSepGives (iOwn γ a₁ : IProp I (GRes G) U) (iOwn γ a₂) iprop(⌜✓ (a₁ • a₂)⌝) where
  combine_sep_gives := iOwn_valid_op.trans persistent

set_option synthInstance.checkSynthOrder false in
instance fromAndOwn_persistent {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂]
    [TCOr (CoreId b₁) (CoreId b₂)] :
    FromAnd (iOwn γ a : IProp I (GRes G) U) (iOwn γ b₁) (iOwn γ b₂) where
  from_and := by
    have _ : TCOr (Persistent (iOwn γ b₁ : IProp I (GRes G) U))
        (Persistent (iOwn γ b₂ : IProp I (GRes G) U)) := by
      cases (inferInstance : TCOr (CoreId b₁) (CoreId b₂))
      · infer_instance
      · infer_instance
    rw [h.is_op]
    exact persistent_and_sep_mp.trans iOwn_op.2

/-! ### Ranks -/

theorem fits_iOwn (r : I) (γ : GName) (a : A) : Fits r (iOwn γ a : IProp I (GRes G) U) := by
  unfold iOwn; exact fits_ownM (livesBelow_base r _)

/-- Ownership of ghost state has the least rank. -/
instance HasRank.iOwn (γ : GName) (a : A) :
    HasRank (NoStepIndex.iOwn γ a : IProp I (GRes G) U) Rank.zero :=
  ⟨fits_iOwn _ γ a⟩

end iOwn

end NoStepIndex

end
