/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Res
public import NoStepIndex.Model.Ghost.Own
public import Iris.ProofMode

/-! # Ownership of ghost state

`iOwn γ a : IProp I (GRes G) F` owns the element `a` of a camera of the ghost signature `G` at
the ghost name `γ`: it is `ownBase` of the resource `iSingleton G γ a`, in the base of the tower
whose ghost state at the ranks is `F`. Its laws carry Iris-Lean's names: composition
(`iOwn_op`), validity as a pure fact (`iOwn_valid`, `iOwn_valid_op`), persistence of core
elements, allocation (`iOwn_alloc*`), updates (`iOwn_update*`), the proof-mode instances and
the big operators (`bigOpM_iOwn`, `bigOpM_iOwn_entail`, ...). Ownership lives in the base, so
it fits at every rank (`fits_iOwn`, `iOwn_hasRank`). -/

@[expose] public noncomputable section

namespace Lantana.Ghost
open Iris Iris.BI Iris.Std ORA NoStepIndex Pred ProofMode

universe u v

/-! ## Ownership -/

section iOwn

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)]
  {G : GSig.{u}} {A : Type v} [ORA A]
  [E : ElemG G A]

/-- Ownership of the element `a` of the camera `A` at the ghost name `γ`. -/
@[irreducible] def iOwn (γ : GName) (a : A) : IProp I (GRes G) F :=
  ownBase (iSingleton G γ a)

variable {γ : GName}

theorem iOwn_op {a₁ a₂ : A} : iOwn γ (a₁ • a₂) ⊣⊢@{IProp I (GRes G) F} iOwn γ a₁ ∗ iOwn γ a₂ := by
  unfold iOwn
  rw [← iSingleton_op]
  exact ownBase_op

theorem iOwn_ord_mono {a₁ a₂ : A} (h : a₂ ≼ₒ a₁) :
    iOwn γ a₁ ⊢@{IProp I (GRes G) F} iOwn γ a₂ := by
  unfold iOwn ownBase
  exact ownM_ord_mono (World.base_ord_mono (iSingleton_ord_mono h))

theorem iOwn_mono {a₁ a₂ : A} (h : a₂ ≼ a₁) : iOwn γ a₁ ⊢@{IProp I (GRes G) F} iOwn γ a₂ := by
  obtain ⟨c, rfl⟩ := h
  exact iOwn_op.1.trans sep_elim_left

theorem iOwn_valid {a : A} : iOwn γ a ⊢@{IProp I (GRes G) F} ⌜✓ a⌝ := by
  unfold iOwn
  exact ownBase_valid.trans (pure_mono iSingleton_valid_iff.mp)

theorem iOwn_valid_op {a₁ a₂ : A} :
    iOwn γ a₁ ∗ iOwn γ a₂ ⊢@{IProp I (GRes G) F} ⌜✓ (a₁ • a₂)⌝ :=
  iOwn_op.2.trans iOwn_valid

theorem iOwn_valid_r {a : A} : iOwn γ a ⊢@{IProp I (GRes G) F} iOwn γ a ∗ ⌜✓ a⌝ :=
  persistent_entails_left iOwn_valid

theorem iOwn_valid_l {a : A} : iOwn γ a ⊢@{IProp I (GRes G) F} ⌜✓ a⌝ ∗ iOwn γ a :=
  persistent_entails_right iOwn_valid

instance iOwn_persistent {a : A} [CoreId a] : Persistent (iOwn γ a : IProp I (GRes G) F) := by
  unfold iOwn; infer_instance

/-! ### Allocation -/

/-- `emp` is ownership of the unit base. -/
private theorem emp_entails_ownBase_unit :
    emp ⊢@{IProp I (GRes G) F} ownBase UORA.unit := ownBase_unit

theorem iOwn_alloc_strong_dep (f : GName → A) (P : GName → Prop)
    (HP : ∀ N, ∃ k, N ≤ k ∧ P k) (Hf : ∀ γ, P γ → ✓ (f γ)) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜P γ⌝ ∗ iOwn γ (f γ) := by
  unfold iOwn
  refine emp_entails_ownBase_unit.trans <| (ownBase_updV (UpdV.of_updateP
    (iSingleton_alloc_updateP HP Hf))).trans <| bupd_mono <|
      exists_elim fun _ => pure_elim_left fun hw => ?_
  obtain ⟨γ, hγ, rfl⟩ := hw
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
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜γ ∉ l⌝ ∗ iOwn γ (f γ) :=
  iOwn_alloc_strong_dep f (· ∉ l) (exists_ge_not_mem l) Hf

theorem iOwn_alloc_strong (a : A) (P : GName → Prop) (HP : ∀ N, ∃ k, N ≤ k ∧ P k) (Ha : ✓ a) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜P γ⌝ ∗ iOwn γ a :=
  iOwn_alloc_strong_dep (fun _ => a) P HP fun _ _ => Ha

theorem iOwn_alloc_cofinite (a : A) (l : List GName) (Ha : ✓ a) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, ⌜γ ∉ l⌝ ∗ iOwn γ a :=
  iOwn_alloc_cofinite_dep (fun _ => a) l fun _ _ => Ha

theorem iOwn_alloc_dep (f : GName → A) (Ha : ∀ γ, ✓ (f γ)) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, iOwn γ (f γ) :=
  (iOwn_alloc_strong_dep f (fun _ => True) (fun N => ⟨N, Nat.le_refl N, trivial⟩)
    fun γ _ => Ha γ).trans (bupd_mono (exists_mono fun _ => sep_elim_right))

theorem iOwn_alloc (a : A) (Ha : ✓ a) : ⊢@{IProp I (GRes G) F} |==> ∃ γ, iOwn γ a :=
  iOwn_alloc_dep (fun _ => a) fun _ => Ha

/-! ### Updates -/

theorem iOwn_updateP {P : A → Prop} {a : A} (h : a ~~>: P) :
    iOwn γ a ⊢@{IProp I (GRes G) F} |==> ∃ a', ⌜P a'⌝ ∗ iOwn γ a' := by
  unfold iOwn
  refine (ownBase_updV (UpdV.of_updateP (iSingleton_updateP h))).trans <|
    bupd_mono <| exists_elim fun _ => pure_elim_left fun hw => ?_
  obtain ⟨a', rfl, ha'⟩ := hw
  exact exists_intro_trans a' (persistent_entails_right (pure_intro ha'))

theorem iOwn_update {a a' : A} (h : a ~~> a') :
    iOwn γ a ⊢@{IProp I (GRes G) F} |==> iOwn γ a' := by
  refine (iOwn_updateP (UpdateP.of_update h)).trans (bupd_mono ?_)
  iintro ⟨%m, %hm, Hown⟩
  subst hm
  iexact Hown

theorem iOwn_update_op {a₁ a₂ a' : A} (h : a₁ • a₂ ~~> a') :
    iOwn γ a₁ ∗ iOwn γ a₂ ⊢@{IProp I (GRes G) F} |==> iOwn γ a' :=
  iOwn_op.2.trans (iOwn_update h)

theorem iOwn_unit {ε : A} [IsUnit ε] : ⊢@{IProp I (GRes G) F} |==> iOwn γ ε := by
  unfold iOwn
  exact emp_entails_ownBase_unit.trans
    (bupd_ownM_update (World.base_update unit_update_iSingleton))

/-! ### Proof-mode instances -/

set_option synthInstance.checkSynthOrder false in
instance intoSep_own {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂] :
    IntoSep (iOwn γ a : IProp I (GRes G) F) (iOwn γ b₁) (iOwn γ b₂) where
  into_sep := by rw [h.is_op]; exact iOwn_op.1

set_option synthInstance.checkSynthOrder false in
instance intoAnd_own {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂] :
    IntoAnd false (iOwn γ a : IProp I (GRes G) F) (iOwn γ b₁) (iOwn γ b₂) where
  into_and := by
    rw [h.is_op]
    exact and_intro (iOwn_mono ⟨b₂, rfl⟩) (iOwn_mono ⟨b₁, comm⟩)

set_option synthInstance.checkSynthOrder false in
instance fromSep_own {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂] :
    FromSep (iOwn γ a : IProp I (GRes G) F) (iOwn γ b₁) (iOwn γ b₂) where
  from_sep := by rw [h.is_op]; exact iOwn_op.2

set_option synthInstance.checkSynthOrder false in
instance combineSepAs_iOwn {a b₁ b₂ : A} [h : IsOp .merge a b₁ b₂] :
    CombineSepAs (iOwn γ b₁ : IProp I (GRes G) F) (iOwn γ b₂) (iOwn γ a) where
  combine_sep_as := by rw [h.is_op]; exact iOwn_op.2

instance combineSepGives_iOwn {a₁ a₂ : A} :
    CombineSepGives (iOwn γ a₁ : IProp I (GRes G) F) (iOwn γ a₂) iprop(⌜✓ (a₁ • a₂)⌝) where
  combine_sep_gives := iOwn_valid_op.trans persistent

set_option synthInstance.checkSynthOrder false in
instance fromAndOwn_persistent {a b₁ b₂ : A} [h : IsOp .split a b₁ b₂]
    [TCOr (CoreId b₁) (CoreId b₂)] :
    FromAnd (iOwn γ a : IProp I (GRes G) F) (iOwn γ b₁) (iOwn γ b₂) where
  from_and := by
    have _ : TCOr (Persistent (iOwn γ b₁ : IProp I (GRes G) F))
        (Persistent (iOwn γ b₂ : IProp I (GRes G) F)) := by
      cases (inferInstance : TCOr (CoreId b₁) (CoreId b₂))
      · infer_instance
      · infer_instance
    rw [h.is_op]
    exact persistent_and_sep_mp.trans iOwn_op.2

/-- Non-expansiveness, for the interfaces that ask for it: the camera of the index is discrete. -/
instance iOwn_ne : OFE.NonExpansive (iOwn γ : A → IProp I (GRes G) F) where
  ne {n x y} h := by
    have e : E.bundleC x = E.bundleC y :=
      OFE.Discrete.discrete_0 ((E.bundleC.ne.ne h).le (SIdx.le_0_l (n := n)))
    unfold iOwn iSingleton
    rw [e]

/-! ### Ranks -/

theorem fits_iOwn (r : I) (γ : GName) (a : A) : Fits r (iOwn γ a : IProp I (GRes G) F) := by
  unfold iOwn; exact fits_ownBase r _

/-- Ownership of ghost state has the least rank. -/
instance iOwn_hasRank (γ : GName) (a : A) : HasRank (iOwn γ a : IProp I (GRes G) F) Rank.zero :=
  ⟨fits_iOwn _ γ a⟩

end iOwn

/-! ## Big operators -/

section BigOp
open Iris.Algebra

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)]
  {G : GSig.{u}} {A : Type v} [UCMRA A]
  [E : ElemG G A]

instance iOwn_cmra_sep_homomorphism (γ : GName) :
    WeakMonoidHomomorphism (op (α := A)) sep unit iprop(emp) BiEntails
      (iOwn γ : A → IProp I (GRes G) F) where
  rel_refl := .rfl
  rel_trans := .trans
  op_proper := sep_congr
  map_ne := iOwn_ne
  map_op := iOwn_op

theorem bigOpL_iOwn {B : Type _} (γ : GName) (f : Nat → B → A) (l : List B) :
    l ≠ [] →
    iOwn γ ([^ op list] k ↦ x ∈ l, f k x) ⊣⊢@{IProp I (GRes G) F}
      [∗list] k ↦ x ∈ l, iOwn γ (f k x) :=
  BigOpL.bigOpL_hom_weak f

theorem bigOpM_iOwn {K : Type _} {M : Type _ → Type _} {B : Type _} [LawfulFiniteMap M K]
    [DecidableEq K] (γ : GName) (g : K → B → A) (m : M B) :
    ¬ m = (∅ : M B) →
    iOwn γ ([^ op map] k ↦ x ∈ m, g k x) ⊣⊢@{IProp I (GRes G) F}
      [∗map] k ↦ x ∈ m, iOwn γ (g k x) :=
  fun h => BigOpM.bigOpM_weak_hom g m (fun he => h he)

theorem bigOpS_iOwn {B : Type _} {S : Type _} [LawfulFiniteSet S B] (γ : GName)
    (g : B → A) (X : S) :
    X ≠ ∅ →
    iOwn γ ([^ op set] x ∈ X, g x) ⊣⊢@{IProp I (GRes G) F} [∗set] x ∈ X, iOwn γ (g x) :=
  BigOpS.hom_weak (iOwn_cmra_sep_homomorphism γ) g X

theorem bigOpMS_iOwn {B : Type _} {MS : Type _} [LawfulFiniteMultiSet MS B] (γ : GName)
    (g : B → A) (X : MS) :
    X ≠ ∅ →
    iOwn γ ([^ op mset] x ∈ X, g x) ⊣⊢@{IProp I (GRes G) F} [∗mset] x ∈ X, iOwn γ (g x) :=
  BigOpMS.hom_weak (iOwn_cmra_sep_homomorphism γ) g X

instance iOwn_cmra_sep_entails_homomorphism (γ : GName) :
    MonoidHomomorphism (op (α := A)) sep unit iprop(emp) Entails
      (iOwn γ : A → IProp I (GRes G) F) where
  rel_refl := .rfl
  rel_trans := .trans
  op_proper := sep_mono
  map_ne := iOwn_ne
  map_op := iOwn_op.1
  map_unit := iOwn_valid.trans (pure_elim' fun _ => .rfl) |>.trans affine

theorem bigOpL_iOwn_entail {B : Type _} (γ : GName) (f : Nat → B → A) (l : List B) :
    iOwn γ ([^ op list] k ↦ x ∈ l, f k x) ⊢@{IProp I (GRes G) F}
      [∗list] k ↦ x ∈ l, iOwn γ (f k x) :=
  BigOpL.bigOpL_hom f l

theorem bigOpM_iOwn_entail {K : Type _} {M : Type _ → Type _} {B : Type _} [LawfulFiniteMap M K]
    (γ : GName) (g : K → B → A) (m : M B) :
    iOwn γ ([^ op map] k ↦ x ∈ m, g k x) ⊢@{IProp I (GRes G) F}
      [∗map] k ↦ x ∈ m, iOwn γ (g k x) :=
  BigOpM.bigOpM_hom g m

theorem bigOpS_iOwn_entail {B : Type _} {S : Type _} [LawfulFiniteSet S B] (γ : GName)
    (g : B → A) (X : S) :
    iOwn γ ([^ op set] x ∈ X, g x) ⊢@{IProp I (GRes G) F} [∗set] x ∈ X, iOwn γ (g x) :=
  BigOpS.hom (iOwn_cmra_sep_entails_homomorphism γ) g X

theorem bigOpMS_iOwn_entail {B : Type _} {MS : Type _} [LawfulFiniteMultiSet MS B] (γ : GName)
    (g : B → A) (X : MS) :
    iOwn γ ([^ op mset] x ∈ X, g x) ⊢@{IProp I (GRes G) F} [∗mset] x ∈ X, iOwn γ (g x) :=
  BigOpMS.hom (iOwn_cmra_sep_entails_homomorphism γ) g X

end BigOp

end Lantana.Ghost

end
