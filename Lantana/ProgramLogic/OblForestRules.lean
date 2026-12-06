/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForest

/-! # Derived rules of the obligation-forest interface

The rules of `|=[n]=>m P` and `|={E₁,E₂}=>m P` with their proof-mode instances; the rules of
obligation invariants, witness induction, fairness witnesses, parents, fuel and credits; the
model updates in their usual shapes, among them `Obl.discharge_forest`; the physical steps and
the nodes `Th.nodes` they hand in and out. All are derived from the statements of
`Lantana.ProgramLogic.OblForest`.
See `docs/model.md`, §6 and §7. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

/-! ## Sets of obligations -/

open LawfulSet in
/-- A set of obligations is empty or has one of largest rank. -/
theorem OblIds.exists_max_rank (r : OblId → Fuel) (S : OblIds) :
    S = ∅ ∨ ∃ m, m ∈ S ∧ ∀ y, y ∈ S → r y ≤ r m := by
  induction S using FiniteSet.set_ind with
  | hemp => exact .inl rfl
  | hadd x X _ ih =>
    rw [insert_union]
    refine .inr ?_
    have hx : x ∈ ({x} ∪ X : OblIds) := mem_union.2 (.inl (mem_singleton.2 rfl))
    rcases ih with rfl | ⟨m, hm, hmax⟩
    · refine ⟨x, hx, fun y hy => ?_⟩
      rcases mem_union.1 hy with hy | hy
      · rw [mem_singleton.1 hy]
      · exact (mem_empty hy).elim
    · rcases Ordinals.Ordinal.le_total (r x) (r m) with h | h
      · refine ⟨m, mem_union.2 (.inr hm), fun y hy => ?_⟩
        rcases mem_union.1 hy with hy | hy
        · rw [mem_singleton.1 hy]
          exact h
        · exact hmax y hy
      · refine ⟨x, hx, fun y hy => ?_⟩
        rcases mem_union.1 hy with hy | hy
        · rw [mem_singleton.1 hy]
        · exact Ordinals.Ordinal.le_trans (hmax y hy) h

open LawfulSet in
/-- A nonempty set of obligations closed under children, with a rank that grows from parent to
child, has an obligation without children: one of largest rank. -/
theorem OblIds.exists_leaf {S : OblIds} {kids : OblId → OblIds} (r : OblId → Fuel)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S) (hr : ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x)
    (hS : S ≠ ∅) : ∃ x, x ∈ S ∧ kids x = ∅ := by
  rcases OblIds.exists_max_rank r S with h | ⟨m, hm, hmax⟩
  · exact (hS h).elim
  · refine ⟨m, hm, eq_empty_iff.2 fun x hx => ?_⟩
    exact Ordinals.Ordinal.not_le_of_lt (hr m hm x hx) (hmax x (hclosed m hm x hx))

/-! ## The base model update -/

section Base

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] {n : Nat} {P Q R : IProp GF}

theorem mupdBase_wand : (P -∗ Q) ⊢ (|=[n]=>m P) -∗ |=[n]=>m Q :=
  (wand_mono_right (mupdBase_intro n Q)).trans (mupdBase_bind n P Q)

theorem mupdBase_mono (h : P ⊢ Q) : (|=[n]=>m P) ⊢ |=[n]=>m Q :=
  wand_entails ((entails_wand h).trans mupdBase_wand)

theorem mupdBase_trans : (|=[n]=>m |=[n]=>m P) ⊢ |=[n]=>m P :=
  wand_entails (wand_rfl.trans (mupdBase_bind n _ P))

theorem mupdBase_frame_right : (|=[n]=>m P) ∗ R ⊢ |=[n]=>m (P ∗ R) := by
  iintro ⟨HP, HR⟩
  iapply mupdBase_wand $$ [HR] HP
  iintro HP
  isplitl [HP]
  · iexact HP
  · iexact HR

theorem fupd_mupdBase : (|={∅}=> P) ⊢ |=[n]=>m P :=
  (fupd_mono (mupdBase_intro n P)).trans (fupd_mupdBase_elim n P)

instance fromModal_mupdBase {io} : FromModal io modality_id True (|=[n]=>m P)
    (|=[n]=>m P) P where
  from_modal _ := mupdBase_intro n P

instance elimModal_mupdBase {p io} :
    ElimModal True p io false (|=[n]=>m P) P (|=[n]=>m Q) (|=[n]=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    sep_comm.mp.trans <| wand_elim_left_trans (mupdBase_bind n P Q)

instance elimModal_fupd_mupdBase {p io} :
    ElimModal True p io false iprop(|={∅}=> P) P (|=[n]=>m Q) (|=[n]=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans (fupd_mupdBase_elim n Q)

end Base

/-! ## The model update -/

section Modality

variable {Expr State Event : Type} {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF]
variable {E E₁ E₂ E₃ E₄ : CoPset} {P Q R : IProp GF}

/-- `mupd_bind` with the wand applied. -/
theorem mupd_bind' : (P -∗ |={E₂,E₃}=>m Q) ∗ (|={E₁,E₂}=>m P) ⊢ |={E₁,E₃}=>m Q :=
  (sep_mono_left (mupd_bind E₁ E₂ E₃ P Q)).trans wand_elim_left

theorem mupd_wand : (P -∗ Q) ⊢ (|={E₁,E₂}=>m P) -∗ |={E₁,E₂}=>m Q :=
  (wand_mono_right (fupd_intro.trans (fupd_mupd E₂ E₂ Q))).trans (mupd_bind E₁ E₂ E₂ P Q)

theorem mupd_intro : P ⊢ |={E}=>m P :=
  fupd_intro.trans (fupd_mupd E E P)

theorem mupd_mono (h : P ⊢ Q) : (|={E₁,E₂}=>m P) ⊢ |={E₁,E₂}=>m Q :=
  wand_entails ((entails_wand h).trans mupd_wand)

theorem mupd_trans : (|={E₁,E₂}=>m |={E₂,E₃}=>m P) ⊢ |={E₁,E₃}=>m P :=
  wand_entails (wand_rfl.trans (mupd_bind E₁ E₂ E₃ _ P))

theorem mupd_frame_right : (|={E₁,E₂}=>m P) ∗ R ⊢ |={E₁,E₂}=>m (P ∗ R) :=
  sep_comm.1.trans <| (sep_mono_left (wand_intro (sep_comm.1.trans mupd_intro))).trans mupd_bind'

theorem mupd_frame_left : R ∗ (|={E₁,E₂}=>m Q) ⊢ |={E₁,E₂}=>m (R ∗ Q) :=
  sep_comm.1.trans <| mupd_frame_right.trans (mupd_mono sep_comm.1)

theorem fupd_mupd_elim : (|={E₁}=> |={E₁,E₂}=>m P) ⊢ |={E₁,E₂}=>m P :=
  (fupd_mupd E₁ E₁ _).trans mupd_trans

theorem fupd_mupd_elim_2 : (|={E₁,E₂}=>m |={E₂}=> P) ⊢ |={E₁,E₂}=>m P :=
  (mupd_mono (fupd_mupd E₂ E₂ P)).trans mupd_trans

theorem mupd_fupd_left : (|={E₁,E₂}=> |={E₂}=>m P) ⊢ |={E₁,E₂}=>m P :=
  (fupd_mupd E₁ E₂ _).trans mupd_trans

theorem mupd_fupd_right : (|={E₁}=>m |={E₁,E₂}=> P) ⊢ |={E₁,E₂}=>m P :=
  (mupd_mono (fupd_mupd E₁ E₂ P)).trans mupd_trans

theorem mupd_mask_mono (h : E₁ ⊆ E₂) : (|={E₁}=>m P) ⊢ |={E₂}=>m P := by
  refine (sep_emp.2.trans (sep_mono_right ((fupd_mask_subseteq (PROP := IProp GF) h).trans
    (fupd_mupd E₂ E₁ _)))).trans ?_
  refine (sep_mono_left (wand_intro ?_)).trans mupd_bind'
  refine (sep_comm.1.trans (sep_mono_left (wand_intro ?_))).trans mupd_bind'
  exact fupd_frame_right.trans <| (fupd_mono emp_sep.1).trans (fupd_mupd E₁ E₂ P)

/-- `mupd_wand` with the wand applied. -/
theorem mupd_wand_left : (P -∗ Q) ∗ (|={E₁,E₂}=>m P) ⊢ |={E₁,E₂}=>m Q :=
  mupd_frame_left.trans (mupd_mono wand_elim_left)

theorem mupd_wand_right : (|={E₁,E₂}=>m P) ∗ (P -∗ Q) ⊢ |={E₁,E₂}=>m Q :=
  mupd_frame_right.trans (mupd_mono wand_elim_right)

theorem mupd_sep : (|={E}=>m P) ∗ (|={E}=>m Q) ⊢ |={E}=>m (P ∗ Q) :=
  mupd_frame_right.trans <| (mupd_mono mupd_frame_left).trans mupd_trans

theorem mupd_idem : (|={E}=>m |={E}=>m P) ⊣⊢ |={E}=>m P :=
  ⟨mupd_trans, mupd_intro⟩

/-- The model update `|={E₁,E₂}=>m P` applied to the history interpretation. -/
theorem mupd_elim {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} :
    (|={E₁,E₂}=>m P) ⊢ historyTInterp h n σ tp -∗
      |={E₁,∅}=> |=[n]=>m |={∅,E₂}=> (historyTInterp h n σ tp ∗ P) := by
  unfold mupd mupdFancy
  iintro H Hσ
  iapply H $$ %h %n %σ %tp Hσ

/-- A model update from a base update at the current position that is handed the state
interpretation and returns it at the same state, events and pool. -/
theorem mupd_of_stateInterp :
    (∀ (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      stateInterp σ es tp ={E₁,∅}=∗ |=[n]=>m |={∅,E₂}=> stateInterp σ es tp ∗ P) ⊢
      |={E₁,E₂}=>m P := by
  unfold mupd mupdFancy historyTInterp historyInterp
  iintro H %h %n %σ %tp ⟨⟨%hh, Ha, Hs⟩, HT⟩
  imod H $$ %n %σ %(histEvents h) %tp Hs with H
  imodintro
  iapply mupdBase_wand $$ [Ha HT] H
  iintro H
  imod H with ⟨Hs, HP⟩
  imodintro
  iframe HP Ha Hs HT
  ipureintro
  exact hh

instance mupd_sep_homomorphism (E : CoPset) :
    Algebra.MonoidHomomorphism (M₁ := IProp GF) BIBase.sep BIBase.sep BIBase.emp BIBase.emp
      (flip Entails) (mupd (Expr := Expr) (State := State) E E) where
  rel_refl := .rfl
  rel_trans := flip .trans
  op_proper := sep_mono
  map_ne := mupd_ne E E
  map_op := mupd_sep
  map_unit := mupd_intro

/-! ### Big separating conjunctions -/

theorem bigSepL_mupd {A : Type _} (Φ : Nat → A → IProp GF) (E : CoPset) (l : List A) :
    ([∗list] k ↦ x ∈ l, |={E}=>m Φ k x) ⊢ |={E}=>m ([∗list] k ↦ x ∈ l, Φ k x) :=
  Algebra.BigOpL.bigOpL_hom (R := flip Entails)
    (H := mupd_sep_homomorphism (Expr := Expr) (State := State) E) Φ l

theorem bigSepM_mupd {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
    (Φ : K → V → IProp GF) (E : CoPset) (m : M V) :
    ([∗map] k ↦ x ∈ m, |={E}=>m Φ k x) ⊢ |={E}=>m ([∗map] k ↦ x ∈ m, Φ k x) :=
  Algebra.BigOpM.bigOpM_hom (R := flip Entails)
    (ι := mupd_sep_homomorphism (Expr := Expr) (State := State) E) Φ m

theorem bigSepS_mupd {A S : Type _} [LawfulFiniteSet S A] (Φ : A → IProp GF) (E : CoPset)
    (X : S) :
    ([∗set] x ∈ X, |={E}=>m Φ x) ⊢ |={E}=>m ([∗set] x ∈ X, Φ x) :=
  Algebra.BigOpS.hom (R := flip Entails)
    (mupd_sep_homomorphism (Expr := Expr) (State := State) E) Φ X

theorem bigSepMS_mupd {A MS : Type _} [LawfulFiniteMultiSet MS A] (Φ : A → IProp GF)
    (E : CoPset) (X : MS) :
    ([∗mset] x ∈ X, |={E}=>m Φ x) ⊢ |={E}=>m ([∗mset] x ∈ X, Φ x) :=
  Algebra.BigOpMS.hom (R := flip Entails)
    (mupd_sep_homomorphism (Expr := Expr) (State := State) E) Φ X

/-! ### Except-0 and fancy updates around the model update -/

theorem except0_mupd : ◇ (|={E₁,E₂}=>m P) ⊢ |={E₁,E₂}=>m ◇ P :=
  or_elim ((or_intro_l (Q := iprop(|={E₁,E₂}=> ◇ P))).trans
      (BIFUpdate.except0.trans (fupd_mupd E₁ E₂ _)))
    (mupd_mono except0_intro)

theorem mupd_fupd_acc_gen : (|={E₁,E₂}=> |={E₂,E₃}=>m |={E₃,E₄}=> P) ⊢ |={E₁,E₄}=>m P :=
  (fupd_mono ((mupd_mono (fupd_mupd E₃ E₄ P)).trans mupd_trans)).trans <|
    (fupd_mupd E₁ E₂ _).trans mupd_trans

theorem mupd_fupd_acc : (|={E₁,E₂}=> |={E₂}=>m |={E₂,E₁}=> P) ⊢ |={E₁}=>m P :=
  mupd_fupd_acc_gen

/-! ### Proof-mode instances -/

instance elimModal_bupd_mupd (p : Bool) {io} (E₁ E₂ : CoPset) (P Q : IProp GF) :
    ElimModal True p io false iprop(|==> P) P (|={E₁,E₂}=>m Q) (|={E₁,E₂}=>m Q) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_elim.trans
    (BIUpdateFUpdate.fupd_of_bupd (E := E₁)))).trans <| fupd_wand_right.trans fupd_mupd_elim

instance elimModal_fupd_mupd (p : Bool) {io} (E₁ E₂ E₃ : CoPset) (P Q : IProp GF) :
    ElimModal True p io false iprop(|={E₁,E₂}=> P) P (|={E₁,E₃}=>m Q) (|={E₂,E₃}=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_wand_right.trans <| (fupd_mupd E₁ E₂ _).trans mupd_trans

instance elimModal_mupd (p : Bool) {io} (E₁ E₂ E₃ : CoPset) (P Q : IProp GF) :
    ElimModal True p io false (|={E₁,E₂}=>m P) P (|={E₁,E₃}=>m Q) (|={E₂,E₃}=>m Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_wand_right.trans mupd_trans

instance addModal_fupd_mupd (E₁ E₂ : CoPset) (P Q : IProp GF) :
    AddModal iprop(|={E₁}=> P) P (|={E₁,E₂}=>m Q) where
  add_modal := (sep_mono_left (fupd_mupd E₁ E₁ P)).trans (sep_comm.1.trans mupd_bind')

instance addModal_mupd (E₁ E₂ : CoPset) (P Q : IProp GF) :
    AddModal (|={E₁}=>m P) P (|={E₁,E₂}=>m Q) where
  add_modal := sep_comm.1.trans mupd_bind'

instance fromAssumption_mupd (E : CoPset) (p : Bool) {ioP} (P Q : IProp GF)
    [h : FromAssumption p ioP P iprop(|={E}=> Q)] : FromAssumption p ioP P (|={E}=>m Q) where
  from_assumption := h.from_assumption.trans (fupd_mupd E E Q)

instance fromPure_mupd (E : CoPset) (a : Bool) {io} (P : IProp GF) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (|={E}=>m P) io φ where
  from_pure := h.from_pure.trans mupd_intro

instance intoWand_mupd (E : CoPset) (p q : Bool) {m} (R P Q : IProp GF)
    [h : IntoWand false false R m P Q] :
    IntoWand p q (|={E}=>m R) m (|={E}=>m P) (|={E}=>m Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono (mupd_mono h.into_wand) intuitionisticallyIf_elim).trans <|
      mupd_sep.trans (mupd_mono wand_elim_left)

instance intoWand_mupd_persistent (E₁ E₂ : CoPset) (p q : Bool) {m} (R P Q : IProp GF)
    [h : IntoWand false q R m P Q] :
    IntoWand p q (|={E₁,E₂}=>m R) m P (|={E₁,E₂}=>m Q) where
  into_wand := intuitionisticallyIf_elim.trans <| wand_intro <|
    (sep_mono_left (mupd_mono h.into_wand)).trans <|
      mupd_frame_right.trans (mupd_mono wand_elim_left)

-- The masks are not determined by the argument and result slots (as for `intoWand_fupd_args`).
set_option synthInstance.checkSynthOrder false in
instance (priority := low) intoWand_mupd_args (E₁ E₂ : CoPset) (p q : Bool) (s : WandMode.Side)
    (R P Q : IProp GF) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans mupd_wand_right

instance fromSep_mupd (E : CoPset) (P Q₁ Q₂ : IProp GF) [h : FromSep P Q₁ Q₂] :
    FromSep (|={E}=>m P) (|={E}=>m Q₁) (|={E}=>m Q₂) where
  from_sep := mupd_sep.trans (mupd_mono h.from_sep)

instance fromOr_mupd (E₁ E₂ : CoPset) (P Q₁ Q₂ : IProp GF) [h : FromOr P Q₁ Q₂] :
    FromOr (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m Q₁) (|={E₁,E₂}=>m Q₂) where
  from_or := or_elim (mupd_mono (or_intro_l.trans h.from_or))
    (mupd_mono (or_intro_r.trans h.from_or))

instance fromExists_mupd (E₁ E₂ : CoPset) {α : Sort _} (P : IProp GF) (Φ : α → IProp GF)
    [h : FromExists P Φ] : FromExists (|={E₁,E₂}=>m P) (fun a => |={E₁,E₂}=>m Φ a) where
  from_exists := exists_elim fun a => mupd_mono ((exists_intro a).trans h.from_exists)

/-- The model update absorbs `◇`, as the fancy update does. -/
instance isExcept0_mupd (E₁ E₂ : CoPset) (P : IProp GF) : IsExcept0 (|={E₁,E₂}=>m P) where
  is_except0 := or_elim ((or_intro_l (Q := iprop(|={E₁,E₂}=> P))).trans
    (BIFUpdate.except0.trans (fupd_mupd E₁ E₂ P))) .rfl

instance fromModal_mupd (E : CoPset) {io} (P : IProp GF) :
    FromModal io modality_id True (|={E}=>m P) (|={E}=>m P) P where
  from_modal _ := mupd_intro

instance (priority := low) fromModal_mupd_wrongMask (E₁ E₂ : CoPset) {io} (P : IProp GF) :
    FromModal io modality_id
      (PMError "Only non-mask-changing model updates can be introduced directly.
        Use `mupd_mask_mono` or a mask-changing fancy update to change the mask.")
      (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m P) P where
  from_modal h := by cases h

@[ipm_backtrack]
instance frame_mupd (p : Bool) (E₁ E₂ : CoPset) (R P Q : IProp GF) [h : Frame p R P Q] :
    Frame p R (|={E₁,E₂}=>m P) (|={E₁,E₂}=>m Q) where
  frame := mupd_frame_left.trans (mupd_mono h.frame)

/-! ### Later credits -/

theorem lc_mupd_add_later : ⊢ £ₙ 1 -∗ ▷ (|={E₁,E₂}=>m P) -∗ |={E₁,E₂}=>m P :=
  wand_intro <| wand_intro <|
    (sep_mono_left (emp_sep.1.trans (wand_entails lc_fupd_elim_later))).trans
    (wand_elim_left.trans fupd_mupd_elim)

/-- `lc_mupd_add_later` with a transfinite credit. -/
theorem lc_mupd_add_later_ord :
    ⊢ £ₒ (1 : Ordinals.Ordinal.{1}) -∗ ▷ (|={E₁,E₂}=>m P) -∗ |={E₁,E₂}=>m P :=
  lc_mupd_add_later

theorem lc_mupd_add_laterN (n : Nat) : ⊢ £ₙ n -∗ ▷^[n] (|={E₁,E₂}=>m P) -∗ |={E₁,E₂}=>m P := by
  iintro Hc HP
  iapply fupd_mupd_elim
  iapply lc_fupd_add_laterN (E1 := E₁) (E2 := E₁) n $$ Hc
  iapply laterN_mono n fupd_intro $$ HP

end Modality

/-! ## Obligation predicates and invariants -/

section Preds

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

instance Obl.assigned_asFractional (k : OblId) (q : Qp) {ioΦ ioq} :
    AsFractional (Obl.assigned (GF := GF) k q) ioΦ (Obl.assigned k) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := Obl.assigned_fractional k

/-- The assignment of `k` splits in two halves. -/
theorem Obl.assigned_halves (k : OblId) :
    Obl.assigned (GF := GF) k 1 ⊣⊢ Obl.assigned k (Qp.half 1) ∗ Obl.assigned k (Qp.half 1) := by
  have h := (Obl.assigned_fractional (GF := GF) k).fractional (Qp.half 1) (Qp.half 1)
  rwa [Qp.half_add_half] at h

instance Obl.variant_timeless (k : OblId) (P R : IProp GF) [Timeless P] [Timeless R] :
    Timeless (Obl.variant k P R) := by
  unfold Obl.variant; infer_instance

theorem Obl.variant_unfold (k : OblId) (P R : IProp GF) :
    Obl.variant k P R ⊣⊢ (Obl.assigned k (Qp.half 1) ∗ P) ∨ (Obl.discharged k ∗ R) :=
  .rfl

variable (E : CoPset) (N : Namespace) (k : OblId) (P R : IProp GF)

theorem Obl.inv_acc_assigned (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> ∀ q, Obl.assigned k q -∗
      ▷ (Obl.assigned k q ∗ Obl.assigned k (Qp.half 1) ∗ P) ∗
      (▷ Obl.variant k P R ={E \ ↑N, E}=∗ True) := by
  iintro I
  imod Obl.inv_acc E N k P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro %q A
  iframe Hclose
  inext
  icases (Obl.variant_unfold k P R).1 $$ V with (⟨A', HP⟩ | ⟨D, -⟩)
  · iframe
  · iexfalso
    iapply Obl.assigned_discharged_false k q $$ A D

theorem Obl.inv_acc_discharged (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> Obl.discharged k -∗
      ▷ R ∗ (▷ Obl.variant k P R ={E \ ↑N, E}=∗ True) := by
  iintro I
  imod Obl.inv_acc E N k P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro #D
  iframe Hclose
  inext
  icases (Obl.variant_unfold k P R).1 $$ V with (⟨A, -⟩ | ⟨-, HR⟩)
  · iexfalso
    iapply Obl.assigned_discharged_false k _ $$ A D
  · iexact HR

theorem Obl.inv_acc_discharged_persistent [Persistent R] (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ Obl.discharged k ={E}[E \ ↑N]▷=∗ R := by
  iintro #I #D
  imod Obl.inv_acc_discharged E N k P R hN $$ I with H
  icases H $$ D with ⟨HR, Hclose⟩
  imodintro
  inext
  icases HR with #HR
  imod Hclose $$ [] with -
  · inext
    iapply (Obl.variant_unfold k P R).2
    iright
    iframe D HR
  imodintro
  iexact HR

end Preds

/-! ## Parents -/

section Parents

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

instance Par.below_persistent (p : Parent) (ℓ : Layer) : Persistent (Par.below (GF := GF) p ℓ) := by
  cases p <;> unfold Par.below <;> infer_instance

instance Par.le_persistent (p : Parent) (ℓ : Layer) : Persistent (Par.le (GF := GF) p ℓ) := by
  cases p <;> unfold Par.le <;> infer_instance

theorem Par.below_thread (i : ThreadId) (ℓ : Layer) : ⊢ Par.below (GF := GF) (.thread i) ℓ :=
  true_intro

theorem Par.below_obl (q : OblId) {ℓq ℓ : Layer} (h : ℓq < ℓ) :
    Wit.layer (GF := GF) q ℓq ⊢ Par.below (.obl q) ℓ := by
  simp only [Par.below]
  iintro W
  iexists ℓq
  iframe W
  ipureintro
  exact h

theorem Par.le_thread (i : ThreadId) (ℓ : Layer) : ⊢ Par.le (GF := GF) (.thread i) ℓ :=
  true_intro

theorem Par.le_obl (q : OblId) {ℓq ℓ : Layer} (h : ℓq ≤ ℓ) :
    Wit.layer (GF := GF) q ℓq ⊢ Par.le (.obl q) ℓ := by
  simp only [Par.le]
  iintro W
  iexists ℓq
  iframe W
  ipureintro
  exact h

theorem Par.below_le (p : Parent) (ℓ : Layer) : Par.below (GF := GF) p ℓ ⊢ Par.le p ℓ := by
  cases p with
  | thread i => exact .rfl
  | obl q =>
    simp only [Par.below, Par.le]
    iintro ⟨%ℓq, %h, W⟩
    iexists ℓq
    iframe W
    ipureintro
    exact Ordinals.Ordinal.le_of_lt h

/-- A discharged obligation is not among the children of `p`. -/
theorem Par.kids_diff_discharged (p : Parent) (K : OblIds) (x : OblId) :
    Par.kids (GF := GF) p K ⊢ Obl.discharged x -∗ Par.kids p (K \ {x}) := by
  iintro H #D
  icases Par.kids_discharged x p K $$ H D with %hx
  rw [LawfulSet.diff_subset_disj (LawfulSet.disjoint_singleton_right.2 hx)]
  iexact H

/-- A node with the same members. -/
theorem Par.kids_congr {p : Parent} {A B : OblIds} (h : ∀ k, k ∈ A ↔ k ∈ B) :
    Par.kids (GF := GF) p A ⊢ Par.kids p B := by
  rw [Std.ExtTreeSet.ext_mem h]

/-- A bill with the same members. -/
theorem Th.carriers_congr {j : ThreadId} {A B : OblIds} (h : ∀ k, k ∈ A ↔ k ∈ B) :
    Th.carriers (GF := GF) j A ⊢ Th.carriers j B := by
  rw [Std.ExtTreeSet.ext_mem h]

end Parents

/-! ## Fuel and credit algebra -/

section Fuel

variable {GF : BundledGFunctors}

open BigSepL BigSepS Ordinals Ordinal LawfulSet

private theorem bigSepL_bupd_of {A : Type _} {Φ Ψ : A → IProp GF} {l : List A}
    (h : ∀ x, Φ x ⊢ |==> Ψ x) : ([∗list] x ∈ l, Φ x) ⊢ |==> [∗list] x ∈ l, Ψ x :=
  (bigSepL_mono_of_forall fun {_ x} => h x).trans (bigSepL_bupd _ _)

private theorem bigSepS_bupd_of {Φ Ψ : OblId → IProp GF} {K : OblIds}
    (h : ∀ x, Φ x ⊢ |==> Ψ x) : ([∗set] x ∈ K, Φ x) ⊢ |==> [∗set] x ∈ K, Ψ x :=
  (bigSepS_mono_of_forall h).trans (bigSepS_bupd _ _)

private theorem bigSepL_bupd_sep_of {A : Type _} {Φ Ψ₁ Ψ₂ : A → IProp GF} {l : List A}
    (h : ∀ x, Φ x ⊢ |==> (Ψ₁ x ∗ Ψ₂ x)) :
    ([∗list] x ∈ l, Φ x) ⊢ |==> (([∗list] x ∈ l, Ψ₁ x) ∗ [∗list] x ∈ l, Ψ₂ x) :=
  (bigSepL_bupd_of h).trans (BIUpdate.mono bigSepL_sep_eqv.1)

private theorem bigSepS_bupd_sep_of {Φ Ψ₁ Ψ₂ : OblId → IProp GF} {K : OblIds}
    (h : ∀ x, Φ x ⊢ |==> (Ψ₁ x ∗ Ψ₂ x)) :
    ([∗set] x ∈ K, Φ x) ⊢ |==> (([∗set] x ∈ K, Ψ₁ x) ∗ [∗set] x ∈ K, Ψ₂ x) :=
  (bigSepS_bupd_of h).trans (BIUpdate.mono bigSepS_sep.1)

private theorem bigSepL_eqv_of {A : Type _} {Φ Ψ : A → IProp GF} {l : List A}
    (h : ∀ x, Φ x ⊣⊢ Ψ x) : ([∗list] x ∈ l, Φ x) ⊣⊢ [∗list] x ∈ l, Ψ x :=
  ⟨bigSepL_mono_of_forall fun {_ x} => (h x).1, bigSepL_mono_of_forall fun {_ x} => (h x).2⟩

/-- Two big separating conjunctions over sets combine into one over the union. -/
private theorem bigSepS_union_2 {Φ : OblId → IProp GF} {X Y : OblIds} :
    ([∗set] x ∈ X, Φ x) ∗ ([∗set] x ∈ Y, Φ x) ⊢ [∗set] x ∈ X ∪ Y, Φ x := by
  have hXY : X ∪ Y = X ∪ (Y \ X) := LawfulSet.ext fun x => by
    simp only [mem_union, mem_diff]; grind
  rw [hXY]
  exact (sep_mono_right (bigSepS_subseteq diff_subset_left)).trans
    (bigSepS_union disjoint_diff_right).2

/-! ### Fuel -/

variable {Idx : Type} [ModelGS Idx GF]

theorem Obl.fuel_layer_eq (k : OblId) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ = ℓ₂) :
    Obl.fuel (GF := GF) k ℓ₁ μ ⊣⊢ Obl.fuel k ℓ₂ μ :=
  h ▸ .rfl

theorem Obl.fuel_eq_of_rep_list (K : List OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ = Measure.rep ℓ μ₂) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₁) ⊣⊢ [∗list] k ∈ K, Obl.fuel k ℓ μ₂ :=
  bigSepL_eqv_of fun k => Obl.fuel_eq_of_rep k ℓ h

theorem Obl.fuel_eq_of_rep_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ = Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₁) ⊣⊢ [∗set] k ∈ K, Obl.fuel k ℓ μ₂ :=
  bigSepS_eqv fun _ => Obl.fuel_eq_of_rep _ ℓ h

theorem Obl.fuel_mono_gen_list (K : List OblId) {ℓ₁ ℓ₂ : Layer} {μ₁ μ₂ : Measure} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : Measure.rep ℓ₁ μ₁ ≤ Measure.rep ℓ₂ μ₂) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ₂ μ₂) ⊢ |==> [∗list] k ∈ K, Obl.fuel k ℓ₁ μ₁ :=
  bigSepL_bupd_of fun k => Obl.fuel_mono_gen k hℓ h

theorem Obl.fuel_mono_gen_set (K : OblIds) {ℓ₁ ℓ₂ : Layer} {μ₁ μ₂ : Measure} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : Measure.rep ℓ₁ μ₁ ≤ Measure.rep ℓ₂ μ₂) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ₂ μ₂) ⊢ |==> [∗set] k ∈ K, Obl.fuel k ℓ₁ μ₁ :=
  bigSepS_bupd_of fun k => Obl.fuel_mono_gen k hℓ h

theorem Obl.fuel_mono (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ ≤ Measure.rep ℓ μ₂) :
    Obl.fuel (GF := GF) k ℓ μ₂ ⊢ |==> Obl.fuel k ℓ μ₁ :=
  Obl.fuel_mono_gen k Ordinal.le_rfl h

theorem Obl.fuel_mono_list (K : List OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ ≤ Measure.rep ℓ μ₂) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₂) ⊢ |==> [∗list] k ∈ K, Obl.fuel k ℓ μ₁ :=
  bigSepL_bupd_of fun k => Obl.fuel_mono k ℓ h

theorem Obl.fuel_mono_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ ≤ Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₂) ⊢ |==> [∗set] k ∈ K, Obl.fuel k ℓ μ₁ :=
  bigSepS_bupd_of fun k => Obl.fuel_mono k ℓ h

theorem Obl.fuel_layer_mono (k : OblId) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ ≤ ℓ₂) :
    Obl.fuel (GF := GF) k ℓ₂ μ ⊢ |==> Obl.fuel k ℓ₁ μ :=
  Obl.fuel_mono_gen k h (Measure.rep_layer_le h μ)

theorem Obl.fuel_layer_mono_list (K : List OblId) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ ≤ ℓ₂) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ₂ μ) ⊢ |==> [∗list] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepL_bupd_of fun k => Obl.fuel_layer_mono k μ h

theorem Obl.fuel_layer_mono_set (K : OblIds) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ ≤ ℓ₂) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ₂ μ) ⊢ |==> [∗set] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepS_bupd_of fun k => Obl.fuel_layer_mono k μ h

theorem Obl.fuel_mono_split (k : OblId) (ℓ : Layer) {μ₁ μ₂ μ₃ : Measure}
    (h : Measure.rep ℓ μ₁ +ₕ Measure.rep ℓ μ₂ ≤ Measure.rep ℓ μ₃) :
    Obl.fuel (GF := GF) k ℓ μ₃ ⊢ |==> (Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ μ₂) :=
  (Obl.fuel_mono k ℓ (μ₁ := μ₁ + μ₂) (by rw [Measure.rep_add]; exact h)).trans
    (BIUpdate.mono (Obl.fuel_add k ℓ μ₁ μ₂).1)

theorem Obl.fuel_mono_split_list (K : List OblId) (ℓ : Layer) {μ₁ μ₂ μ₃ : Measure}
    (h : Measure.rep ℓ μ₁ +ₕ Measure.rep ℓ μ₂ ≤ Measure.rep ℓ μ₃) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₃) ⊢
      |==> (([∗list] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗list] k ∈ K, Obl.fuel k ℓ μ₂) :=
  bigSepL_bupd_sep_of fun k => Obl.fuel_mono_split k ℓ h

theorem Obl.fuel_mono_split_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ μ₃ : Measure}
    (h : Measure.rep ℓ μ₁ +ₕ Measure.rep ℓ μ₂ ≤ Measure.rep ℓ μ₃) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₃) ⊢
      |==> (([∗set] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗set] k ∈ K, Obl.fuel k ℓ μ₂) :=
  bigSepS_bupd_sep_of fun k => Obl.fuel_mono_split k ℓ h

theorem Obl.fuel_lt (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    Obl.fuel (GF := GF) k ℓ μ₂ ⊢ |==> (Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_mono_split k ℓ (by rw [Measure.rep_ofNat]; exact nadd_one_le_of_lt h)

theorem Obl.fuel_lt_list (K : List OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₂) ⊢
      |==> (([∗list] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗list] k ∈ K, Obl.fuel k ℓ 1) :=
  bigSepL_bupd_sep_of fun k => Obl.fuel_lt k ℓ h

theorem Obl.fuel_lt_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ μ₂) ⊢
      |==> (([∗set] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗set] k ∈ K, Obl.fuel k ℓ 1) :=
  bigSepS_bupd_sep_of fun k => Obl.fuel_lt k ℓ h

theorem Obl.fuel_embed (k : OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuel (GF := GF) k ℓ ⟪hwf, a₂⟫ ⊢ |==> (Obl.fuel k ℓ ⟪hwf, a₁⟫ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_lt k ℓ (Measure.rep_embed_lt ℓ hwf h)

theorem Obl.fuel_embed_list (K : List OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) {a₁ a₂ : A} (h : r a₁ a₂) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ ⟪hwf, a₂⟫) ⊢
      |==> (([∗list] k ∈ K, Obl.fuel k ℓ ⟪hwf, a₁⟫) ∗ [∗list] k ∈ K, Obl.fuel k ℓ 1) :=
  bigSepL_bupd_sep_of fun k => Obl.fuel_embed k ℓ hwf h

theorem Obl.fuel_embed_set (K : OblIds) (ℓ : Layer) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) {a₁ a₂ : A} (h : r a₁ a₂) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ ⟪hwf, a₂⟫) ⊢
      |==> (([∗set] k ∈ K, Obl.fuel k ℓ ⟪hwf, a₁⟫) ∗ [∗set] k ∈ K, Obl.fuel k ℓ 1) :=
  bigSepS_bupd_sep_of fun k => Obl.fuel_embed k ℓ hwf h

theorem Obl.fuel_large (k : OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) : Obl.fuel (GF := GF) k ℓ ℵ ⊢ |==> (Obl.fuel k ℓ ⟪hwf, a⟫ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_lt k ℓ (Measure.rep_large_lt ℓ hwf a)

theorem Obl.fuel_large_list (K : List OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ ℵ) ⊢
      |==> (([∗list] k ∈ K, Obl.fuel k ℓ ⟪hwf, a⟫) ∗ [∗list] k ∈ K, Obl.fuel k ℓ 1) :=
  bigSepL_bupd_sep_of fun k => Obl.fuel_large k ℓ hwf a

theorem Obl.fuel_large_set (K : OblIds) (ℓ : Layer) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ ℵ) ⊢
      |==> (([∗set] k ∈ K, Obl.fuel k ℓ ⟪hwf, a⟫) ∗ [∗set] k ∈ K, Obl.fuel k ℓ 1) :=
  bigSepS_bupd_sep_of fun k => Obl.fuel_large k ℓ hwf a

theorem Obl.fuel_add_list (K : List OblId) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ (μ₁ + μ₂)) ⊣⊢
      ([∗list] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗list] k ∈ K, Obl.fuel k ℓ μ₂ :=
  (bigSepL_eqv_of fun k => Obl.fuel_add k ℓ μ₁ μ₂).trans bigSepL_sep_eqv

theorem Obl.fuel_add_set (K : OblIds) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ (μ₁ + μ₂)) ⊣⊢
      ([∗set] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗set] k ∈ K, Obl.fuel k ℓ μ₂ :=
  (bigSepS_eqv fun _ => Obl.fuel_add _ ℓ μ₁ μ₂).trans bigSepS_sep

theorem Obl.fuel_mul (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    Obl.fuel (GF := GF) k ℓ (s * μ₂) ⊢ |==> (Obl.fuel k ℓ (s * μ₁) ∗ Obl.fuel k ℓ s) :=
  Obl.fuel_mono_split k ℓ (by
    rw [Measure.rep_mul, Measure.rep_mul, nadd_comm, ← jmul_succ]
    exact jmul_le_jmul Ordinal.le_rfl (succ_le_of_lt h))

theorem Obl.fuel_mul_list (K : List OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ (s * μ₂)) ⊢
      |==> (([∗list] k ∈ K, Obl.fuel k ℓ (s * μ₁)) ∗ [∗list] k ∈ K, Obl.fuel k ℓ s) :=
  bigSepL_bupd_sep_of fun k => Obl.fuel_mul k ℓ s h

theorem Obl.fuel_mul_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ (s * μ₂)) ⊢
      |==> (([∗set] k ∈ K, Obl.fuel k ℓ (s * μ₁)) ∗ [∗set] k ∈ K, Obl.fuel k ℓ s) :=
  bigSepS_bupd_sep_of fun k => Obl.fuel_mul k ℓ s h

theorem Obl.fuel_pow (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) (hs : 0 < Measure.rep ℓ s) :
    Obl.fuel (GF := GF) k ℓ (s ^ μ₂) ⊢ |==> Obl.fuel k ℓ (s ^ μ₁ * s) :=
  Obl.fuel_mono k ℓ (by
    rw [Measure.rep_mul, Measure.rep_pow, Measure.rep_pow, ← jpow_succ hs]
    exact jpow_le_jpow Ordinal.le_rfl (succ_le_of_lt h))

theorem Obl.fuel_pow_list (K : List OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) (hs : 0 < Measure.rep ℓ s) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ (s ^ μ₂)) ⊢
      |==> [∗list] k ∈ K, Obl.fuel k ℓ (s ^ μ₁ * s) :=
  bigSepL_bupd_of fun k => Obl.fuel_pow k ℓ s h hs

theorem Obl.fuel_pow_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) (hs : 0 < Measure.rep ℓ s) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ (s ^ μ₂)) ⊢
      |==> [∗set] k ∈ K, Obl.fuel k ℓ (s ^ μ₁ * s) :=
  bigSepS_bupd_of fun k => Obl.fuel_pow k ℓ s h hs

theorem Obl.fuel_extend_list (K : List OblId) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    ([∗list] k ∈ K, Obl.fuel (GF := GF) k ℓ₂ 1) ⊢ |==> [∗list] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepL_bupd_of fun k => Obl.fuel_extend k h μ

theorem Obl.fuel_extend_set (K : OblIds) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ₂ 1) ⊢ |==> [∗set] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepS_bupd_of fun k => Obl.fuel_extend k h μ

theorem Obl.fuel_add_nat (k : OblId) (ℓ : Layer) {m₁ m₂ n : Nat} (h : n = m₁ + m₂) :
    Obl.fuel (GF := GF) k ℓ (n : Measure) ⊣⊢
      Obl.fuel k ℓ (m₁ : Measure) ∗ Obl.fuel k ℓ (m₂ : Measure) := by
  subst h
  refine (Obl.fuel_eq_of_rep k ℓ ?_).trans (Obl.fuel_add k ℓ _ _)
  rw [Measure.rep_add]
  exact Measure.rep_nat_add ℓ m₁ m₂

/-! ### Witness credits -/

theorem Wit.cred_mono_split (k : OblId) {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    Wit.cred (GF := GF) k a₂ ⊢ |==> (Wit.cred k a₀ ∗ Wit.cred k a₁) :=
  (Wit.cred_mono k h).trans (BIUpdate.mono (Wit.cred_split k a₀ a₁).1)

theorem Wit.cred_lt (k : OblId) {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    Wit.cred (GF := GF) k a₁ ⊢ |==> (Wit.cred k a₀ ∗ Wit.cred k 1) :=
  Wit.cred_mono_split k (nadd_one_le_of_lt h)

/-! ### Fuels of sets of obligations -/

theorem Obl.fuels_add_gen (K : OblIds) (m₁ m₂ : Measure) :
    Obl.fuels (GF := GF) K (m₁ + m₂) ⊢ Obl.fuels K m₁ ∗ Obl.fuels K m₂ :=
  (bigSepS_mono_of_forall fun k => exists_elim fun ℓ =>
    (Obl.fuel_add k ℓ m₁ m₂).1.trans (sep_mono (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ)
      (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ))).trans
    bigSepS_sep.1

theorem Obl.fuels_add (n m : Nat) (K : OblIds) :
    Obl.fuels (GF := GF) K ((n + m : Nat) : Measure) ⊢
      Obl.fuels K (n : Measure) ∗ Obl.fuels K (m : Measure) :=
  (bigSepS_mono_of_forall fun k => exists_elim fun ℓ =>
    (Obl.fuel_add_nat k ℓ rfl).1.trans (sep_mono (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ)
      (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ))).trans
    bigSepS_sep.1

theorem Obl.fuels_add_nat (m₁ m₂ n : Nat) (K : OblIds) (h : n = m₁ + m₂) :
    Obl.fuels (GF := GF) K (n : Measure) ⊢
      Obl.fuels K (m₁ : Measure) ∗ Obl.fuels K (m₂ : Measure) :=
  h ▸ Obl.fuels_add m₁ m₂ K

theorem Obl.fuels_init (K : OblIds) (m : Measure) (ℓ : Layer) :
    ([∗set] k ∈ K, Obl.fuel (GF := GF) k ℓ m) ⊢ Obl.fuels K m :=
  bigSepS_mono_of_forall fun k => exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ m) ℓ

theorem Obl.fuels_insert (K : OblIds) (k : OblId) (ℓ : Layer) (n : Measure) :
    Obl.fuel (GF := GF) k ℓ n ⊢ Obl.fuels K n -∗ Obl.fuels (K.insert k) n := by
  unfold Obl.fuels
  refine wand_intro ?_
  rw [insert_eq_singleton_union_extTreeSet]
  refine (sep_mono_left ?_).trans bigSepS_union_2
  exact (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ n) ℓ).trans
    (bigSepS_singleton (Φ := fun k => iprop(∃ ℓ, Obl.fuel k ℓ n))).2

theorem Obl.fuels_union (K₁ K₂ : OblIds) (n : Measure) :
    Obl.fuels (GF := GF) K₁ n ⊢ Obl.fuels K₂ n -∗ Obl.fuels (K₁ ∪ K₂) n :=
  wand_intro bigSepS_union_2

theorem Obl.fuels_erase (k : OblId) (K : OblIds) (n : Measure) :
    Obl.fuels (GF := GF) K n ⊢ Obl.fuels (K.erase k) n :=
  bigSepS_subseteq fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem Obl.fuels_diff (K₂ K₁ : OblIds) (n : Measure) :
    Obl.fuels (GF := GF) K₁ n ⊢ Obl.fuels (K₁ \ K₂) n :=
  bigSepS_subseteq diff_subset_left

/-- The fuel of a set of obligations gives that of a subset. -/
theorem Obl.fuels_subset {A B : OblIds} (n : Measure) (h : B ⊆ A) :
    Obl.fuels (GF := GF) A n ⊢ Obl.fuels B n := by
  unfold Obl.fuels
  exact BigSepS.bigSepS_subseteq h

/-- A thread without children pays nothing. -/
theorem Obl.fuels_empty (n : Measure) : ⊢ Obl.fuels (GF := GF) ∅ n := by
  unfold Obl.fuels
  iapply BigSepS.bigSepS_empty.mpr
  iempintro

/-- Fuel `μ` of `k`, at any layer, is the fuels of `{k}` at `μ`. -/
theorem Obl.fuels_singleton (k : OblId) (ℓ : Layer) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ μ ⊢ Obl.fuels {k} μ := by
  iintro H
  iapply Obl.fuels_insert ∅ k ℓ μ $$ H
  iapply Obl.fuels_empty

/-- A step down the embedded order pays one unit of each obligation, at any layers. -/
theorem Obl.fuels_embed (K : OblIds) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuels (GF := GF) K ⟪hwf, a₂⟫ ⊢ |==> (Obl.fuels K ⟪hwf, a₁⟫ ∗ Obl.fuels K 1) := by
  unfold Obl.fuels
  refine (bigSepS_mono_of_forall fun k => ?_).trans
    ((bigSepS_bupd _ _).trans (BIUpdate.mono bigSepS_sep.1))
  iintro ⟨%ℓ, H⟩
  imod Obl.fuel_embed k ℓ hwf h $$ H with ⟨H, H₁⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  · iexists ℓ
    iexact H₁

/-- A large unit of each obligation gives the rank of any `a` and one unit, at any layers. -/
theorem Obl.fuels_large (K : OblIds) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) :
    Obl.fuels (GF := GF) K ℵ ⊢ |==> (Obl.fuels K ⟪hwf, a⟫ ∗ Obl.fuels K 1) := by
  unfold Obl.fuels
  refine (bigSepS_mono_of_forall fun k => ?_).trans
    ((bigSepS_bupd _ _).trans (BIUpdate.mono bigSepS_sep.1))
  iintro ⟨%ℓ, H⟩
  imod Obl.fuel_large k ℓ hwf a $$ H with ⟨H, H₁⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  · iexists ℓ
    iexact H₁

end Fuel

/-! ## Witness induction -/

section Witness

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

open BigSepM BigSepS LawfulPartialMap LawfulFiniteMap

omit [ModelGS Idx GF] in
/-- The union of `Std.ExtTreeMap` is right-biased: `F ∪ G` takes the values of `G`. -/
theorem OblMap.union_insert {V : Type _} (F G : OblMap V) (k : OblId) (v : V) :
    F ∪ G.insert k v = (F ∪ G).insert k v :=
  Std.ExtTreeMap.union_insert_right_eq_insert_union (p := ⟨k, v⟩)

omit [ModelGS Idx GF] in
theorem OblMap.union_empty {V : Type _} (F : OblMap V) : F ∪ ∅ = F :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_empty]; rfl

omit [ModelGS Idx GF] in
theorem OblMap.empty_union {V : Type _} (F : OblMap V) : ∅ ∪ F = F :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_empty, Option.or_none]

/-- Adding the fuels `G` to the witness induction, each `(l, m)` given as fuel `m * ▽` at a
layer `l` above `ℓ`; the entries of `F` at an obligation of `G` are replaced, their fuel
dropped. -/
theorem Wit.fuels_add_map_gen (k : OblId) (ℓ : Layer) (α : Fuel) (F G : OblMap (Layer × Measure)) :
    Wit.fuels (GF := GF) k ℓ α F ⊢
      ([∗map] g ↦ lm ∈ G, ⌜ℓ < lm.1⌝ ∗ Obl.fuel g lm.1 (lm.2 * ▽)) ==∗
        Wit.fuels k ℓ α (F ∪ G) := by
  induction G using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [OblMap.union_empty]
    iintro W -
    imodintro
    iexact W
  | hins f x G hf ih =>
    rw [show F ∪ PartialMap.insert G f x = (F ∪ G).insert f x by
      rw [← OblMap.insert_eq, OblMap.union_insert]]
    iintro W Fs
    icases (bigSepM_insert hf).1 $$ Fs with ⟨⟨%hl, Ff⟩, Fs⟩
    imod ih $$ W Fs with W
    iapply Wit.fuels_add k α (F ∪ G) f x.2 hl $$ W Ff

theorem Wit.fuels_add_map (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure))
    (G : OblIds) (l : Layer) (m : Measure) (hl : ℓ < l) :
    Wit.fuels (GF := GF) k ℓ α F ⊢ ([∗set] g ∈ G, Obl.fuel g l (m * ▽)) ==∗
      Wit.fuels k ℓ α (F ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))) := by
  iintro W Fs
  iapply Wit.fuels_add_map_gen k ℓ α F _ $$ W
  iapply (bigSepM_ofSet _ G (l, m)).2
  iapply bigSepS_impl $$ Fs
  imodintro
  iintro %g %_ F
  isplitr
  · ipureintro
    exact hl
  · iexact F

theorem Wit.fuels_ind (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure))
    (P : IProp GF) :
    □ ((Wit.cred k 1 ==∗ ([∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 lm.2) ∗ P) ==∗ P) ∗
      Wit.fuels k ℓ α F ⊢ |==> P := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    iintro ⟨#H, WF⟩
    iapply H
    iintro Wc
    imod Wit.fuels_decr k ℓ α F $$ WF Wc with ⟨%α₀, %hlt, WF, Fs⟩
    imod IH α₀ hlt $$ [WF] with HP
    · isplitl []
      · iexact H
      · iexact WF
    imodintro
    isplitl [Fs]
    · iexact Fs
    · iexact HP

/-- Witness-layer induction (WIT-IND): every credit of `k` can be exchanged for fuel `m` of each
`g ∈ G` until `P` holds. -/
theorem Wit.layer_ind (k : OblId) (ℓ : Layer) (G : OblIds) (l : Layer) (m : Measure) (P : IProp GF)
    (hl : ℓ < l) :
    □ ((Wit.cred k 1 ==∗ ([∗set] g ∈ G, Obl.fuel g l m) ∗ P) ==∗ P) ∗ Wit.layer k ℓ ∗
      ([∗set] g ∈ G, Obl.fuel g l (m * ▽)) ⊢ |==> P := by
  have hmap : ([∗map] f ↦ lm ∈ (∅ ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))),
      Obl.fuel (GF := GF) f lm.1 lm.2) ⊣⊢ [∗set] g ∈ G, Obl.fuel g l m := by
    rw [OblMap.empty_union]
    exact bigSepM_ofSet _ G (l, m)
  iintro ⟨#IND, #Wl, FG⟩
  icases Wit.fuels_init k ℓ $$ Wl with ⟨%α, Wf0⟩
  imod Wit.fuels_add_map k ℓ α ∅ G l m hl $$ Wf0 FG with WF
  iapply Wit.fuels_ind k ℓ α _ P
  isplitl []
  · imodintro
    iintro H
    iapply IND
    iintro Wc
    imod H $$ Wc with ⟨Fs, HP⟩
    imodintro
    isplitl [Fs]
    · iapply hmap.1 $$ Fs
    · iexact HP
  · iexact WF

/-! ### Fairness witnesses -/

/-- Collecting the fuels `G` in the package of the fairness witness `k`, each `(l, m)` given as
fuel `m * ▽` at any layer `l`; the entries of `F` at an obligation of `G` are replaced, their
fuel dropped. -/
theorem Fair.fuels_add_map_gen (k : FairWitId) (α : Fuel) (F G : OblMap (Layer × Measure)) :
    Fair.fuels (GF := GF) k α F ⊢
      ([∗map] g ↦ lm ∈ G, Obl.fuel g lm.1 (lm.2 * ▽)) ==∗ Fair.fuels k α (F ∪ G) := by
  induction G using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [OblMap.union_empty]
    iintro W -
    imodintro
    iexact W
  | hins g x G hg ih =>
    rw [show F ∪ PartialMap.insert G g x = (F ∪ G).insert g x by
      rw [← OblMap.insert_eq, OblMap.union_insert]]
    iintro W Fs
    icases (bigSepM_insert hg).1 $$ Fs with ⟨Ff, Fs⟩
    imod ih $$ W Fs with W
    iapply Fair.fuels_add k α (F ∪ G) g x.1 x.2 $$ W Ff

theorem Fair.fuels_add_map (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) (G : OblIds)
    (l : Layer) (m : Measure) :
    Fair.fuels (GF := GF) k α F ⊢ ([∗set] g ∈ G, Obl.fuel g l (m * ▽)) ==∗
      Fair.fuels k α (F ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))) := by
  iintro W Fs
  iapply Fair.fuels_add_map_gen k α F _ $$ W
  iapply (bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 (lm.2 * ▽)) G (l, m)).2 $$ Fs

theorem Fair.fuels_ind (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure))
    (P : IProp GF) :
    □ ((Fair.cred k 1 ==∗ ([∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2) ∗ P) ==∗ P) ∗
      Fair.fuels k α F ⊢ |==> P := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    iintro ⟨#H, WF⟩
    iapply H
    iintro Wc
    imod Fair.fuels_decr k α F $$ WF Wc with ⟨%α₀, %hlt, WF, Fs⟩
    imod IH α₀ hlt $$ [WF] with HP
    · isplitl []
      · iexact H
      · iexact WF
    imodintro
    isplitl [Fs]
    · iexact Fs
    · iexact HP

theorem Fair.witnesses_empty : ⊢ Fair.witnesses (GF := GF) ∅ := by
  unfold Fair.witnesses
  iapply bigSepS_empty.mpr
  iempintro

theorem Fair.witnesses_singleton (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit (GF := GF) k f e ⊢ Fair.witnesses {k} := by
  unfold Fair.witnesses
  iintro #Hw
  iapply bigSepS_singleton.mpr
  iexists f, e
  iexact Hw

/-- The outcome of the fairness witness `k ∈ Rf`, out of the outcomes that a step returns. -/
theorem Fair.outcomes_delete {Rf : FairWitIds} {k : FairWitId} (hk : k ∈ Rf)
    (mv : Idx → CounterMove) (f : Idx) (e : Nat) :
    Fair.wit (GF := GF) k f e ⊢ Fair.outcomes mv Rf -∗
      Fair.outcome k f e (mv f) ∗ Fair.outcomes mv (Rf \ {k}) := by
  unfold Fair.outcomes
  iintro #Hw HO
  icases (bigSepS_delete hk).1 $$ HO with ⟨⟨%f', %e', #Hw', Hk⟩, HO⟩
  icases Fair.wit_agree k f f' e e' $$ Hw Hw' with %⟨rfl, rfl⟩
  iframe Hk HO

theorem Fair.outcomes_singleton (mv : Idx → CounterMove) (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit (GF := GF) k f e ⊢ Fair.outcomes mv {k} -∗ Fair.outcome k f e (mv f) := by
  iintro #Hw HO
  icases Fair.outcomes_delete (LawfulSet.mem_singleton.mpr rfl) mv f e $$ Hw HO with ⟨HO, -⟩
  iexact HO

/-- With the counts `c` held, a refused attempt gives the fairness witness of `f` allocated at
the count of `f` a credit. -/
theorem Fair.counts_outcome_drop {c : FunMap Idx Nat} {f : Idx} {e : Nat} (h : c f = some e)
    (k : FairWitId) :
    Fair.counts (GF := GF) c ∗ Fair.outcome k f e .drop ⊢ Fair.counts c ∗ Fair.cred k 1 := by
  iintro ⟨Hc, Hcr | #Hg⟩
  · iframe Hc Hcr
  · iexfalso
    iapply Fair.counts_granted_false h (Nat.lt_succ_self e)
    iframe Hc Hg

theorem Fair.count_outcome_drop (f : Idx) (e : Nat) (k : FairWitId) :
    Fair.count (GF := GF) f e ∗ Fair.outcome k f e .drop ⊢ Fair.count f e ∗ Fair.cred k 1 := by
  iintro ⟨Hc, Hcr | #Hg⟩
  · iframe Hc Hcr
  · iexfalso
    iapply Fair.count_granted_false (Nat.lt_succ_self e)
    iframe Hc Hg

/-- With at most one assumption, the constant family of counts is the count of any `f`. -/
theorem Fair.counts_const [Subsingleton Idx] (f : Idx) (e : Nat) :
    Fair.counts (GF := GF) (fun _ => some e) ⊣⊢ Fair.count f e := by
  classical
  refine (BiEntails.of_eq (congrArg Fair.counts (funext fun g => ?_))).trans
    (Fair.counts_singleton f e)
  simp [Subsingleton.elim g f, FunMap.insert_apply]

/-- The counts that a step returns for the count of `f` alone, handed in as a bundle. -/
theorem Fair.counts_singleton_grants [DecidableEq Idx] (mv : Idx → CounterMove) (f : Idx)
    (e : Nat) :
    Fair.counts (fun g => ((insert ∅ f e : FunMap Idx Nat) g).map (· + (mv g).grants))
      ⊣⊢@{IProp GF} Fair.count f (e + (mv f).grants) := by
  refine (BiEntails.of_eq (congrArg Fair.counts (funext fun g => ?_))).trans
    (Fair.counts_singleton f _)
  by_cases hg : f = g
  · subst hg
    simp [FunMap.insert_apply]
  · simp [FunMap.insert_apply, hg, FunMap.empty_apply]

/-- The premise of the step rules for the count of `f` alone: the step grants only `f`. -/
theorem Fair.grantsOnly_singleton_iff [DecidableEq Idx] {mv : Idx → CounterMove} {f : Idx}
    {e : Nat} :
    GrantsOnly (fun g => ((insert ∅ f e : FunMap Idx Nat) g).isSome) mv ↔ GrantsOnly (· = f) mv :=
  forall_congr' fun g => imp_congr_right fun _ => by
    by_cases hg : f = g
    · subst hg
      simp [FunMap.insert_apply]
    · simp [FunMap.insert_apply, hg, FunMap.empty_apply, Ne.symm hg]

/-! ### The counts of a part of the family -/

open Classical in
/-- The counts `c` of the assumptions in `S`: every `f` in `S` has been granted exactly `c f`
times. -/
def Fair.countsOn (S : Idx → Prop) (c : Idx → Nat) : IProp GF :=
  Fair.counts fun f => if S f then some (c f) else none

theorem Fair.countsOn_congr {S S' : Idx → Prop} {c c' : Idx → Nat} (hS : ∀ f, S f ↔ S' f)
    (hc : ∀ f, S f → c f = c' f) : Fair.countsOn (GF := GF) S c ⊣⊢ Fair.countsOn S' c' := by
  unfold Fair.countsOn
  refine BiEntails.of_eq (congrArg Fair.counts (funext fun f => ?_))
  by_cases h : S f
  · rw [ite_eq_left h, ite_eq_left ((hS f).1 h), hc f h]
  · rw [ite_eq_right h, ite_eq_right (mt (hS f).2 h)]

/-- The counts of the whole family. -/
theorem Fair.countsOn_true (c : Idx → Nat) :
    Fair.countsOn (GF := GF) (fun _ => True) c ⊣⊢ Fair.counts fun f => some (c f) := by
  unfold Fair.countsOn
  exact BiEntails.of_eq (congrArg Fair.counts (funext fun _ => ite_eq_left trivial))

/-- `Fair.countsOn` splits along a partition of its part. -/
theorem Fair.countsOn_union {S S₁ S₂ : Idx → Prop} (c : Idx → Nat)
    (h : ∀ f, S f ↔ S₁ f ∨ S₂ f) (hd : ∀ f, S₁ f → ¬ S₂ f) :
    Fair.countsOn (GF := GF) S c ⊣⊢ Fair.countsOn S₁ c ∗ Fair.countsOn S₂ c := by
  unfold Fair.countsOn
  refine (BiEntails.of_eq (congrArg Fair.counts (funext fun f => ?_))).trans
    (Fair.counts_union fun f => ?_)
  · by_cases h₁ : S₁ f
    · rw [ite_eq_left ((h f).2 (.inl h₁)), ite_eq_left h₁]
      rfl
    · by_cases h₂ : S₂ f
      · rw [ite_eq_left ((h f).2 (.inr h₂)), ite_eq_right h₁, ite_eq_left h₂]
        rfl
      · rw [ite_eq_right fun hS => ((h f).1 hS).elim h₁ h₂, ite_eq_right h₁, ite_eq_right h₂]
        rfl
  · by_cases h₁ : S₁ f
    · exact .inr (ite_eq_right (hd f h₁))
    · exact .inl (ite_eq_right h₁)

/-- The counts of the assumptions whose owner is at least `n` split into the counts of owner `n`
and those whose owner is at least `n + 1`: a thread that keeps the counts of the threads not yet
forked hands the next one its share. -/
theorem Fair.countsOn_le_owner (owner : Idx → ThreadId) (n : ThreadId) (c : Idx → Nat) :
    Fair.countsOn (GF := GF) (fun f => n ≤ owner f) c ⊣⊢
      Fair.countsOn (fun f => owner f = n) c ∗ Fair.countsOn (fun f => n + 1 ≤ owner f) c :=
  Fair.countsOn_union c (fun f => (Nat.le_iff_lt_or_eq (m := owner f)).trans
      (or_comm.trans (or_congr eq_comm .rfl)))
    fun _ h₁ h₂ => Nat.not_succ_le_self n (h₁ ▸ h₂)

/-- One count out of the counts of a part. -/
theorem Fair.countsOn_take {S : Idx → Prop} {c : Idx → Nat} {f : Idx} (hf : S f) :
    Fair.countsOn (GF := GF) S c ⊣⊢
      Fair.count f (c f) ∗ Fair.countsOn (fun g => S g ∧ g ≠ f) c := by
  classical
  unfold Fair.countsOn
  refine (Fair.counts_delete (f := f) (e := c f) (ite_eq_left hf)).trans
    (sep_congr_right (BiEntails.of_eq (congrArg Fair.counts (funext fun g => ?_))))
  rw [FunMap.delete_apply]
  by_cases hg : f = g
  · subst hg
    rw [ite_eq_left rfl, ite_eq_right fun h => h.2 rfl]
  · rw [ite_eq_right hg]
    by_cases hS : S g
    · rw [ite_eq_left hS, ite_eq_left ⟨hS, Ne.symm hg⟩]
    · rw [ite_eq_right hS, ite_eq_right fun h => hS h.1]

/-- A count put back into the counts of a part, at a count `e` of its own. -/
theorem Fair.countsOn_insert {S : Idx → Prop} {c c' : Idx → Nat} {f : Idx} {e : Nat} (hf : S f)
    (he : c' f = e) (hc : ∀ g, g ≠ f → c' g = c g) :
    Fair.count f e ∗ Fair.countsOn (fun g => S g ∧ g ≠ f) c ⊢ Fair.countsOn (GF := GF) S c' := by
  subst he
  exact (sep_mono_right (Fair.countsOn_congr (fun _ => .rfl) fun g hg => (hc g hg.2).symm).1).trans
    (Fair.countsOn_take hf).2

/-- The lower bound of an assumption, read off the counts of a part. -/
theorem Fair.countsOn_granted {S : Idx → Prop} {c : Idx → Nat} {f : Idx} (hf : S f) :
    Fair.countsOn (GF := GF) S c ⊢ Fair.granted f (c f) := by
  unfold Fair.countsOn
  exact Fair.counts_granted (ite_eq_left hf)

/-- The counts of the empty part. -/
theorem Fair.countsOn_false (c : Idx → Nat) :
    ⊢@{IProp GF} |==> Fair.countsOn (fun _ => False) c := by
  unfold Fair.countsOn
  exact Fair.counts_none.trans
    (BIUpdate.mono (Fair.counts_congr fun _ => (ite_eq_right not_false).symm))

/-- With the counts of a part held, a refused attempt of an assumption of the part gives the
fairness witness allocated at its count a credit. -/
theorem Fair.countsOn_outcome_drop {S : Idx → Prop} {c : Idx → Nat} {f : Idx} {e : Nat}
    (hf : S f) (he : c f = e) (k : FairWitId) :
    Fair.countsOn (GF := GF) S c ∗ Fair.outcome k f e .drop ⊢
      Fair.countsOn S c ∗ Fair.cred k 1 := by
  classical
  unfold Fair.countsOn
  exact Fair.counts_outcome_drop (by rw [ite_eq_left hf, he]) k

/-! ### Fuels for an induction on an embedded well-founded order -/

/-- Each fuel `(l, m)` of `F`, times the rank of `a`. -/
def embedFuels {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (F : OblMap (Layer × Measure)) : IProp GF :=
  iprop([∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 (lm.2 * ⟪hwf, a⟫))

theorem embedFuels_init {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    ⊢ embedFuels (GF := GF) hwf a ∅ := by
  unfold embedFuels
  exact bigSepM_empty.2

/-- Adding fuel `m * ℵ` at `l` for each `g ∈ G`; the entries of `F` at an obligation of `G` are
replaced, their fuel dropped. -/
theorem embedFuels_add_map {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (F : OblMap (Layer × Measure)) (G : OblIds) (l : Layer) (m : Measure) :
    embedFuels (GF := GF) hwf a F ⊢ ([∗set] g ∈ G, Obl.fuel g l (m * ℵ)) ==∗
      embedFuels hwf a (F ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))) := by
  unfold embedFuels
  induction G using FiniteSet.set_ind with
  | hemp =>
    rw [ofSet_empty, OblMap.union_empty]
    iintro E -
    imodintro
    iexact E
  | hadd g G hg ih =>
    rw [ofSet_insert, ← OblMap.insert_eq, OblMap.union_insert, OblMap.insert_eq]
    iintro E Fs
    icases (bigSepS_insert hg).1 $$ Fs with ⟨Fg, Fs⟩
    imod ih $$ E Fs with E
    imod Obl.fuel_mono g l (μ₁ := m * ⟪hwf, a⟫) (by
      rw [Measure.rep_mul, Measure.rep_mul]
      exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
        (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt l hwf a))) $$ Fg with Fg
    imodintro
    iapply bigSepM_insert_delete.2
    isplitl [Fg]
    · iexact Fg
    · iapply bigSepM_subseteq delete_subset_self $$ E

theorem embedFuels_decr {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a a' : A}
    (F : OblMap (Layer × Measure)) (h : r a' a) :
    embedFuels (GF := GF) hwf a F ⊢
      |==> (embedFuels hwf a' F ∗ [∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 lm.2) := by
  unfold embedFuels
  exact (bigSepM_mono_of_forall fun {f} {lm : Layer × Measure} => Obl.fuel_mul f lm.1 lm.2
    (Measure.rep_embed_lt lm.1 hwf h)).trans <|
    (bigSepM_bupd _).trans (BIUpdate.mono (BiEntails.of_eq bigSepM_sep_eq).1)

/-- The credits of `m + 1` steps give those of one step. -/
theorem Wit.creds_of_nat (R : OblIds) (m : Nat) :
    ([∗set] r ∈ R, Wit.cred (GF := GF) r ((m + 1 : Nat) : Fuel) ∨ Obl.discharged r) ⊢
      Wit.creds R := by
  unfold Wit.creds
  refine BigSepS.bigSepS_mono fun _ => ?_
  iintro (H | #H)
  · ileft
    rw [show ((m + 1 : Nat) : Fuel) = (m : Fuel) +ₕ 1 from (Ordinals.Ordinal.nadd_ofNat m 1).symm]
    icases (Wit.cred_split _ _ _).mp $$ H with ⟨-, H⟩
    iexact H
  · iright
    iexact H

/-- No witnesses. -/
theorem Wit.layers_empty : ⊢ Wit.layers (GF := GF) ∅ := by
  unfold Wit.layers
  iapply BigSepS.bigSepS_empty.mpr
  iempintro

/-- What a step that observes the witness `k` gives back: a credit of `k`, or its discharge. -/
theorem Wit.creds_singleton (k : OblId) :
    Wit.creds (GF := GF) {k} ⊢ Wit.cred k 1 ∨ Obl.discharged k := by
  unfold Wit.creds
  exact BigSepS.bigSepS_singleton.mp

end Witness

/-! ## Model updates in their usual shapes -/

section ModelUpdates

variable {Expr State Event : Type} {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF]

open BigSepS LawfulSet

/-! ### Bills -/

/-- The bill of a parent becomes its children. -/
theorem Par.bill_resync (E : CoPset) (p : Parent) (K B : OblIds) :
    Par.kids (GF := GF) p K ⊢ Par.bill p B -∗ |={E}=>m Par.kids p K ∗ Par.bill p K := by
  cases p with
  | thread i =>
    iintro Hk Hb
    imod Th.carriers_resync E i B K $$ Hb Hk with ⟨Hb, Hk⟩
    imodintro
    iframe Hk Hb
  | obl q =>
    iintro Hk -
    imodintro
    iframe Hk

/-- A discharged obligation leaves the bill of a parent. -/
theorem Par.bill_erase_discharged (E : CoPset) (p : Parent) (B : OblIds) (k : OblId) :
    Par.bill (GF := GF) p B ⊢ Obl.discharged k -∗ |={E}=>m Par.bill p (B.erase k) := by
  cases p with
  | thread i => exact Th.carriers_erase_discharged E i B k
  | obl q =>
    iintro - -
    imodintro
    iempintro

/-! ### Allocation and moves -/

/-- A fairness witness of `f`, allocated by the holder of the count `e` of `f`: at `e`. -/
theorem Fair.wit_alloc_of_count (E : CoPset) (f : Idx) (e : Nat) :
    Fair.count (GF := GF) f e ⊢ |={E}=>m ∃ k, Fair.count f e ∗ Fair.wit k f e := by
  iintro Hc
  ihave #Hg := Fair.count_granted f e $$ Hc
  imod Fair.wit_alloc E f e $$ Hg with ⟨%k, %e', %he, #Hw⟩
  icases Fair.wit_count_le k f e' e $$ [$Hw $Hc] with %hle
  obtain rfl : e = e' := Nat.le_antisymm he hle
  imodintro
  iexists k
  iframe Hc Hw

/-- A fairness witness of `f`, allocated by the holder of the counts `c` at the count `e` of
`f`. -/
theorem Fair.wit_alloc_of_counts (E : CoPset) {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = some e) :
    Fair.counts (GF := GF) c ⊢ |={E}=>m ∃ k, Fair.counts c ∗ Fair.wit k f e := by
  iintro Hc
  ihave #Hg := Fair.counts_granted h $$ Hc
  imod Fair.wit_alloc E f e $$ Hg with ⟨%k, %e', %he, #Hw⟩
  icases Fair.wit_counts_le h $$ [$Hw $Hc] with %hle
  obtain rfl : e = e' := Nat.le_antisymm he hle
  imodintro
  iexists k
  iframe Hc Hw

/-- A fairness witness of an assumption of a part, allocated by the holder of the counts of the
part: at its count. -/
theorem Fair.wit_alloc_of_countsOn (E : CoPset) {S : Idx → Prop} {c : Idx → Nat} {f : Idx}
    (hf : S f) :
    Fair.countsOn (GF := GF) S c ⊢ |={E}=>m ∃ k, Fair.countsOn S c ∗ Fair.wit k f (c f) := by
  classical
  unfold Fair.countsOn
  exact Fair.wit_alloc_of_counts E (ite_eq_left hf)

theorem Obl.alloc_assigned (E : CoPset) (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k (Qp.half 1) ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        (∀ (E : CoPset) (N : Namespace) (P R : IProp GF), ▷ P ={E}=∗ Obl.inv N k P R) := by
  iintro Hl C HB
  imod Obl.new E p K B ℓ μ $$ Hl C HB with ⟨%k, %hk, C, HB, Ck, A, F, W⟩
  icases (Obl.assigned_halves k).1 $$ A with ⟨A1, A2⟩
  imodintro
  iexists k
  iframe C HB Ck A1 F W
  isplitr
  · ipureintro
    exact hk
  iintro %E' %N %P %R HP
  iapply Obl.inv_alloc_assigned E' N k P R $$ A2 HP

/-- Moving a set `X` of children of `p₁` below `p₂`, into the bill of `p₂`: one unit of fuel
each, each at its own layer. -/
theorem Obl.move_set_gen (E : CoPset) (p₁ p₂ : Parent) (K₁ K₂ B₂ X : OblIds) (hX : X ⊆ K₁) :
    Par.kids (GF := GF) p₁ K₁ ⊢ Par.kids p₂ K₂ -∗ Par.bill p₂ B₂ -∗
      ([∗set] k ∈ X, ∃ ℓ : Layer, Par.below p₂ ℓ ∗ Obl.fuel k ℓ 1) -∗
      |={E}=>m ⌜X ## K₂⌝ ∗ Par.kids p₁ (K₁ \ X) ∗ Par.kids p₂ (X ∪ K₂) ∗
        Par.bill p₂ (X ∪ B₂) := by
  induction X using FiniteSet.set_ind with
  | hemp =>
    rw [diff_empty, union_empty_left, union_empty_left]
    iintro P1 P2 HB -
    imodintro
    iframe P1 P2 HB
    ipureintro
    exact disjoint_empty_left
  | hadd x X hx ih =>
    have hbig := bigSepS_insert (Φ := fun k => iprop(∃ ℓ : Layer, Par.below (GF := GF) p₂ ℓ ∗
      Obl.fuel k ℓ 1)) hx
    rw [LawfulSet.insert_union] at hX hbig ⊢
    have hxK : x ∈ K₁ \ X :=
      mem_diff.mpr ⟨hX x (mem_union.mpr (.inl (mem_singleton.mpr rfl))), hx⟩
    have e₁ : K₁ \ ({x} ∪ X) = (K₁ \ X).erase x := by
      rw [OblIds.erase_eq_diff]
      exact LawfulSet.ext fun y => by simp only [mem_diff, mem_union, mem_singleton]; grind
    have e₂ : ∀ S : OblIds, {x} ∪ X ∪ S = (X ∪ S).insert x := fun S => by
      rw [insert_eq_singleton_union_extTreeSet]
      exact LawfulSet.ext fun y => by simp only [mem_union, mem_singleton]; grind
    rw [e₁, e₂, e₂]
    iintro P1 P2 HB Fs
    icases hbig.1 $$ Fs with ⟨⟨%ℓ, Hl, Fx⟩, Fs⟩
    imod ih (fun y hy => hX y (mem_union.mpr (.inr hy))) $$ P1 P2 HB Fs
      with ⟨%hdis, P1, P2, HB⟩
    imod Obl.move E p₁ p₂ (K₁ \ X) (X ∪ K₂) (X ∪ B₂) x ℓ hxK $$ Hl P1 P2 HB Fx
      with ⟨%hx₂, P1, P2, HB⟩
    imodintro
    iframe P1 P2 HB
    ipureintro
    intro y ⟨hy, hy₂⟩
    rcases mem_union.mp hy with hy | hy
    · exact hx₂ (mem_singleton.mp hy ▸ mem_union.mpr (.inr hy₂))
    · exact hdis y ⟨hy, hy₂⟩

/-- Moving a set `X` of children of `p₁` below the thread `j`, into its bill: one unit of fuel
each, at any layer. -/
theorem Obl.move_thread_set (E : CoPset) (p₁ : Parent) (j : ThreadId) (K₁ K₂ B₂ X : OblIds)
    (hX : X ⊆ K₁) :
    Par.kids (GF := GF) p₁ K₁ ⊢ thKids j K₂ -∗ thCarriers j B₂ -∗
      ([∗set] k ∈ X, ∃ ℓ : Layer, Obl.fuel k ℓ 1) -∗
      |={E}=>m ⌜X ## K₂⌝ ∗ Par.kids p₁ (K₁ \ X) ∗ thKids j (X ∪ K₂) ∗ thCarriers j (X ∪ B₂) := by
  iintro P1 P2 HB Fs
  iapply Obl.move_set_gen E p₁ (.thread j) K₁ K₂ B₂ X hX $$ P1 P2 HB
  iapply bigSepS_impl $$ Fs
  imodintro
  iintro %k %_ ⟨%ℓ, F⟩
  iexists ℓ
  iframe F
  iapply Par.below_thread j ℓ

/-- Moving a set `X` of children of `p₁` below the obligation `q`: one unit of fuel each, each at
a layer above the witness layer `ℓq` of `q`. -/
theorem Obl.move_obl_set (E : CoPset) (p₁ : Parent) (q : OblId) (K₁ K₂ X : OblIds) (ℓq : Layer)
    (hX : X ⊆ K₁) :
    Wit.layer (GF := GF) q ℓq ⊢ Par.kids p₁ K₁ -∗ oblKids q K₂ -∗
      ([∗set] k ∈ X, ∃ ℓ : Layer, ⌜ℓq < ℓ⌝ ∗ Obl.fuel k ℓ 1) -∗
      |={E}=>m ⌜X ## K₂⌝ ∗ Par.kids p₁ (K₁ \ X) ∗ oblKids q (X ∪ K₂) := by
  iintro #W P1 P2 Fs
  imod Obl.move_set_gen E p₁ (.obl q) K₁ K₂ ∅ X hX $$ P1 P2 [] [Fs] with ⟨%hdis, P1, P2, -⟩
  · iempintro
  · iapply bigSepS_impl $$ Fs
    imodintro
    iintro %k %_ ⟨%ℓ, %hl, F⟩
    iexists ℓ
    iframe F
    iapply Par.below_obl q hl $$ W
  imodintro
  iframe P1 P2
  ipureintro
  exact hdis

/-- Moving a set `X` of children of `k` up to the parent `p` of `k`, into the bill of `p`, for
free. -/
theorem Obl.move_up_set (E : CoPset) (p : Parent) (K B : OblIds) (k : OblId) (Kk X : OblIds)
    (hk : k ∈ K) (hX : X ⊆ Kk) :
    Par.kids (GF := GF) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗
      |={E}=>m ⌜X ## K⌝ ∗ Par.kids p (X ∪ K) ∗ Par.bill p (X ∪ B) ∗ oblKids k (Kk \ X) := by
  induction X using FiniteSet.set_ind with
  | hemp =>
    rw [diff_empty, union_empty_left, union_empty_left]
    iintro P HB Ck
    imodintro
    iframe P HB Ck
    ipureintro
    exact disjoint_empty_left
  | hadd x X hx ih =>
    rw [LawfulSet.insert_union] at hX ⊢
    have hxK : x ∈ Kk \ X :=
      mem_diff.mpr ⟨hX x (mem_union.mpr (.inl (mem_singleton.mpr rfl))), hx⟩
    have e₁ : Kk \ ({x} ∪ X) = (Kk \ X).erase x := by
      rw [OblIds.erase_eq_diff]
      exact LawfulSet.ext fun y => by simp only [mem_diff, mem_union, mem_singleton]; grind
    have e₂ : ∀ S : OblIds, {x} ∪ X ∪ S = (X ∪ S).insert x := fun S => by
      rw [insert_eq_singleton_union_extTreeSet]
      exact LawfulSet.ext fun y => by simp only [mem_union, mem_singleton]; grind
    rw [e₁, e₂, e₂]
    iintro P HB Ck
    imod ih (fun y hy => hX y (mem_union.mpr (.inr hy))) $$ P HB Ck with ⟨%hdis, P, HB, Ck⟩
    imod Obl.move_up E p (X ∪ K) (X ∪ B) k (Kk \ X) x (mem_union.mpr (.inr hk)) hxK $$ P HB Ck
      with ⟨%hx₂, P, HB, Ck⟩
    imodintro
    iframe P HB Ck
    ipureintro
    intro y ⟨hy, hy₂⟩
    rcases mem_union.mp hy with hy | hy
    · exact hx₂ (mem_singleton.mp hy ▸ mem_union.mpr (.inr hy₂))
    · exact hdis y ⟨hy, hy₂⟩

theorem Obl.alloc_discharged (E : CoPset) (ℓ : Layer) :
    ⊢ |={E}=>m ∃ k : OblId, Obl.discharged (GF := GF) k ∗ Wit.layer k ℓ ∗
      (∀ (E : CoPset) (N : Namespace) (P R : IProp GF), ▷ R ={E}=∗ Obl.inv N k P R) := by
  imod Obl.new_discharged E ℓ with ⟨%k, #D, W⟩
  imodintro
  iexists k
  iframe D W
  iintro %E' %N %P %R HR
  iapply Obl.inv_alloc_discharged E' N k P R $$ D HR

theorem Obl.check_witnesses (E : CoPset) (R : OblIds) :
    ([∗set] r ∈ R, ∃ ℓ : Layer, Wit.layer (GF := GF) r ℓ) ⊢
      |={E}=>m [∗set] r ∈ R, (Wit.cred r 0 ∨ Obl.discharged r) :=
  (bigSepS_mono_of_forall fun r => exists_elim fun ℓ => Obl.check_witness E r ℓ).trans
    (bigSepS_mupd _ E R)

/-! ### Discharge -/

/-- Discharging `k` after moving its children up to its parent `p` (for free), which leaves the
bill of `p`. -/
theorem Obl.discharge_lift_kids (E : CoPset) (p : Parent) (K B : OblIds) (k : OblId) (Kk : OblIds)
    (hk : k ∈ K) :
    Par.kids (GF := GF) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗ Obl.assigned k 1 -∗
      |={E}=>m Par.kids p (Kk ∪ K.erase k) ∗ Par.bill p (Kk ∪ B.erase k) ∗ Obl.discharged k := by
  iintro P HB Ck A
  imod Obl.move_up_set E p K B k Kk Kk hk subset_refl $$ P HB Ck with ⟨%hdis, P, HB, Ck⟩
  rw [diff_all]
  imod Obl.discharge_leaf E p (Kk ∪ K) k (mem_union.mpr (.inr hk)) $$ P Ck A with ⟨P, #D⟩
  imod Par.bill_erase_discharged E p (Kk ∪ B) k $$ HB D with HB
  have hkKk : k ∉ Kk := fun h => hdis k ⟨h, hk⟩
  have e : ∀ S : OblIds, (Kk ∪ S).erase k = Kk ∪ S.erase k := fun S => by
    rw [OblIds.erase_eq_diff, OblIds.erase_eq_diff]
    exact LawfulSet.ext fun y => by
      simp only [mem_diff, mem_union, mem_singleton]
      grind
  imodintro
  iframe D
  rw [← e K, ← e B]
  iframe P HB

/-- Discharging `k` with the invariant `Obl.inv N k P R`: `P` is taken out, and once `R` is
established, `k` (a childless child of `p`) is discharged. -/
theorem Obl.discharge_inv (E : CoPset) (N : Namespace) (k : OblId) (P R : IProp GF)
    (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> ∀ q, Obl.assigned k q -∗
      ▷ (Obl.assigned k q ∗ Obl.assigned k (Qp.half 1) ∗ P) ∗
      (∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗
        Obl.assigned k 1 -∗ ▷ R -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=> Par.kids p (K.erase k) ∗ Obl.discharged k) := by
  iintro #I
  imod Obl.inv_acc_assigned E N k P R hN $$ I with H
  imodintro
  iintro %q A
  icases H $$ %q A with ⟨HP, Hclose⟩
  iframe HP
  iintro %p %K %hk Kp Kk A HR %E'
  imod Obl.discharge_leaf E' p K k hk $$ Kp Kk A with ⟨Kp, #D⟩
  imodintro
  imod Hclose $$ [HR] with -
  · inext
    iapply (Obl.variant_unfold k P R).2
    iright
    iframe D HR
  imodintro
  iframe Kp D

/-! ### Discharging a forest

A forest: the roots `ps` with their children `K p`, and a set `S` closed under the children
`kids k`, each obligation of `S` a child of a root or of an obligation of `S`. -/

private theorem Par.kids_erase_diff (p : Parent) (K : OblIds) (x : OblId) :
    Par.kids (GF := GF) p (K.erase x) ⊢ Par.kids p (K \ {x}) := by
  rw [OblIds.erase_eq_diff]

private theorem bigSepL_kids_diff_discharged (ps : List Parent) (K : Parent → OblIds) (x : OblId) :
    ([∗list] p ∈ ps, Par.kids (GF := GF) p (K p)) ⊢ Obl.discharged x -∗
      [∗list] p ∈ ps, Par.kids p (K p \ {x}) := by
  iintro H #D
  iapply BigSepL.bigSepL_impl $$ H
  imodintro
  iintro %_ %p %_ Hp
  iapply Par.kids_diff_discharged p (K p) x $$ Hp D

private theorem bigSepS_kids_diff_discharged (T : OblIds) (kids : OblId → OblIds) (x : OblId) :
    ([∗set] k ∈ T, (oblKids k (kids k) ∗ Obl.assigned k 1 : IProp GF)) ⊢ Obl.discharged x -∗
      [∗set] k ∈ T, oblKids k (kids k \ {x}) ∗ Obl.assigned k 1 := by
  iintro H #D
  iapply bigSepS_impl $$ H
  imodintro
  iintro %k %_ ⟨Hk, A⟩
  iframe A
  iapply Par.kids_diff_discharged (.obl k) (kids k) x $$ Hk D

/-- Discharging a childless obligation `x`, a child of one of the roots `ps`: every root loses
`x`. -/
private theorem Obl.discharge_leaf_roots (E : CoPset) (ps : List Parent) (K : Parent → OblIds)
    (x : OblId) (hx : ∃ p, p ∈ ps ∧ x ∈ K p) :
    ([∗list] p ∈ ps, Par.kids (GF := GF) p (K p)) ⊢ oblKids x ∅ -∗ Obl.assigned x 1 -∗
      |={E}=>m ([∗list] p ∈ ps, Par.kids p (K p \ {x})) ∗ Obl.discharged x := by
  induction ps with
  | nil =>
    obtain ⟨p, hp, -⟩ := hx
    exact (List.not_mem_nil hp).elim
  | cons q ps ih =>
    iintro Hl Hx A
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hq, Hps⟩
    by_cases hq : x ∈ K q
    · imod Obl.discharge_leaf E q (K q) x hq $$ Hq Hx A with ⟨Hq, #D⟩
      ihave Hq := Par.kids_erase_diff q (K q) x $$ Hq
      ihave Hps := bigSepL_kids_diff_discharged ps K x $$ Hps D
      imodintro
      iframe D
      iapply BigSepL.bigSepL_cons.2
      iframe Hq Hps
    · have hx' : ∃ p, p ∈ ps ∧ x ∈ K p := by
        obtain ⟨p, hp, hxp⟩ := hx
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (hq hxp).elim
        · exact ⟨p, hp, hxp⟩
      imod ih hx' $$ Hps Hx A with ⟨Hps, D⟩
      imodintro
      iframe D
      iapply BigSepL.bigSepL_cons.2
      rw [diff_subset_disj (disjoint_singleton_right.2 hq)]
      iframe Hq Hps

/-- `Obl.discharge_forest` for a given rank of the forest. -/
private theorem Obl.discharge_forest_of_rank (E : CoPset) (ps : List Parent) (r : OblId → Fuel)
    (S : OblIds) :
    ∀ (K : Parent → OblIds) (kids : OblId → OblIds), (∀ k, k ∈ S → kids k ⊆ S) →
      (∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k) →
      (∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x) →
      ([∗list] p ∈ ps, Par.kids (GF := GF) p (K p)) ⊢
        ([∗set] k ∈ S, oblKids k (kids k) ∗ Obl.assigned k 1) -∗
          |={E}=>m ([∗list] p ∈ ps, Par.kids p (K p \ S)) ∗ [∗set] k ∈ S, Obl.discharged k := by
  induction S using WellFounded.induction (FiniteSet.set_wf (S := OblIds)) with
  | h S IH =>
    intro K kids hclosed hcovered hr
    by_cases hS : S = ∅
    · subst hS
      simp only [diff_empty]
      iintro Hps -
      imodintro
      iframe Hps
      iapply bigSepS_empty.2
      iempintro
    obtain ⟨x, hxS, hxk⟩ := OblIds.exists_leaf r hclosed hr hS
    have hS' : S \ {x} ⊂ S := ssubset_subset.2 ⟨diff_subset_left, fun h => by
      have hx := h ▸ hxS
      exact (mem_diff.1 hx).2 (mem_singleton.2 rfl)⟩
    have hxkids : ∀ k y, y ∈ kids k → k ≠ x := fun k y hy hk => by
      rw [hk, hxk] at hy
      exact mem_empty hy
    have ih := IH (S \ {x}) hS' (fun p => K p \ {x}) (fun k => kids k \ {x})
      (fun k hk y hy => by
        rw [mem_diff] at hk hy ⊢
        exact ⟨hclosed k hk.1 y hy.1, hy.2⟩)
      (fun y hy => by
        rw [mem_diff] at hy
        rcases hcovered y hy.1 with ⟨p, hp, hyp⟩ | ⟨k, hk, hyk⟩
        · exact .inl ⟨p, hp, mem_diff.2 ⟨hyp, hy.2⟩⟩
        · exact .inr ⟨k, mem_diff.2 ⟨hk, fun h => hxkids k y hyk (mem_singleton.1 h)⟩,
            mem_diff.2 ⟨hyk, hy.2⟩⟩)
      (fun k hk y hy => hr k (mem_diff.1 hk).1 y (mem_diff.1 hy).1)
    have e : ∀ p, (K p \ {x}) \ (S \ {x}) = K p \ S := fun p => LawfulSet.ext fun y => by
      simp only [mem_diff, mem_singleton]
      grind
    simp only [e] at ih
    have hleaf : (oblKids x (kids x) : IProp GF) ⊢ oblKids x ∅ := by rw [hxk]
    iintro Hps HS
    icases (bigSepS_delete hxS).1 $$ HS with ⟨⟨Hx, Ax⟩, HS⟩
    ihave Hx := hleaf $$ Hx
    rcases hcovered x hxS with hroot | ⟨k, hkS, hxk'⟩
    · imod Obl.discharge_leaf_roots E ps K x hroot $$ Hps Hx Ax with ⟨Hps, #D⟩
      ihave HS := bigSepS_kids_diff_discharged (S \ {x}) kids x $$ HS D
      imod ih $$ Hps HS with ⟨Hps, HD⟩
      imodintro
      iframe Hps
      iapply (bigSepS_delete hxS).2
      iframe D HD
    · have hkx : k ∈ S \ {x} := mem_diff.2 ⟨hkS, fun h => hxkids k x hxk' (mem_singleton.1 h)⟩
      icases (bigSepS_delete hkx).1 $$ HS with ⟨⟨Hk, Ak⟩, HS⟩
      imod Obl.discharge_leaf E (.obl k) (kids k) x hxk' $$ Hk Hx Ax with ⟨Hk, #D⟩
      ihave Hk := Par.kids_erase_diff (.obl k) (kids k) x $$ Hk
      ihave Hps := bigSepL_kids_diff_discharged ps K x $$ Hps D
      ihave HS := bigSepS_kids_diff_discharged ((S \ {x}) \ {k}) kids x $$ HS D
      imod ih $$ Hps [Hk Ak HS] with ⟨Hps, HD⟩
      · iapply (bigSepS_delete hkx).2
        iframe Hk Ak HS
      imodintro
      iframe Hps
      iapply (bigSepS_delete hxS).2
      iframe D HD

/-- Discharging a whole forest below the roots `ps` in one model update. -/
theorem Obl.discharge_forest (E : CoPset) (ps : List Parent) (K : Parent → OblIds) (S : OblIds)
    (kids : OblId → OblIds) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k) :
    ([∗list] p ∈ ps, Par.kids (GF := GF) p (K p)) ⊢
      ([∗set] k ∈ S, oblKids k (kids k) ∗ Obl.assigned k 1) -∗
        |={E}=>m ([∗list] p ∈ ps, Par.kids p (K p \ S)) ∗ [∗set] k ∈ S, Obl.discharged k := by
  iintro Hps HS
  icases bigSepS_sep.1 $$ HS with ⟨HK, HA⟩
  imod Obl.kids_rank E S kids $$ HK with ⟨%⟨r, hr⟩, HK⟩
  iapply Obl.discharge_forest_of_rank E ps r S K kids hclosed hcovered hr $$ Hps
  iapply bigSepS_sep.2
  iframe HK HA

/-- Discharging a whole forest below one parent `p`. -/
theorem Obl.discharge_forest_single (E : CoPset) (p : Parent) (K S : OblIds) (kids : OblId → OblIds)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → x ∈ K ∨ ∃ k, k ∈ S ∧ x ∈ kids k) :
    Par.kids (GF := GF) p K ⊢ ([∗set] k ∈ S, oblKids k (kids k) ∗ Obl.assigned k 1) -∗
      |={E}=>m Par.kids p (K \ S) ∗ [∗set] k ∈ S, Obl.discharged k := by
  iintro Hp HS
  imod Obl.discharge_forest E [p] (fun _ => K) S kids hclosed
    (fun x hx => (hcovered x hx).imp_left fun h => ⟨p, List.mem_singleton_self p, h⟩)
    $$ [Hp] HS with ⟨Hp, HD⟩
  · iapply BigSepL.bigSepL_singleton.2
    iexact Hp
  icases BigSepL.bigSepL_singleton.1 $$ Hp with Hp
  imodintro
  iframe Hp HD

/-- Discharging every obligation below the roots `ps`: the roots end without children. -/
theorem Obl.discharge_forest_all (E : CoPset) (ps : List Parent) (K : Parent → OblIds) (S : OblIds)
    (kids : OblId → OblIds) (hK : ∀ p, p ∈ ps → K p ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k) :
    ([∗list] p ∈ ps, Par.kids (GF := GF) p (K p)) ⊢
      ([∗set] k ∈ S, oblKids k (kids k) ∗ Obl.assigned k 1) -∗
        |={E}=>m ([∗list] p ∈ ps, Par.kids p ∅) ∗ [∗set] k ∈ S, Obl.discharged k := by
  iintro Hps HS
  imod Obl.discharge_forest E ps K S kids hclosed hcovered $$ Hps HS with ⟨Hps, HD⟩
  imodintro
  iframe HD
  iapply BigSepL.bigSepL_mono ?_ $$ Hps
  intro _ p hp
  have hp' := hK p (List.mem_of_getElem? hp)
  rw [eq_empty_iff.2 fun y hy => (mem_diff.1 hy).2 (hp' y (mem_diff.1 hy).1)]

/-- Discharging every obligation below the threads `js`: the threads end without children. -/
theorem Obl.discharge_forest_threads (E : CoPset) (js : List ThreadId) (K : ThreadId → OblIds)
    (S : OblIds) (kids : OblId → OblIds) (hK : ∀ j, j ∈ js → K j ⊆ S)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ K j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k) :
    ([∗list] j ∈ js, (thKids j (K j) : IProp GF)) ⊢
      ([∗set] k ∈ S, oblKids k (kids k) ∗ Obl.assigned k 1) -∗
        |={E}=>m ([∗list] j ∈ js, thKids j ∅) ∗ [∗set] k ∈ S, Obl.discharged k := by
  let K' : Parent → OblIds := fun p => match p with
    | .thread j => K j
    | .obl _ => ∅
  have h := Obl.discharge_forest_all (GF := GF) (Expr := Expr) (State := State) E
    (js.map .thread) K' S kids
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact hK j hj)
    hclosed
    (fun x hx => (hcovered x hx).imp_left fun ⟨j, hj, hxj⟩ =>
      ⟨.thread j, List.mem_map_of_mem hj, hxj⟩)
  rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map] at h
  exact h

end ModelUpdates

/-! ## Physical steps in their usual shapes -/

section Steps

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- A step of thread `i` that grants nothing. -/
theorem mprog_step (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : IProp GF) (hmv : GrantsOnly (fun _ => False) mv) :
    (|={∅}=> ∃ B : OblIds, thCarriers i B ∗ Obl.fuels B 1 ∗
        ∃ R : OblIds, Wit.layers R ∗ (thCarriers i B ∗ Wit.creds R ={∅}=∗ P)) ⊢
      mprog n tc crashed mv i P := by
  iintro H
  iapply fupd_mprog
  imod H with ⟨%B, T, F, %R, W, H⟩
  imodintro
  iapply step_progress_ungranted n tc crashed mv i B R P hmv $$ T F W
  iintro T C
  iapply H
  iframe T C

/-- A step of thread `i` with the counts `c` of the assumptions it grants and the fairness
witnesses `Rf`. -/
theorem mprog_step_fair (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : IProp GF) :
    (|={∅}=> ∃ B : OblIds, thCarriers i B ∗ Obl.fuels B 1 ∗
        ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
          ⌜GrantsOnly (fun f => (c f).isSome) mv⌝ ∗ Wit.layers R ∗ Fair.counts c ∗
          Fair.witnesses Rf ∗
          (thCarriers i B ∗ Wit.creds R ∗
            Fair.counts (fun f => (c f).map (· + (mv f).grants)) ∗ Fair.outcomes mv Rf
            ={∅}=∗ P)) ⊢
      mprog n tc crashed mv i P := by
  iintro H
  iapply fupd_mprog
  imod H with ⟨%B, T, F, %R, %Rf, %c, %hc, W, C, Ws, H⟩
  imodintro
  iapply step_progress n tc crashed mv i B R Rf c P hc $$ T F W C Ws
  iintro T Cr C O
  iapply H
  iframe T Cr C O

/-- A step of a crashed thread `i` that grants nothing: it pays no fuel and its bill is
emptied. -/
theorem mprog_step_crashed (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    {i : ThreadId} (hcr : crashed i) (P : IProp GF) (hmv : GrantsOnly (fun _ => False) mv) :
    (|={∅}=> ∃ B : OblIds, thCarriers i B ∗
        ∃ R : OblIds, Wit.layers R ∗ (thCarriers i ∅ ∗ Wit.creds R ={∅}=∗ P)) ⊢
      mprog n tc crashed mv i P := by
  iintro H
  iapply fupd_mprog
  imod H with ⟨%B, T, %R, W, H⟩
  imodintro
  iapply step_progress_crashed_ungranted n tc crashed mv hcr B R P hmv $$ T W
  iintro T C
  iapply H
  iframe T C

/-- A step of a crashed thread `i` with counts and fairness witnesses. -/
theorem mprog_step_crashed_fair (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) {i : ThreadId} (hcr : crashed i) (P : IProp GF) :
    (|={∅}=> ∃ B : OblIds, thCarriers i B ∗
        ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
          ⌜GrantsOnly (fun f => (c f).isSome) mv⌝ ∗ Wit.layers R ∗ Fair.counts c ∗
          Fair.witnesses Rf ∗
          (thCarriers i ∅ ∗ Wit.creds R ∗
            Fair.counts (fun f => (c f).map (· + (mv f).grants)) ∗ Fair.outcomes mv Rf
            ={∅}=∗ P)) ⊢
      mprog n tc crashed mv i P := by
  iintro H
  iapply fupd_mprog
  imod H with ⟨%B, T, %R, %Rf, %c, %hc, W, C, Ws, H⟩
  imodintro
  iapply step_progress_crashed n tc crashed mv hcr B R Rf c P hc $$ T W C Ws
  iintro T Cr C O
  iapply H
  iframe T Cr C O

/-- A step that keeps the crash map, under a fancy update (`step_fork`). -/
theorem mphys_step (n₁ n₂ tc₁ tc₂ : Nat) (crashed : ThreadId → Prop) (P : IProp GF) (hn : n₁ ≤ n₂)
    (htc : tc₁ ≤ tc₂) (hcr : ∀ j, tc₁ ≤ j → ¬crashed j) :
    (|={∅}=> ([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅)
      ={∅}=∗ alc (|=[n₂]=>m P)) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed crashed P :=
  (fupd_mono (step_fork n₁ n₂ tc₁ tc₂ crashed P hn htc hcr)).trans
    (fupd_mphys n₁ n₂ tc₁ tc₂ crashed crashed P)

/-- A step that changes the crash map, under a fancy update (`step_physical`). -/
theorem mphys_step_crash (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P : IProp GF) (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr₁ : ∀ j, tc₁ ≤ j → ¬crashed₁ j) :
    (|={∅}=> ([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅)
      ={∅}=∗ alc (|=[n₂]=>m Th.nodes tc₂ (fun j => ¬crashed₁ j ∧ crashed₂ j) ∗
        (Th.nodes tc₂ (fun j => crashed₁ j ∧ ¬crashed₂ j) -∗ P))) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P :=
  (fupd_mono (step_physical n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P hn htc hcr₁)).trans
    (fupd_mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P)

/-! ### The nodes handed in and out -/

omit [ModelGS Idx GF] in
private theorem mem_range_of_getElem? {tc k j : Nat} (h : (List.range tc)[k]? = some j) :
    k = j ∧ j < tc := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨(List.getElem_range hk).symm, by simpa using hk⟩

/-- No thread `< tc` satisfies `φ`: there is no node to hand. -/
theorem Th.nodes_none (tc : Nat) {φ : ThreadId → Prop} (hφ : ∀ j, j < tc → ¬φ j) :
    ⊢@{IProp GF} Th.nodes tc φ :=
  BigSepL.bigSepL_intro fun _ j hj => by
    iintro - %h
    exact (hφ j (mem_range_of_getElem? hj).2 h).elim

/-- Only thread `i` may satisfy `φ`: the nodes are the node of `i`. -/
theorem Th.nodes_single (tc : Nat) {φ : ThreadId → Prop} {i : ThreadId}
    (hφ : ∀ j, j < tc → φ j → j = i) :
    thActive i ∗ thKids i ∅ ⊢@{IProp GF} Th.nodes tc φ := by
  by_cases hi : i < tc
  · refine Entails.trans ?_ (BigSepL.bigSepL_delete_cond
      (Φ := fun _ j => iprop(⌜φ j⌝ -∗ thActive j ∗ thKids j ∅)) (List.getElem?_range hi)).2
    refine sep_emp.2.trans (sep_mono (wand_intro sep_elim_left)
      (BigSepL.bigSepL_intro fun k j hj => ?_))
    obtain ⟨rfl, hk⟩ := mem_range_of_getElem? hj
    by_cases hki : k = i
    · simp only [hki, ite_true]
      exact .rfl
    · simp only [hki, ite_false]
      iintro - %h
      exact (hki (hφ k hk h)).elim
  · iintro -
    iapply Th.nodes_none tc fun j hj h => hi (hφ j hj h ▸ hj)

/-- Thread `i < tc` satisfies `φ`: its node is among the nodes. -/
theorem Th.nodes_elim {tc : Nat} {φ : ThreadId → Prop} {i : ThreadId} (hi : i < tc) (hφ : φ i) :
    Th.nodes tc φ ⊢@{IProp GF} thActive i ∗ thKids i ∅ := by
  refine (BigSepL.bigSepL_lookup (List.getElem?_range hi)).trans ?_
  iintro H
  iapply H
  ipureintro
  exact hφ

/-- The threads `< tc` that satisfy `φ` are those of the duplicate-free list `js`: the nodes are
the nodes of the threads of `js`. -/
theorem Th.nodes_list (tc : Nat) {φ : ThreadId → Prop} {js : List ThreadId} (hjs : js.Nodup)
    (hφ : ∀ j, j ∈ js ↔ j < tc ∧ φ j) :
    ([∗list] j ∈ js, (thActive j ∗ thKids j ∅ : IProp GF)) ⊣⊢ Th.nodes tc φ := by
  classical
  let f : ThreadId → Option ThreadId := fun j => if φ j then some j else none
  have hperm : ((List.range tc).filterMap f).Perm js := by
    refine (List.perm_ext_iff_of_nodup ?_ hjs).2 fun j => ?_
    · refine List.Pairwise.filterMap f (fun a a' hne b hb b' hb' => ?_) List.nodup_range
      simp only [f, Option.ite_none_right_eq_some, Option.some.injEq] at hb hb'
      rw [← hb.2, ← hb'.2]
      exact hne
    · simp only [List.mem_filterMap, List.mem_range, f, Option.ite_none_right_eq_some,
        Option.some.injEq, hφ]
      grind
  refine (BigSepL.bigSepL_perm hperm).symm.trans ?_
  rw [BigSepL.bigSepL_filterMap]
  constructor
  · refine BigSepL.bigSepL_mono_of_forall fun {_ j} => ?_
    by_cases h : φ j
    · simp only [f, h, ite_true, Option.elim]
      exact wand_intro sep_elim_left
    · simp only [f, h, ite_false, Option.elim]
      iintro - %h'
      exact h'.elim
  · refine BigSepL.bigSepL_mono_of_forall fun {_ j} => ?_
    by_cases h : φ j
    · simp only [f, h, ite_true, Option.elim]
      iintro H
      iapply H
      ipureintro
      trivial
    · simp only [f, h, ite_false, Option.elim]
      iintro -
      iempintro

/-- When the crash map does not change, no node goes in and none comes out. -/
theorem Th.nodes_unchanged (tc : Nat) {crashed₁ crashed₂ : ThreadId → Prop}
    (heq : crashed₂ = crashed₁) (P : IProp GF) :
    P ⊢ Th.nodes tc (fun j => ¬crashed₁ j ∧ crashed₂ j) ∗
      (Th.nodes tc (fun j => crashed₁ j ∧ ¬crashed₂ j) -∗ P) := by
  subst heq
  exact emp_sep.2.trans (sep_mono (Th.nodes_none tc fun _ _ h => h.1 h.2)
    (wand_intro sep_elim_left))

end Steps

end Lantana
