/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForest

/-! # The rules of the obligation predicates

The rules of the predicates of the obligation-forest interface that need no model update: the
fractions of an assignment and the invariant of an obligation, the parents of a new obligation,
and the algebra of fuel and witness credits, also over sets of obligations (`Obl.fuels`).
See `docs/model.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

/-! ## Obligation predicates and invariants -/

section Preds

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]

instance Obl.assigned_asFractional (k : OblId) (q : Qp) {ioΦ ioq} :
    AsFractional (Obl.assigned (PROP := PROP) k q) ioΦ (Obl.assigned k) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := Obl.assigned_fractional k

omit [DecGS PROP K] in
/-- The assignment of `k` splits in two halves. -/
theorem Obl.assigned_halves (k : OblId) :
    Obl.assigned (PROP := PROP) k 1 ⊣⊢ Obl.assigned k (Qp.half 1) ∗ Obl.assigned k (Qp.half 1) := by
  have h := (Obl.assigned_fractional (PROP := PROP) k).fractional (Qp.half 1) (Qp.half 1)
  rwa [Qp.half_add_half] at h

variable (E : CoPset) (N : Namespace) (k : OblId) (P R : PROP) {c : K}
  [Stored (Obl.content k P R) c]

theorem Obl.inv_acc_assigned (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> ∀ q, Obl.assigned k q -∗
      (Obl.assigned k q ∗ Obl.assigned k (Qp.half 1) ∗ P) ∗
      (Obl.variant k P R ={E \ ↑N, E}=∗ True) := by
  iintro I
  imod Obl.inv_acc E N k P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro %q A
  iframe Hclose
  icases (Obl.variant_unfold k P R).1 $$ V with (⟨A', HP⟩ | ⟨D, -⟩)
  · iframe
  · iexfalso
    iapply Obl.assigned_discharged_false k q $$ A D

theorem Obl.inv_acc_discharged (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> Obl.discharged k -∗
      R ∗ (Obl.variant k P R ={E \ ↑N, E}=∗ True) := by
  iintro I
  imod Obl.inv_acc E N k P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro #D
  iframe Hclose
  icases (Obl.variant_unfold k P R).1 $$ V with (⟨A, -⟩ | ⟨-, HR⟩)
  · iexfalso
    iapply Obl.assigned_discharged_false k _ $$ A D
  · iexact HR

theorem Obl.inv_acc_discharged_persistent [Persistent R] (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ Obl.discharged k ={E}=∗ R := by
  iintro #I #D
  imod Obl.inv_acc_discharged E N k P R hN $$ I with H
  icases H $$ D with ⟨#HR, Hclose⟩
  imod Hclose $$ [] with -
  · iapply (Obl.variant_unfold k P R).2
    iright
    iframe D HR
  imodintro
  iexact HR

end Preds

/-! ## Parents -/

section Parents

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type}
  [ModelGS_gen Idx G]

instance Par.below_persistent (p : Parent) (ℓ : Layer) :
    Persistent (Par.below (PROP := PROP) p ℓ) := by
  cases p <;> unfold Par.below <;> infer_instance

instance Par.le_persistent (p : Parent) (ℓ : Layer) : Persistent (Par.le (PROP := PROP) p ℓ) := by
  cases p <;> unfold Par.le <;> infer_instance

theorem Par.below_thread (i : ThreadId) (ℓ : Layer) : ⊢ Par.below (PROP := PROP) (.thread i) ℓ :=
  true_intro

theorem Par.below_obl (q : OblId) {ℓq ℓ : Layer} (h : ℓq < ℓ) :
    Wit.layer (PROP := PROP) q ℓq ⊢ Par.below (.obl q) ℓ := by
  simp only [Par.below]
  iintro W
  iexists ℓq
  iframe W
  ipureintro
  exact h

theorem Par.le_thread (i : ThreadId) (ℓ : Layer) : ⊢ Par.le (PROP := PROP) (.thread i) ℓ :=
  true_intro

theorem Par.le_obl (q : OblId) {ℓq ℓ : Layer} (h : ℓq ≤ ℓ) :
    Wit.layer (PROP := PROP) q ℓq ⊢ Par.le (.obl q) ℓ := by
  simp only [Par.le]
  iintro W
  iexists ℓq
  iframe W
  ipureintro
  exact h

theorem Par.below_le (p : Parent) (ℓ : Layer) : Par.below (PROP := PROP) p ℓ ⊢ Par.le p ℓ := by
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
    Par.kids (PROP := PROP) p K ⊢ Obl.discharged x -∗ Par.kids p (K \ {x}) := by
  iintro H #D
  icases Par.kids_discharged x p K $$ H D with %hx
  rw [LawfulSet.diff_subset_disj (LawfulSet.disjoint_singleton_right.2 hx)]
  iexact H

/-- A node with the same members. -/
theorem Par.kids_congr {p : Parent} {A B : OblIds} (h : ∀ k, k ∈ A ↔ k ∈ B) :
    Par.kids (PROP := PROP) p A ⊢ Par.kids p B := by
  rw [Std.ExtTreeSet.ext_mem h]

/-- A bill with the same members. -/
theorem Th.carriers_congr {j : ThreadId} {A B : OblIds} (h : ∀ k, k ∈ A ↔ k ∈ B) :
    Th.carriers (PROP := PROP) j A ⊢ Th.carriers j B := by
  rw [Std.ExtTreeSet.ext_mem h]

end Parents

/-! ## Fuel and credit algebra -/

section Fuel

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]

open BigSepS Ordinals Ordinal LawfulSet

private theorem bigSepS_bupd_of {Φ Ψ : OblId → PROP} {K : OblIds}
    (h : ∀ x, Φ x ⊢ |==> Ψ x) : ([∗set] x ∈ K, Φ x) ⊢ |==> [∗set] x ∈ K, Ψ x :=
  (bigSepS_mono_of_forall h).trans (bigSepS_bupd _ _)

/-! ### Fuel -/

variable {Idx : Type} [ModelGS_gen Idx G]

theorem Obl.fuel_layer_eq (k : OblId) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ = ℓ₂) :
    Obl.fuel (PROP := PROP) k ℓ₁ μ ⊣⊢ Obl.fuel k ℓ₂ μ :=
  h ▸ .rfl

theorem Obl.fuel_mono (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ ≤ Measure.rep ℓ μ₂) :
    Obl.fuel (PROP := PROP) k ℓ μ₂ ⊢ |==> Obl.fuel k ℓ μ₁ :=
  Obl.fuel_layer_measure_mono k Ordinal.le_rfl h

theorem Obl.fuel_mono_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ ≤ Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel (PROP := PROP) k ℓ μ₂) ⊢ |==> [∗set] k ∈ K, Obl.fuel k ℓ μ₁ :=
  bigSepS_bupd_of fun k => Obl.fuel_mono k ℓ h

theorem Obl.fuel_layer_mono (k : OblId) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ ≤ ℓ₂) :
    Obl.fuel (PROP := PROP) k ℓ₂ μ ⊢ |==> Obl.fuel k ℓ₁ μ :=
  Obl.fuel_layer_measure_mono k h (Measure.rep_layer_le h μ)

theorem Obl.fuel_layer_mono_set (K : OblIds) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ ≤ ℓ₂) :
    ([∗set] k ∈ K, Obl.fuel (PROP := PROP) k ℓ₂ μ) ⊢ |==> [∗set] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepS_bupd_of fun k => Obl.fuel_layer_mono k μ h

theorem Obl.fuel_mono_split (k : OblId) (ℓ : Layer) {μ₁ μ₂ μ₃ : Measure}
    (h : Measure.rep ℓ μ₁ +ₕ Measure.rep ℓ μ₂ ≤ Measure.rep ℓ μ₃) :
    Obl.fuel (PROP := PROP) k ℓ μ₃ ⊢ |==> (Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ μ₂) :=
  (Obl.fuel_mono k ℓ (μ₁ := μ₁ + μ₂) (by rw [Measure.rep_add]; exact h)).trans
    (BIUpdate.mono (Obl.fuel_add k ℓ μ₁ μ₂).1)

theorem Obl.fuel_lt (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    Obl.fuel (PROP := PROP) k ℓ μ₂ ⊢ |==> (Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_mono_split k ℓ (by rw [Measure.rep_ofNat]; exact nadd_one_le_of_lt h)

theorem Obl.fuel_embed (k : OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuel (PROP := PROP) k ℓ ⟪hwf, a₂⟫ ⊢ |==> (Obl.fuel k ℓ ⟪hwf, a₁⟫ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_lt k ℓ (Measure.rep_embed_lt ℓ hwf h)

theorem Obl.fuel_large (k : OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) : Obl.fuel (PROP := PROP) k ℓ ℵ ⊢ |==> (Obl.fuel k ℓ ⟪hwf, a⟫ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_lt k ℓ (Measure.rep_large_lt ℓ hwf a)

theorem Obl.fuel_add_set (K : OblIds) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    ([∗set] k ∈ K, Obl.fuel (PROP := PROP) k ℓ (μ₁ + μ₂)) ⊣⊢
      ([∗set] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗set] k ∈ K, Obl.fuel k ℓ μ₂ :=
  (bigSepS_eqv fun _ => Obl.fuel_add _ ℓ μ₁ μ₂).trans bigSepS_sep

theorem Obl.fuel_mul (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    Obl.fuel (PROP := PROP) k ℓ (s * μ₂) ⊢ |==> (Obl.fuel k ℓ (s * μ₁) ∗ Obl.fuel k ℓ s) :=
  Obl.fuel_mono_split k ℓ (by
    rw [Measure.rep_mul, Measure.rep_mul, nadd_comm, ← jmul_succ]
    exact jmul_le_jmul Ordinal.le_rfl (succ_le_of_lt h))

theorem Obl.fuel_mul_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel (PROP := PROP) k ℓ (s * μ₂)) ⊢
      |==> (([∗set] k ∈ K, Obl.fuel k ℓ (s * μ₁)) ∗ [∗set] k ∈ K, Obl.fuel k ℓ s) :=
  (bigSepS_bupd_of fun k => Obl.fuel_mul k ℓ s h).trans (BIUpdate.mono bigSepS_sep.1)

theorem Obl.fuel_pow (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) (hs : 0 < Measure.rep ℓ s) :
    Obl.fuel (PROP := PROP) k ℓ (s ^ μ₂) ⊢ |==> Obl.fuel k ℓ (s ^ μ₁ * s) :=
  Obl.fuel_mono k ℓ (by
    rw [Measure.rep_mul, Measure.rep_pow, Measure.rep_pow, ← jpow_succ hs]
    exact jpow_le_jpow Ordinal.le_rfl (succ_le_of_lt h))

theorem Obl.fuel_extend_set (K : OblIds) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    ([∗set] k ∈ K, Obl.fuel (PROP := PROP) k ℓ₂ 1) ⊢ |==> [∗set] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepS_bupd_of fun k => Obl.fuel_extend k h μ

theorem Obl.fuel_add_nat (k : OblId) (ℓ : Layer) {m₁ m₂ n : Nat} (h : n = m₁ + m₂) :
    Obl.fuel (PROP := PROP) k ℓ (n : Measure) ⊣⊢
      Obl.fuel k ℓ (m₁ : Measure) ∗ Obl.fuel k ℓ (m₂ : Measure) := by
  subst h
  refine (Obl.fuel_eq_of_rep k ℓ ?_).trans (Obl.fuel_add k ℓ _ _)
  rw [Measure.rep_add]
  exact Measure.rep_nat_add ℓ m₁ m₂

/-! ### Witness credits -/

theorem Wit.cred_mono_split (k : OblId) {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    Wit.cred (PROP := PROP) k a₂ ⊢ |==> (Wit.cred k a₀ ∗ Wit.cred k a₁) :=
  (Wit.cred_mono k h).trans (BIUpdate.mono (Wit.cred_split k a₀ a₁).1)

theorem Wit.cred_lt (k : OblId) {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    Wit.cred (PROP := PROP) k a₁ ⊢ |==> (Wit.cred k a₀ ∗ Wit.cred k 1) :=
  Wit.cred_mono_split k (nadd_one_le_of_lt h)

/-! ### Fuels of sets of obligations -/

theorem Obl.fuels_add_measure (K : OblIds) (m₁ m₂ : Measure) :
    Obl.fuels (PROP := PROP) K (m₁ + m₂) ⊢ Obl.fuels K m₁ ∗ Obl.fuels K m₂ :=
  (bigSepS_mono_of_forall fun k => exists_elim fun ℓ =>
    (Obl.fuel_add k ℓ m₁ m₂).1.trans (sep_mono (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ)
      (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ))).trans
    bigSepS_sep.1

theorem Obl.fuels_add (n m : Nat) (K : OblIds) :
    Obl.fuels (PROP := PROP) K ((n + m : Nat) : Measure) ⊢
      Obl.fuels K (n : Measure) ∗ Obl.fuels K (m : Measure) :=
  (bigSepS_mono_of_forall fun k => exists_elim fun ℓ =>
    (Obl.fuel_add_nat k ℓ rfl).1.trans (sep_mono (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ)
      (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ))).trans
    bigSepS_sep.1

theorem Obl.fuels_add_nat (m₁ m₂ n : Nat) (K : OblIds) (h : n = m₁ + m₂) :
    Obl.fuels (PROP := PROP) K (n : Measure) ⊢
      Obl.fuels K (m₁ : Measure) ∗ Obl.fuels K (m₂ : Measure) :=
  h ▸ Obl.fuels_add m₁ m₂ K

theorem Obl.fuels_init (K : OblIds) (m : Measure) (ℓ : Layer) :
    ([∗set] k ∈ K, Obl.fuel (PROP := PROP) k ℓ m) ⊢ Obl.fuels K m :=
  bigSepS_mono_of_forall fun k => exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ m) ℓ

theorem Obl.fuels_insert (K : OblIds) (k : OblId) (ℓ : Layer) (n : Measure) :
    Obl.fuel (PROP := PROP) k ℓ n ⊢ Obl.fuels K n -∗ Obl.fuels (K.insert k) n := by
  unfold Obl.fuels
  refine wand_intro ?_
  rw [insert_eq_singleton_union_extTreeSet]
  refine (sep_mono_left ?_).trans OblIds.bigSepS_union_2
  exact (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ n) ℓ).trans
    (bigSepS_singleton (Φ := fun k => iprop(∃ ℓ, Obl.fuel k ℓ n))).2

theorem Obl.fuels_union (K₁ K₂ : OblIds) (n : Measure) :
    Obl.fuels (PROP := PROP) K₁ n ⊢ Obl.fuels K₂ n -∗ Obl.fuels (K₁ ∪ K₂) n :=
  wand_intro OblIds.bigSepS_union_2

/-- The fuel of a bill with one more obligation, from the fuel of its singleton. -/
theorem Obl.fuels_singleton_insert (k : OblId) (S : OblIds) (n : Measure) :
    Obl.fuels (PROP := PROP) {k} n ⊢ Obl.fuels S n -∗ Obl.fuels (S.insert k) n := by
  rw [insert_eq_singleton_union_extTreeSet]
  exact Obl.fuels_union {k} S n

theorem Obl.fuels_erase (k : OblId) (K : OblIds) (n : Measure) :
    Obl.fuels (PROP := PROP) K n ⊢ Obl.fuels (K.erase k) n :=
  bigSepS_subseteq fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem Obl.fuels_diff (K₂ K₁ : OblIds) (n : Measure) :
    Obl.fuels (PROP := PROP) K₁ n ⊢ Obl.fuels (K₁ \ K₂) n :=
  bigSepS_subseteq diff_subset_left

/-- The fuel of a set of obligations gives that of a subset. -/
theorem Obl.fuels_subset {A B : OblIds} (n : Measure) (h : B ⊆ A) :
    Obl.fuels (PROP := PROP) A n ⊢ Obl.fuels B n := by
  unfold Obl.fuels
  exact BigSepS.bigSepS_subseteq h

/-- A thread without children pays nothing. -/
theorem Obl.fuels_empty (n : Measure) : ⊢ Obl.fuels (PROP := PROP) ∅ n := by
  unfold Obl.fuels
  iapply BigSepS.bigSepS_empty.mpr
  iempintro

/-- Fuel `μ` of `k`, at any layer, is the fuels of `{k}` at `μ`. -/
theorem Obl.fuels_singleton (k : OblId) (ℓ : Layer) (μ : Measure) :
    Obl.fuel (PROP := PROP) k ℓ μ ⊢ Obl.fuels {k} μ := by
  iintro H
  iapply Obl.fuels_insert ∅ k ℓ μ $$ H
  iapply Obl.fuels_empty

/-- A step down the embedded order pays one unit of each obligation, at any layers. -/
theorem Obl.fuels_embed (K : OblIds) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuels (PROP := PROP) K ⟪hwf, a₂⟫ ⊢ |==> (Obl.fuels K ⟪hwf, a₁⟫ ∗ Obl.fuels K 1) := by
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
    Obl.fuels (PROP := PROP) K ℵ ⊢ |==> (Obl.fuels K ⟪hwf, a⟫ ∗ Obl.fuels K 1) := by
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

end Lantana
