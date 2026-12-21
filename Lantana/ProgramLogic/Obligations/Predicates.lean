/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Obligations.Forest

/-! # The rules of the obligation predicates

The rules of the predicates of the interface of obligations that need no model update: the
fractions of an assignment and the openings of the invariant of an obligation, under any bound
that contains the rank of its content, at an interpretation that reads native labels; the parents
of a new obligation; and the algebra of fuel and witness credits, also over sets of obligations
(`Obl.fuels`). See `docs/model.md`, §7.

## Main statements
`Obl.assigned_halves`, `Obl.inv_acc_assigned`, `Obl.inv_acc_discharged`, `Par.below_obl`,
`Obl.fuel_lt`, `Obl.fuels_add`, `Wit.cred_lt` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Ordinals (Ordinal)
open scoped Lantana.Measure Ordinals.Ordinal

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B]

/-! ## Obligation predicates and invariants -/

section Preds

/-- `Obl.assigned k q` is the fraction `q` of the assignment of `k`. -/
instance Obl.assigned_asFractional (k : OblId) (q : Qp) {ioΦ ioq} :
    AsFractional (Obl.assigned k q : iProp B GF) ioΦ (Obl.assigned k) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := Obl.assigned_fractional k

theorem Obl.assigned_halves (k : OblId) :
    Obl.assigned k 1 ⊣⊢@{iProp B GF} Obl.assigned k (Qp.half 1) ∗ Obl.assigned k (Qp.half 1) := by
  have h := (Obl.assigned_fractional (B := B) (GF := GF) k).fractional (Qp.half 1) (Qp.half 1)
  rwa [Qp.half_add_half] at h

open Lantana.Model in
/-- The variant of `k` is the existence of `k` with the content of an invariant over `k`. -/
theorem Obl.variant_iff_content (k : OblId) (P R : iProp B GF) :
    Obl.variant k P R ⊣⊢ OSat.elem k ∗ Obl.content k P R := by
  unfold Obl.variant
  rw [Obl.assigned_unfold, Obl.discharged_unfold]
  refine ⟨?_, OPreds.oblVariant_of_variant k P R⟩
  unfold OPreds.oblAssigned OPreds.oblDischarged
  iintro (⟨⟨#He, Ha⟩, HP⟩ | ⟨⟨#He, #Hd⟩, HR⟩)
  · iframe He
    iapply (OSat.variant_unfold k _ P R).2
    ileft
    iframe Ha HP
  · iframe He
    iapply (OSat.variant_unfold k _ P R).2
    iright
    iframe Hd HR

variable {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U]
  {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF} [ReadsNative D] {β : Bound Ordinal.{2}}

variable (E N : NSet Name) (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}}
  [HasRank (Obl.content k P R) r] [RankIn r β]

/-- Opening the invariant with a fraction of the assignment pins the assigned branch. -/
theorem Obl.inv_acc_assigned (hN : N ⊆ E) :
    Obl.inv N k P R ⊢ fupd β (dec D) E (E \ N) iprop(∀ q, Obl.assigned k q -∗
      (Obl.assigned k q ∗ Obl.assigned k (Qp.half 1) ∗ P) ∗
      (Obl.variant k P R -∗ fupd β (dec D) (E \ N) E emp)) := by
  iintro I
  imod Obl.inv_acc E N k P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro %q A
  iframe Hclose
  icases (Obl.variant_unfold k P R).1 $$ V with (⟨A', HP⟩ | ⟨D, -⟩)
  · iframe
  · iexfalso
    iapply Obl.assigned_discharged_false k q $$ A D

/-- Opening the invariant with the discharge of `k` yields `R`. -/
theorem Obl.inv_acc_discharged (hN : N ⊆ E) :
    Obl.inv N k P R ⊢ fupd β (dec D) E (E \ N) iprop(Obl.discharged k -∗
      R ∗ (Obl.variant k P R -∗ fupd β (dec D) (E \ N) E emp)) := by
  iintro I
  imod Obl.inv_acc E N k P R hN $$ I with ⟨V, Hclose⟩
  imodintro
  iintro #D
  iframe Hclose
  icases (Obl.variant_unfold k P R).1 $$ V with (⟨A, -⟩ | ⟨-, HR⟩)
  · iexfalso
    iapply Obl.assigned_discharged_false k _ $$ A D
  · iexact HR

/-- A persistent `R` is read out of the invariant once `k` is discharged. -/
theorem Obl.inv_acc_discharged_persistent [Persistent R] (hN : N ⊆ E) :
    Obl.inv N k P R ⊢ Obl.discharged k -∗ fupd β (dec D) E E R := by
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

/-- That a unit at layer `ℓ` may hang below `p` is persistent: it is `True` or the layer of a
witness. -/
instance Par.below_persistent (p : Parent) (ℓ : Layer) :
    Persistent (Par.below p ℓ : iProp B GF) := by
  cases p <;> unfold Par.below <;> infer_instance

/-- That an obligation at layer `ℓ` may be created below `p` is persistent, as `Par.below`. -/
instance Par.le_persistent (p : Parent) (ℓ : Layer) : Persistent (Par.le p ℓ : iProp B GF) := by
  cases p <;> unfold Par.le <;> infer_instance

theorem Par.below_thread (i : ThreadId) (ℓ : Layer) : ⊢@{iProp B GF} Par.below (.thread i) ℓ :=
  true_intro

theorem Par.below_obl (q : OblId) {ℓq ℓ : Layer} (h : ℓq < ℓ) :
    Wit.layer q ℓq ⊢@{iProp B GF} Par.below (.obl q) ℓ := by
  simp only [Par.below]
  iintro W
  iexists ℓq
  iframe W
  ipureintro
  exact h

theorem Par.le_thread (i : ThreadId) (ℓ : Layer) : ⊢@{iProp B GF} Par.le (.thread i) ℓ :=
  true_intro

theorem Par.le_obl (q : OblId) {ℓq ℓ : Layer} (h : ℓq ≤ ℓ) :
    Wit.layer q ℓq ⊢@{iProp B GF} Par.le (.obl q) ℓ := by
  simp only [Par.le]
  iintro W
  iexists ℓq
  iframe W
  ipureintro
  exact h

theorem Par.below_le (p : Parent) (ℓ : Layer) : Par.below p ℓ ⊢@{iProp B GF} Par.le p ℓ := by
  cases p with
  | thread i => exact .rfl
  | obl q =>
    simp only [Par.below, Par.le]
    iintro ⟨%ℓq, %h, W⟩
    iexists ℓq
    iframe W
    ipureintro
    exact Ordinals.Ordinal.le_of_lt h

theorem Par.kids_diff_discharged (p : Parent) (K : OblIds) (x : OblId) :
    Par.kids p K ⊢@{iProp B GF} Obl.discharged x -∗ Par.kids p (K \ {x}) := by
  iintro H #D
  icases Par.kids_discharged x p K $$ H D with %hx
  rw [LawfulSet.diff_subset_disj (LawfulSet.disjoint_singleton_right.2 hx)]
  iexact H

theorem Par.kids_congr {p : Parent} {K K' : OblIds} (h : ∀ k, k ∈ K ↔ k ∈ K') :
    Par.kids p K ⊢@{iProp B GF} Par.kids p K' := by
  rw [Std.ExtTreeSet.ext_mem h]

theorem Th.carriers_congr {j : ThreadId} {D D' : OblIds} (h : ∀ k, k ∈ D ↔ k ∈ D') :
    Th.carriers j D ⊢@{iProp B GF} Th.carriers j D' := by
  rw [Std.ExtTreeSet.ext_mem h]

end Parents

/-! ## Fuel and credit algebra -/

section Fuel

open BigSepS Ordinals Ordinal LawfulSet

private theorem bigSepS_bupd_of {Φ Ψ : OblId → iProp B GF} {K : OblIds}
    (h : ∀ x, Φ x ⊢ |==> Ψ x) : ([∗set] x ∈ K, Φ x) ⊢ |==> [∗set] x ∈ K, Ψ x :=
  (bigSepS_mono_of_forall h).trans (bigSepS_bupd _ _)

/-! ### Fuel -/

theorem Obl.fuel_layer_eq (k : OblId) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ = ℓ₂) :
    Obl.fuel k ℓ₁ μ ⊣⊢@{iProp B GF} Obl.fuel k ℓ₂ μ :=
  h ▸ .rfl

theorem Obl.fuel_mono (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ ≤ Measure.rep ℓ μ₂) :
    Obl.fuel k ℓ μ₂ ⊢@{iProp B GF} |==> Obl.fuel k ℓ μ₁ :=
  Obl.fuel_layer_measure_mono k Ordinal.le_rfl h

theorem Obl.fuel_mono_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ ≤ Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel k ℓ μ₂) ⊢@{iProp B GF} |==> [∗set] k ∈ K, Obl.fuel k ℓ μ₁ :=
  bigSepS_bupd_of fun k => Obl.fuel_mono k ℓ h

theorem Obl.fuel_layer_mono (k : OblId) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ ≤ ℓ₂) :
    Obl.fuel k ℓ₂ μ ⊢@{iProp B GF} |==> Obl.fuel k ℓ₁ μ :=
  Obl.fuel_layer_measure_mono k h (Measure.rep_layer_le h μ)

theorem Obl.fuel_layer_mono_set (K : OblIds) {ℓ₁ ℓ₂ : Layer} (μ : Measure) (h : ℓ₁ ≤ ℓ₂) :
    ([∗set] k ∈ K, Obl.fuel k ℓ₂ μ) ⊢@{iProp B GF} |==> [∗set] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepS_bupd_of fun k => Obl.fuel_layer_mono k μ h

theorem Obl.fuel_mono_split (k : OblId) (ℓ : Layer) {μ₁ μ₂ μ₃ : Measure}
    (h : Measure.rep ℓ μ₁ +ₕ Measure.rep ℓ μ₂ ≤ Measure.rep ℓ μ₃) :
    Obl.fuel k ℓ μ₃ ⊢@{iProp B GF} |==> (Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ μ₂) :=
  (Obl.fuel_mono k ℓ (μ₁ := μ₁ + μ₂) (by rw [Measure.rep_add]; exact h)).trans
    (BIUpdate.mono (Obl.fuel_add k ℓ μ₁ μ₂).1)

theorem Obl.fuel_lt (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    Obl.fuel k ℓ μ₂ ⊢@{iProp B GF} |==> (Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_mono_split k ℓ (by rw [Measure.rep_ofNat]; exact nadd_one_le_of_lt h)

theorem Obl.fuel_embed (k : OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuel k ℓ ⟪hwf, a₂⟫ ⊢@{iProp B GF} |==> (Obl.fuel k ℓ ⟪hwf, a₁⟫ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_lt k ℓ (Measure.rep_embed_lt ℓ hwf h)

theorem Obl.fuel_large (k : OblId) (ℓ : Layer) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) : Obl.fuel k ℓ ℵ ⊢@{iProp B GF} |==> (Obl.fuel k ℓ ⟪hwf, a⟫ ∗ Obl.fuel k ℓ 1) :=
  Obl.fuel_lt k ℓ (Measure.rep_embed_lt_rep_large ℓ hwf a)

theorem Obl.fuel_add_set (K : OblIds) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    ([∗set] k ∈ K, Obl.fuel k ℓ (μ₁ + μ₂)) ⊣⊢@{iProp B GF}
      ([∗set] k ∈ K, Obl.fuel k ℓ μ₁) ∗ [∗set] k ∈ K, Obl.fuel k ℓ μ₂ :=
  (bigSepS_eqv fun _ => Obl.fuel_add _ ℓ μ₁ μ₂).trans bigSepS_sep

theorem Obl.fuel_mul (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    Obl.fuel k ℓ (s * μ₂) ⊢@{iProp B GF} |==> (Obl.fuel k ℓ (s * μ₁) ∗ Obl.fuel k ℓ s) :=
  Obl.fuel_mono_split k ℓ (by
    rw [Measure.rep_mul, Measure.rep_mul, nadd_comm, ← jmul_succ]
    exact jmul_le_jmul Ordinal.le_rfl (succ_le_of_lt h))

theorem Obl.fuel_mul_set (K : OblIds) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) :
    ([∗set] k ∈ K, Obl.fuel k ℓ (s * μ₂)) ⊢@{iProp B GF}
      |==> (([∗set] k ∈ K, Obl.fuel k ℓ (s * μ₁)) ∗ [∗set] k ∈ K, Obl.fuel k ℓ s) :=
  (bigSepS_bupd_of fun k => Obl.fuel_mul k ℓ s h).trans (BIUpdate.mono bigSepS_sep.1)

theorem Obl.fuel_pow (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure} (s : Measure)
    (h : Measure.rep ℓ μ₁ < Measure.rep ℓ μ₂) (hs : 0 < Measure.rep ℓ s) :
    Obl.fuel k ℓ (s ^ μ₂) ⊢@{iProp B GF} |==> Obl.fuel k ℓ (s ^ μ₁ * s) :=
  Obl.fuel_mono k ℓ (by
    rw [Measure.rep_mul, Measure.rep_pow, Measure.rep_pow, ← jpow_succ hs]
    exact jpow_le_jpow Ordinal.le_rfl (succ_le_of_lt h))

theorem Obl.fuel_extend_set (K : OblIds) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    ([∗set] k ∈ K, Obl.fuel k ℓ₂ 1) ⊢@{iProp B GF} |==> [∗set] k ∈ K, Obl.fuel k ℓ₁ μ :=
  bigSepS_bupd_of fun k => Obl.fuel_extend k h μ

theorem Obl.fuel_add_nat (k : OblId) (ℓ : Layer) {m₁ m₂ n : Nat} (h : n = m₁ + m₂) :
    Obl.fuel k ℓ (n : Measure) ⊣⊢@{iProp B GF}
      Obl.fuel k ℓ (m₁ : Measure) ∗ Obl.fuel k ℓ (m₂ : Measure) := by
  subst h
  refine (Obl.fuel_eq_of_rep k ℓ ?_).trans (Obl.fuel_add k ℓ _ _)
  rw [Measure.rep_add]
  exact Measure.rep_nat_add ℓ m₁ m₂

/-! ### Witness credits -/

theorem Wit.cred_mono_split (k : OblId) {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    Wit.cred k a₂ ⊢@{iProp B GF} |==> (Wit.cred k a₀ ∗ Wit.cred k a₁) :=
  (Wit.cred_mono k h).trans (BIUpdate.mono (Wit.cred_split k a₀ a₁).1)

theorem Wit.cred_lt (k : OblId) {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    Wit.cred k a₁ ⊢@{iProp B GF} |==> (Wit.cred k a₀ ∗ Wit.cred k 1) :=
  Wit.cred_mono_split k (nadd_one_le_of_lt h)

/-! ### Fuels of sets of obligations -/

theorem Obl.fuels_add (n m : Nat) (K : OblIds) :
    Obl.fuels K ((n + m : Nat) : Measure) ⊢@{iProp B GF}
      Obl.fuels K (n : Measure) ∗ Obl.fuels K (m : Measure) :=
  (bigSepS_mono_of_forall fun k => exists_elim fun ℓ =>
    (Obl.fuel_add_nat k ℓ rfl).1.trans (sep_mono (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ)
      (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ _) ℓ))).trans
    bigSepS_sep.1

theorem Obl.fuels_add_nat (K : OblIds) {m₁ m₂ n : Nat} (h : n = m₁ + m₂) :
    Obl.fuels K (n : Measure) ⊢@{iProp B GF}
      Obl.fuels K (m₁ : Measure) ∗ Obl.fuels K (m₂ : Measure) :=
  h ▸ Obl.fuels_add m₁ m₂ K

theorem Obl.fuels_init (K : OblIds) (m : Measure) (ℓ : Layer) :
    ([∗set] k ∈ K, Obl.fuel k ℓ m) ⊢@{iProp B GF} Obl.fuels K m :=
  bigSepS_mono_of_forall fun k => exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ m) ℓ

theorem Obl.fuels_insert (K : OblIds) (k : OblId) (ℓ : Layer) (n : Measure) :
    Obl.fuel k ℓ n ⊢@{iProp B GF} Obl.fuels K n -∗ Obl.fuels (K.insert k) n := by
  unfold Obl.fuels
  refine wand_intro ?_
  rw [insert_eq_singleton_union_extTreeSet]
  refine (sep_mono_left ?_).trans OblIds.bigSepS_union_2
  exact (exists_intro (Ψ := fun ℓ => Obl.fuel k ℓ n) ℓ).trans
    (bigSepS_singleton (Φ := fun k => iprop(∃ ℓ, Obl.fuel k ℓ n))).2

theorem Obl.fuels_union (K₁ K₂ : OblIds) (n : Measure) :
    Obl.fuels K₁ n ⊢@{iProp B GF} Obl.fuels K₂ n -∗ Obl.fuels (K₁ ∪ K₂) n :=
  wand_intro OblIds.bigSepS_union_2

theorem Obl.fuels_singleton_insert (k : OblId) (S : OblIds) (n : Measure) :
    Obl.fuels {k} n ⊢@{iProp B GF} Obl.fuels S n -∗ Obl.fuels (S.insert k) n := by
  rw [insert_eq_singleton_union_extTreeSet]
  exact Obl.fuels_union {k} S n

theorem Obl.fuels_erase (k : OblId) (K : OblIds) (n : Measure) :
    Obl.fuels K n ⊢@{iProp B GF} Obl.fuels (K.erase k) n :=
  bigSepS_subseteq fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem Obl.fuels_diff (K₂ K₁ : OblIds) (n : Measure) :
    Obl.fuels K₁ n ⊢@{iProp B GF} Obl.fuels (K₁ \ K₂) n :=
  bigSepS_subseteq diff_subset_left

theorem Obl.fuels_subset {K K' : OblIds} (n : Measure) (h : K' ⊆ K) :
    Obl.fuels K n ⊢@{iProp B GF} Obl.fuels K' n := by
  unfold Obl.fuels
  exact BigSepS.bigSepS_subseteq h

theorem Obl.fuels_empty (n : Measure) : ⊢@{iProp B GF} Obl.fuels ∅ n := by
  unfold Obl.fuels
  iapply BigSepS.bigSepS_empty.mpr
  iempintro

theorem Obl.fuels_singleton (k : OblId) (ℓ : Layer) (μ : Measure) :
    Obl.fuel k ℓ μ ⊢@{iProp B GF} Obl.fuels {k} μ := by
  iintro H
  iapply Obl.fuels_insert ∅ k ℓ μ $$ H
  iapply Obl.fuels_empty

/-- The package of the one obligation `k` at the layer `ℓ` and the measure `μ` releases `k`'s fuel
of `μ`. -/
theorem Obl.fuels_singleton_of_package (k : OblId) (ℓ : Layer) (μ : Measure) :
    bigSepM (M := OblMap) (fun k' (lm : Layer × Measure) => (Obl.fuel k' lm.1 lm.2 : iProp B GF))
        ((∅ : OblMap (Layer × Measure)).insert k (ℓ, μ)) ⊢ Obl.fuels {k} μ := by
  rw [OblMap.insert_eq]
  refine (BigSepM.bigSepM_insert (get?_empty k)).1.trans ?_
  iintro ⟨H, -⟩
  iapply Obl.fuels_singleton k ℓ μ $$ H

theorem Obl.fuels_embed (K : OblIds) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuels K ⟪hwf, a₂⟫ ⊢@{iProp B GF} |==> (Obl.fuels K ⟪hwf, a₁⟫ ∗ Obl.fuels K 1) := by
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

theorem Obl.fuels_large (K : OblIds) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) :
    Obl.fuels K ℵ ⊢@{iProp B GF} |==> (Obl.fuels K ⟪hwf, a⟫ ∗ Obl.fuels K 1) := by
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
