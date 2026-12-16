/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.ModelUpdate
public import Lantana.ProgramLogic.OblWitness

/-! # The model updates of the obligation forest

The model updates in the shapes a proof uses: the bill of a thread, the allocation of
obligations and fairness witnesses, the moves of obligations between parents, their discharge,
and the discharge of a whole forest (`Obl.discharge_forest`); and the nodes `Th.nodes` that the
physical steps hand in and out. All are derived from the statements of
`Lantana.ProgramLogic.OblForest` and the rules of the files it imports.
See `docs/model.md`, §6 and §7. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

/-! ## Model updates in their usual shapes -/

section ModelUpdates

variable {Expr State Event : Type} {Lv : Type _} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
  [TemporalGS_gen Expr State Event Lv G] [StateInterp_gen Expr State Event PROP]
  [TemporalInterp_gen Expr State Event PROP]

open BigSepS LawfulSet

/-! ### Bills -/

/-- The bill of a parent becomes its children. -/
theorem Par.bill_resync (E : CoPset) (p : Parent) (K B : OblIds) :
    Par.kids (PROP := PROP) p K ⊢ Par.bill p B -∗ |={E}=>m Par.kids p K ∗ Par.bill p K := by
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
    Par.bill (PROP := PROP) p B ⊢ Obl.discharged k -∗ |={E}=>m Par.bill p (B.erase k) := by
  cases p with
  | thread i => exact Th.carriers_erase_discharged E i B k
  | obl q =>
    iintro - -
    imodintro
    iempintro

/-! ### Allocation and moves -/

/-- A fairness witness of `f`, allocated by the holder of the count `e` of `f`: at `e`. -/
theorem Fair.wit_alloc_of_count (E : CoPset) (f : Idx) (e : Nat) :
    Fair.count (PROP := PROP) f e ⊢ |={E}=>m ∃ k, Fair.count f e ∗ Fair.wit k f e := by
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
    Fair.counts (PROP := PROP) c ⊢ |={E}=>m ∃ k, Fair.counts c ∗ Fair.wit k f e := by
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
    Fair.countsOn (PROP := PROP) S c ⊢ |={E}=>m ∃ k, Fair.countsOn S c ∗ Fair.wit k f (c f) := by
  classical
  unfold Fair.countsOn
  exact Fair.wit_alloc_of_counts E (ite_eq_left hf)

theorem Obl.alloc_assigned (E : CoPset) (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (PROP := PROP) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k (Qp.half 1) ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        (∀ (E : CoPset) (N : Namespace) (P R : PROP) c (_ : Stored (Obl.content k P R) c),
          P ={E}=∗ Obl.inv N k P R) := by
  iintro Hl C HB
  imod Obl.new E p K B ℓ μ $$ Hl C HB with ⟨%k, %hk, C, HB, Ck, A, F, W⟩
  icases (Obl.assigned_halves k).1 $$ A with ⟨A1, A2⟩
  imodintro
  iexists k
  iframe C HB Ck A1 F W
  isplitr
  · ipureintro
    exact hk
  iintro %E' %N %P %R %c %_ HP
  iapply Obl.inv_alloc_assigned E' N k P R $$ A2 HP

/-- Moving a set `X` of children of `p₁` below `p₂`, into the bill of `p₂`: one unit of fuel
each, each at its own layer. -/
theorem Obl.move_set (E : CoPset) (p₁ p₂ : Parent) (K₁ K₂ B₂ X : OblIds) (hX : X ⊆ K₁) :
    Par.kids (PROP := PROP) p₁ K₁ ⊢ Par.kids p₂ K₂ -∗ Par.bill p₂ B₂ -∗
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
    have hbig := bigSepS_insert (Φ := fun k => iprop(∃ ℓ : Layer, Par.below (PROP := PROP) p₂ ℓ ∗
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
    Par.kids (PROP := PROP) p₁ K₁ ⊢ thKids j K₂ -∗ thCarriers j B₂ -∗
      Obl.fuels X 1 -∗
      |={E}=>m ⌜X ## K₂⌝ ∗ Par.kids p₁ (K₁ \ X) ∗ thKids j (X ∪ K₂) ∗ thCarriers j (X ∪ B₂) := by
  unfold Obl.fuels
  iintro P1 P2 HB Fs
  iapply Obl.move_set E p₁ (.thread j) K₁ K₂ B₂ X hX $$ P1 P2 HB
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
    Wit.layer (PROP := PROP) q ℓq ⊢ Par.kids p₁ K₁ -∗ oblKids q K₂ -∗
      ([∗set] k ∈ X, ∃ ℓ : Layer, ⌜ℓq < ℓ⌝ ∗ Obl.fuel k ℓ 1) -∗
      |={E}=>m ⌜X ## K₂⌝ ∗ Par.kids p₁ (K₁ \ X) ∗ oblKids q (X ∪ K₂) := by
  iintro #W P1 P2 Fs
  imod Obl.move_set E p₁ (.obl q) K₁ K₂ ∅ X hX $$ P1 P2 [] [Fs] with ⟨%hdis, P1, P2, -⟩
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
    Par.kids (PROP := PROP) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗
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
    ⊢ |={E}=>m ∃ k : OblId, Obl.discharged (PROP := PROP) k ∗ Wit.layer k ℓ ∗
      (∀ (E : CoPset) (N : Namespace) (P R : PROP) c (_ : Stored (Obl.content k P R) c),
        R ={E}=∗ Obl.inv N k P R) := by
  imod Obl.new_discharged E ℓ with ⟨%k, #D, W⟩
  imodintro
  iexists k
  iframe D W
  iintro %E' %N %P %R %c %_ HR
  iapply Obl.inv_alloc_discharged E' N k P R $$ D HR

theorem Obl.check_witnesses (E : CoPset) (R : OblIds) :
    ([∗set] r ∈ R, ∃ ℓ : Layer, Wit.layer (PROP := PROP) r ℓ) ⊢
      |={E}=>m [∗set] r ∈ R, (Wit.cred r 0 ∨ Obl.discharged r) :=
  (bigSepS_mono_of_forall fun r => exists_elim fun ℓ => Obl.check_witness E r ℓ).trans
    (bigSepS_mupd _ E R)

/-! ### Discharge -/

/-- Discharging `k` after moving its children up to its parent `p` (for free), which leaves the
bill of `p`. -/
theorem Obl.discharge_lift_kids (E : CoPset) (p : Parent) (K B : OblIds) (k : OblId) (Kk : OblIds)
    (hk : k ∈ K) :
    Par.kids (PROP := PROP) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗ Obl.assigned k 1 -∗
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
theorem Obl.discharge_inv (E : CoPset) (N : Namespace) (k : OblId) (P R : PROP)
    {c : K} [Stored (Obl.content k P R) c] (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> ∀ q, Obl.assigned k q -∗
      (Obl.assigned k q ∗ Obl.assigned k (Qp.half 1) ∗ P) ∗
      (∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗
        Obl.assigned k 1 -∗ R -∗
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
  · iapply (Obl.variant_unfold k P R).2
    iright
    iframe D HR
  imodintro
  iframe Kp D

/-! ### Discharging a forest

A forest: the roots `ps` with their children `K p`, and a set `S` closed under the children
`kids k`, each obligation of `S` a child of a root or of an obligation of `S`. -/

omit [DecGS PROP K] in
private theorem Par.kids_erase_diff (p : Parent) (K : OblIds) (x : OblId) :
    Par.kids (PROP := PROP) p (K.erase x) ⊢ Par.kids p (K \ {x}) := by
  rw [OblIds.erase_eq_diff]

omit [DecGS PROP K] in
private theorem bigSepL_kids_diff_discharged (ps : List Parent) (K : Parent → OblIds) (x : OblId) :
    ([∗list] p ∈ ps, Par.kids (PROP := PROP) p (K p)) ⊢ Obl.discharged x -∗
      [∗list] p ∈ ps, Par.kids p (K p \ {x}) := by
  iintro H #D
  iapply BigSepL.bigSepL_impl $$ H
  imodintro
  iintro %_ %p %_ Hp
  iapply Par.kids_diff_discharged p (K p) x $$ Hp D

omit [DecGS PROP K] in
private theorem bigSepS_kids_diff_discharged (T : OblIds) (kids : OblId → OblIds) (x : OblId) :
    ([∗set] k ∈ T, (oblKids k (kids k) ∗ Obl.assigned k 1 : PROP)) ⊢ Obl.discharged x -∗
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
    ([∗list] p ∈ ps, Par.kids (PROP := PROP) p (K p)) ⊢ oblKids x ∅ -∗ Obl.assigned x 1 -∗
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
      ([∗list] p ∈ ps, Par.kids (PROP := PROP) p (K p)) ⊢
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
    have hleaf : (oblKids x (kids x) : PROP) ⊢ oblKids x ∅ := by rw [hxk]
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
    ([∗list] p ∈ ps, Par.kids (PROP := PROP) p (K p)) ⊢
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
    Par.kids (PROP := PROP) p K ⊢ ([∗set] k ∈ S, oblKids k (kids k) ∗ Obl.assigned k 1) -∗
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
    ([∗list] p ∈ ps, Par.kids (PROP := PROP) p (K p)) ⊢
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
    ([∗list] j ∈ js, (thKids j (K j) : PROP)) ⊢
      ([∗set] k ∈ S, oblKids k (kids k) ∗ Obl.assigned k 1) -∗
        |={E}=>m ([∗list] j ∈ js, thKids j ∅) ∗ [∗set] k ∈ S, Obl.discharged k := by
  let K' : Parent → OblIds := fun p => match p with
    | .thread j => K j
    | .obl _ => ∅
  have h := Obl.discharge_forest_all (PROP := PROP) (Expr := Expr) (State := State) E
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

/-! ## The nodes handed in and out -/

section Nodes

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type}
  [ModelGS_gen Idx G]

omit [ModelGS_gen Idx G] in
private theorem mem_range_of_getElem? {tc k j : Nat} (h : (List.range tc)[k]? = some j) :
    k = j ∧ j < tc := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨(List.getElem_range hk).symm, by simpa using hk⟩

/-- No thread `< tc` satisfies `φ`: there is no node to hand. -/
theorem Th.nodes_none (tc : Nat) {φ : ThreadId → Prop} (hφ : ∀ j, j < tc → ¬φ j) :
    ⊢@{PROP} Th.nodes tc φ :=
  BigSepL.bigSepL_intro fun _ j hj => by
    iintro - %h
    exact (hφ j (mem_range_of_getElem? hj).2 h).elim

/-- Only thread `i` may satisfy `φ`: the nodes are the node of `i`. -/
theorem Th.nodes_single (tc : Nat) {φ : ThreadId → Prop} {i : ThreadId}
    (hφ : ∀ j, j < tc → φ j → j = i) :
    thActive i ∗ thKids i ∅ ⊢@{PROP} Th.nodes tc φ := by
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
    Th.nodes tc φ ⊢@{PROP} thActive i ∗ thKids i ∅ := by
  refine (BigSepL.bigSepL_lookup (List.getElem?_range hi)).trans ?_
  iintro H
  iapply H
  ipureintro
  exact hφ

/-- The threads `< tc` that satisfy `φ` are those of the duplicate-free list `js`: the nodes are
the nodes of the threads of `js`. -/
theorem Th.nodes_list (tc : Nat) {φ : ThreadId → Prop} {js : List ThreadId} (hjs : js.Nodup)
    (hφ : ∀ j, j ∈ js ↔ j < tc ∧ φ j) :
    ([∗list] j ∈ js, (thActive j ∗ thKids j ∅ : PROP)) ⊣⊢ Th.nodes tc φ := by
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
    (heq : crashed₂ = crashed₁) (P : PROP) :
    P ⊢ Th.nodes tc (fun j => ¬crashed₁ j ∧ crashed₂ j) ∗
      (Th.nodes tc (fun j => crashed₁ j ∧ ¬crashed₂ j) -∗ P) := by
  subst heq
  exact emp_sep.2.trans (sep_mono (Th.nodes_none tc fun _ _ h => h.1 h.2)
    (wand_intro sep_elim_left))

end Nodes

end Lantana
