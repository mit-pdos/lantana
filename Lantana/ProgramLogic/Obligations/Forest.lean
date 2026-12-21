/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Rounds
public import Lantana.ProgramLogic.ModelUpdate.Laws

/-! # The rules of the obligation forest

The rules of the predicates of the interface of obligations
(`Lantana/ProgramLogic/Obligations/Defs.lean`), proved from the model's through the equations of
that file: the logical rules; the allocation and the opening of an invariant over an obligation,
under any bound that contains the rank of its content, at an interpretation that reads native
labels; the witness induction and the fairness witnesses; the operations of the forest, each a
model update at every position (`…_mupdBase`, for where only the state interpretation is at hand)
and a masked model update; the rounds of a step (`step_progress`, `step_physical`); and what
adequacy reads of the model through the interface. See `docs/model.md`, §7.

## Main statements
`Obl.inv_alloc_assigned`, `Obl.inv_acc`, `Wit.fuels_decr`, `Obl.new`, `Obl.move`,
`Obl.discharge_leaf`, `step_progress`, `step_progress_crashed`, `step_physical`,
`mupd_modelInterp_run` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana.Model (mupdBase mprog mphys)
open Ordinals (Ordinal)
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B]

/-! ## Logical rules -/

theorem Obl.assigned_discharged_false (k : OblId) (q : Qp) :
    Obl.assigned k q ⊢@{iProp B GF} Obl.discharged k -∗ False := by
  rw [Obl.assigned_unfold, Obl.discharged_unfold]
  exact Model.OPreds.oblAssigned_discharged_false k q

theorem Obl.kids_discharged_false (k : OblId) (K : OblIds) :
    oblKids k K ⊢@{iProp B GF} Obl.discharged k -∗ False := by
  rw [Par.kids_unfold, Obl.discharged_unfold]
  exact Model.OPreds.oblKids_discharged_false k K

theorem Par.kids_discharged (k : OblId) (p : Parent) (K : OblIds) :
    Par.kids p K ⊢@{iProp B GF} Obl.discharged k -∗ ⌜k ∉ K⌝ := by
  rw [Par.kids_unfold, Obl.discharged_unfold]
  exact Model.OPreds.parKids_discharged k p K

theorem Par.kids_excl (p : Parent) (K₁ K₂ : OblIds) :
    Par.kids p K₁ ⊢@{iProp B GF} Par.kids p K₂ -∗ False := by
  rw [Par.kids_unfold]
  iintro H₁ H₂
  icases (Model.OPreds.parKids_unfold p K₁).1 $$ H₁ with ⟨-, H₁, -⟩
  icases (Model.OPreds.parKids_unfold p K₂).1 $$ H₂ with ⟨-, H₂, -⟩
  iapply Model.OForest.kids_excl p K₁ K₂ $$ [$H₁ $H₂]

theorem Th.active_done_false (i : ThreadId) : Th.active i ⊢@{iProp B GF} Th.done i -∗ False := by
  rw [Th.active_unfold, Th.done_unfold]
  exact Model.OPreds.thActive_done_false i

theorem Obl.fuel_eq_of_rep (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ = Measure.rep ℓ μ₂) :
    Obl.fuel k ℓ μ₁ ⊣⊢@{iProp B GF} Obl.fuel k ℓ μ₂ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_eq_of_rep k ℓ h

theorem Obl.fuel_layer_measure_mono (k : OblId) {ℓ₁ ℓ₂ : Layer} {μ₁ μ₂ : Measure} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : Measure.rep ℓ₁ μ₁ ≤ Measure.rep ℓ₂ μ₂) :
    Obl.fuel k ℓ₂ μ₂ ⊢@{iProp B GF} |==> Obl.fuel k ℓ₁ μ₁ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_mono k hℓ h

theorem Obl.fuel_extend (k : OblId) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    Obl.fuel k ℓ₂ 1 ⊢@{iProp B GF} |==> Obl.fuel k ℓ₁ μ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_extend k h μ

theorem Wit.cred_mono (k : OblId) {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    Wit.cred k a₁ ⊢@{iProp B GF} |==> Wit.cred k a₀ := by
  rw [Wit.cred_unfold]; exact Model.OPreds.witCred_mono k h

theorem Obl.fuel_add (k : OblId) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    Obl.fuel k ℓ (μ₁ + μ₂) ⊣⊢@{iProp B GF} Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ μ₂ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_add k ℓ μ₁ μ₂

theorem Wit.cred_split (k : OblId) (a₀ a₁ : Fuel) :
    Wit.cred k (a₀ +ₕ a₁) ⊣⊢@{iProp B GF} Wit.cred k a₀ ∗ Wit.cred k a₁ := by
  rw [Wit.cred_unfold]; exact Model.OPreds.witCred_split k a₀ a₁

/-! ## Invariants over obligations

Under any bound `β` that contains the rank `r` found for the content, at an interpretation `D` that
reads native labels. -/

section Inv

variable {U : Type 3 → Type 3} [InvIn GF U] [NativeLabel U]
  {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF} [ReadsNative D] {β : Bound Ordinal.{2}}

variable (E N : NSet Name) (k : OblId) (P R : iProp B GF) {r : Ordinal.{2}}
  [HasRank (Obl.content k P R) r] [RankIn r β]

/-- Half of the assignment of `k` and `P` allocate an invariant over `k` in its assigned
branch. -/
theorem Obl.inv_alloc_assigned [InfiniteNames N] :
    ⊢ Obl.assigned k (Qp.half 1) -∗ P -∗ fupd β (dec D) E E (Obl.inv N k P R) := by
  rw [Obl.assigned_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_alloc_assigned E N k P R

/-- The discharge of `k` and `R` allocate an invariant over `k` in its discharged branch. -/
theorem Obl.inv_alloc_discharged [InfiniteNames N] :
    ⊢ Obl.discharged k -∗ R -∗ fupd β (dec D) E E (Obl.inv N k P R) := by
  rw [Obl.discharged_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_alloc_discharged E N k P R

/-- Opening the invariant from a mask that contains `N` yields its content as the user sees it,
with the update that closes it. -/
theorem Obl.inv_acc (hN : N ⊆ E) :
    Obl.inv N k P R ⊢ fupd β (dec D) E (E \ N)
      iprop(Obl.variant k P R ∗ (Obl.variant k P R -∗ fupd β (dec D) (E \ N) E emp)) := by
  unfold Obl.variant
  rw [Obl.assigned_unfold, Obl.discharged_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_acc E N k P R hN

end Inv

/-! ## Witness induction -/

section WitnessInduction

theorem Wit.fuels_init (k : OblId) (ℓ : Layer) :
    Wit.layer k ℓ ⊢@{iProp B GF} ∃ α : Fuel, Wit.fuels k ℓ α ∅ := by
  rw [Wit.layer_unfold, Wit.fuels_unfold]; exact Model.OPreds.witFuels_init k ℓ

/-- The layer of a package of collected fuels; it is persistent, so the package is kept. -/
theorem Wit.fuels_layer (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Wit.fuels k ℓ α F ⊢@{iProp B GF} Wit.layer k ℓ := by
  rw [Wit.fuels_unfold, Wit.layer_unfold]
  exact Model.OPreds.witFuels_layer k ℓ α F

/-- Collecting the fuel of `f`; an entry that `F` already has for `f` is replaced, and the fuel
collected for it is dropped. -/
theorem Wit.fuels_add (k : OblId) {ℓ₁ ℓ₂ : Layer} (α : Fuel) (F : OblMap (Layer × Measure))
    (f : OblId) (μ : Measure) (h : ℓ₁ < ℓ₂) :
    Wit.fuels k ℓ₁ α F ⊢@{iProp B GF} Obl.fuel f ℓ₂ (μ * ▽) ==∗
      Wit.fuels k ℓ₁ α (F.insert f (ℓ₂, μ)) := by
  rw [Wit.fuels_unfold, Obl.fuel_unfold, OblMap.insert_eq]
  exact Model.OPreds.witFuels_add k α F f μ h

theorem Wit.fuels_decr (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Wit.fuels k ℓ α F ⊢@{iProp B GF} Wit.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Wit.fuels k ℓ α₀ F ∗
        [∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 lm.2 := by
  rw [Wit.fuels_unfold, Wit.cred_unfold, Obl.fuel_unfold]
  exact Model.OPreds.witFuels_decr k ℓ α F

end WitnessInduction

/-! ## Fairness witnesses -/

theorem Fair.granted_mono {f : Idx} {e e' : Nat} (h : e' ≤ e) :
    Fair.granted f e ⊢@{iProp B GF} Fair.granted f e' := by
  rw [Fair.granted_unfold]; exact Model.OFair.granted_mono h

/-- No grant is a lower bound of every count. -/
theorem Fair.granted_zero (f : Idx) : ⊢@{iProp B GF} Fair.granted f 0 := by
  rw [Fair.granted_unfold]; exact Model.OFair.granted_zero f

theorem Fair.count_granted (f : Idx) (e : Nat) :
    Fair.count f e ⊢@{iProp B GF} Fair.granted f e := by
  rw [Fair.count_unfold, Fair.granted_unfold]; exact Model.OFair.count_granted f e

theorem Fair.count_granted_le (f : Idx) (e e' : Nat) :
    Fair.count f e ∗ Fair.granted f e' ⊢@{iProp B GF} ⌜e' ≤ e⌝ := by
  rw [Fair.count_unfold, Fair.granted_unfold]; exact Model.OFair.count_granted_le f e e'

theorem Fair.count_granted_false {f : Idx} {e e' : Nat} (h : e < e') :
    Fair.count f e ∗ Fair.granted f e' ⊢@{iProp B GF} False :=
  (Fair.count_granted_le f e e').trans (BI.pure_elim' fun hle => absurd h (Nat.not_lt.mpr hle))

theorem Fair.counts_granted {c : FunMap Idx Nat} {f : Idx} {e : Nat} (h : c f = some e) :
    Fair.counts c ⊢@{iProp B GF} Fair.granted f e := by
  rw [Fair.counts_unfold, Fair.granted_unfold]; exact Model.OFair.counts_granted h

theorem Fair.counts_granted_le {c : FunMap Idx Nat} {f : Idx} {e e' : Nat}
    (h : c f = some e) : Fair.counts c ∗ Fair.granted f e' ⊢@{iProp B GF} ⌜e' ≤ e⌝ := by
  rw [Fair.counts_unfold, Fair.granted_unfold]; exact Model.OFair.counts_granted_le h

theorem Fair.counts_granted_false {c : FunMap Idx Nat} {f : Idx} {e e' : Nat}
    (h : c f = some e) (he : e < e') : Fair.counts c ∗ Fair.granted f e' ⊢@{iProp B GF} False :=
  (Fair.counts_granted_le h).trans (BI.pure_elim' fun hle => absurd he (Nat.not_lt.mpr hle))

theorem Fair.counts_union {c₁ c₂ : FunMap Idx Nat} (h : ∀ f, c₁ f = none ∨ c₂ f = none) :
    Fair.counts (fun f => (c₁ f).or (c₂ f)) ⊣⊢@{iProp B GF} Fair.counts c₁ ∗ Fair.counts c₂ := by
  rw [Fair.counts_unfold]; exact Model.OFair.counts_union h

/-- The counts of no assumption. -/
theorem Fair.counts_none : ⊢@{iProp B GF} Fair.counts fun (_ : Idx) => none := by
  rw [Fair.counts_unfold]; exact Model.OFair.counts_none

theorem Fair.counts_congr {c c' : FunMap Idx Nat} (h : ∀ f, c f = c' f) :
    Fair.counts c ⊢@{iProp B GF} Fair.counts c' := by
  rw [funext h]

open Iris.Std in
theorem Fair.counts_delete [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = some e) :
    Fair.counts c ⊣⊢@{iProp B GF} Fair.count f e ∗ Fair.counts (delete c f) := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_delete h

open Iris.Std in
theorem Fair.counts_insert [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = none) :
    Fair.counts (insert c f e) ⊣⊢@{iProp B GF} Fair.count f e ∗ Fair.counts c := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_insert h

open Iris.Std in
theorem Fair.counts_singleton [DecidableEq Idx] (f : Idx) (e : Nat) :
    Fair.counts (insert ∅ f e) ⊣⊢@{iProp B GF} Fair.count f e := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_singleton f e

theorem Fair.wit_granted (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit k f e ⊢@{iProp B GF} Fair.granted f e := by
  rw [Fair.wit_unfold, Fair.granted_unfold]; exact Model.OFair.wit_granted k f e

theorem Fair.wit_agree (k : FairWitId) (f f' : Idx) (e e' : Nat) :
    Fair.wit k f e ⊢@{iProp B GF} Fair.wit k f' e' -∗ ⌜f = f' ∧ e = e'⌝ := by
  rw [Fair.wit_unfold]; exact Model.OFair.wit_agree k f f' e e'

theorem Fair.wit_count_le (k : FairWitId) (f : Idx) (e e' : Nat) :
    Fair.wit k f e ∗ Fair.count f e' ⊢@{iProp B GF} ⌜e ≤ e'⌝ := by
  rw [Fair.wit_unfold, Fair.count_unfold]; exact Model.OFair.wit_count_le k f e e'

theorem Fair.wit_counts_le {c : FunMap Idx Nat} {k : FairWitId} {f : Idx} {e e' : Nat}
    (h : c f = some e') : Fair.wit k f e ∗ Fair.counts c ⊢@{iProp B GF} ⌜e ≤ e'⌝ := by
  rw [Fair.wit_unfold, Fair.counts_unfold]; exact Model.OFair.wit_counts_le h

theorem Fair.fuels_init (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit k f e ⊢@{iProp B GF} ∃ α : Fuel, Fair.fuels k α ∅ := by
  rw [Fair.wit_unfold, Fair.fuels_unfold]; exact Model.OFair.fuels_init k f e

/-- Collecting the fuel of `g` at any layer; an entry that `F` already has for `g` is replaced,
and the fuel collected for it is dropped. -/
theorem Fair.fuels_add (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) (g : OblId)
    (ℓ : Layer) (μ : Measure) :
    Fair.fuels k α F ⊢@{iProp B GF}
      Obl.fuel g ℓ (μ * ▽) ==∗ Fair.fuels k α (F.insert g (ℓ, μ)) := by
  rw [Fair.fuels_unfold, Obl.fuel_unfold, OblMap.insert_eq]
  exact Model.OFair.fuels_add k α F g ℓ μ

theorem Fair.fuels_decr (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Fair.fuels k α F ⊢@{iProp B GF} Fair.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Fair.fuels k α₀ F ∗
        [∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2 := by
  rw [Fair.fuels_unfold, Fair.cred_unfold, Obl.fuel_unfold]
  exact Model.OFair.fuels_decr k α F

/-! ## Model updates that keep every obligation live

Each operation here and in the next two sections is a model update at every position
(`…_mupdBase`, for where only the state interpretation is at hand) and a masked model update. -/

section ForestOperations

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}
variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

theorem Th.terminate_mupdBase (n : Nat) (i : ThreadId) :
    Th.active i ⊢@{iProp B GF} thKids i ∅ -∗ mupdBase β d n (Th.done i) := by
  rw [Th.active_unfold, Par.kids_unfold, Th.done_unfold]
  exact Model.OPreds.thread_terminate_mupdBase n i

/-- A thread without children trades its active handle for `Th.done i`. -/
theorem Th.terminate (E : NSet Name) (i : ThreadId) :
    Th.active i ⊢@{iProp B GF} thKids i ∅ -∗ mupd β d E E (Th.done i) := by
  iintro Ha H
  iapply mupd_of_base
  iintro %n
  iapply Th.terminate_mupdBase n i $$ Ha H

theorem Obl.new_mupdBase (n : Nat) (p : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le p ℓ ⊢@{iProp B GF} Par.kids p K -∗ Par.bill p D -∗
      mupdBase β d n iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ μ ∗
        Wit.layer k ℓ) := by
  rw [Par.kids_unfold, Par.bill_unfold, Obl.assigned_unfold, Obl.fuel_unfold, Wit.layer_unfold,
    Par.le_unfold]
  exact Model.OPreds.obl_new_mupdBase n p K D ℓ μ

/-- A new obligation below `p`, at layer `ℓ` with fuel `μ`, added to the children and the bill of
`p`. -/
theorem Obl.new (E : NSet Name) (p : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le p ℓ ⊢@{iProp B GF} Par.kids p K -∗ Par.bill p D -∗
      mupd β d E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ μ ∗
        Wit.layer k ℓ) := by
  iintro Hb Hp HD
  iapply mupd_of_base
  iintro %n
  iapply Obl.new_mupdBase n p K D ℓ μ $$ Hb Hp HD

theorem Obl.new_discharged_mupdBase (n : Nat) (ℓ : Layer) :
    ⊢@{iProp B GF} mupdBase β d n iprop(∃ k : OblId, Obl.discharged k ∗ Wit.layer k ℓ) := by
  rw [Obl.discharged_unfold, Wit.layer_unfold]
  exact Model.OPreds.obl_new_discharged_mupdBase n ℓ

/-- A new obligation, already discharged, with its witness at layer `ℓ`. -/
theorem Obl.new_discharged (E : NSet Name) (ℓ : Layer) :
    ⊢@{iProp B GF} mupd β d E E iprop(∃ k : OblId, Obl.discharged k ∗ Wit.layer k ℓ) := by
  iapply mupd_of_base
  iintro %n
  iapply Obl.new_discharged_mupdBase n ℓ

theorem Obl.move_mupdBase (n : Nat) (p₁ p₂ : Parent) (K₁ K₂ D₂ : OblIds) (k : OblId) (ℓ : Layer)
    (hk : k ∈ K₁) :
    Par.below p₂ ℓ ⊢@{iProp B GF} Par.kids p₁ K₁ -∗ Par.kids p₂ K₂ -∗ Par.bill p₂ D₂ -∗
      Obl.fuel k ℓ 1 -∗ mupdBase β d n iprop(⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗
        Par.kids p₂ (K₂.insert k) ∗ Par.bill p₂ (D₂.insert k)) := by
  rw [Par.kids_unfold, Par.bill_unfold, Obl.fuel_unfold, Par.below_unfold]
  exact Model.OPreds.obl_move_mupdBase n p₁ p₂ K₁ K₂ D₂ k ℓ hk

/-- With one unit of its fuel at layer `ℓ`, a child `k` of `p₁` moves to the children and the bill
of `p₂`. -/
theorem Obl.move (E : NSet Name) (p₁ p₂ : Parent) (K₁ K₂ D₂ : OblIds) (k : OblId) (ℓ : Layer)
    (hk : k ∈ K₁) :
    Par.below p₂ ℓ ⊢@{iProp B GF} Par.kids p₁ K₁ -∗ Par.kids p₂ K₂ -∗ Par.bill p₂ D₂ -∗
      Obl.fuel k ℓ 1 -∗ mupd β d E E iprop(⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗
        Par.kids p₂ (K₂.insert k) ∗ Par.bill p₂ (D₂.insert k)) := by
  iintro Hb H₁ H₂ HD Hf
  iapply mupd_of_base
  iintro %n
  iapply Obl.move_mupdBase n p₁ p₂ K₁ K₂ D₂ k ℓ hk $$ Hb H₁ H₂ HD Hf

theorem Obl.move_up_mupdBase (n : Nat) (p : Parent) (K D : OblIds) (k : OblId) (Kk : OblIds)
    (x : OblId) (hk : k ∈ K) (hx : x ∈ Kk) :
    Par.kids p K ⊢@{iProp B GF} Par.bill p D -∗ oblKids k Kk -∗
      mupdBase β d n iprop(⌜x ∉ K⌝ ∗ Par.kids p (K.insert x) ∗ Par.bill p (D.insert x) ∗
        oblKids k (Kk.erase x)) := by
  rw [Par.kids_unfold, Par.bill_unfold]
  exact Model.OPreds.obl_move_up_mupdBase n p K D k Kk x hk hx

/-- A child `x` of the child `k` of `p` moves up to the children and the bill of `p`. -/
theorem Obl.move_up (E : NSet Name) (p : Parent) (K D : OblIds) (k : OblId) (Kk : OblIds)
    (x : OblId) (hk : k ∈ K) (hx : x ∈ Kk) :
    Par.kids p K ⊢@{iProp B GF} Par.bill p D -∗ oblKids k Kk -∗
      mupd β d E E iprop(⌜x ∉ K⌝ ∗ Par.kids p (K.insert x) ∗ Par.bill p (D.insert x) ∗
        oblKids k (Kk.erase x)) := by
  iintro Hp HD Hk
  iapply mupd_of_base
  iintro %n
  iapply Obl.move_up_mupdBase n p K D k Kk x hk hx $$ Hp HD Hk

theorem Fair.wit_alloc_mupdBase (n : Nat) (f : Idx) (e' : Nat) :
    Fair.granted f e' ⊢@{iProp B GF}
      mupdBase β d n iprop(∃ k e, ⌜e' ≤ e⌝ ∗ Fair.wit k f e) := by
  rw [Fair.granted_unfold, Fair.wit_unfold]
  exact Model.OPreds.fair_alloc_mupdBase n f e'

/-- A new fairness witness of `f`, allocated after at least `e'` grants. -/
theorem Fair.wit_alloc (E : NSet Name) (f : Idx) (e' : Nat) :
    Fair.granted f e' ⊢@{iProp B GF} mupd β d E E iprop(∃ k e, ⌜e' ≤ e⌝ ∗ Fair.wit k f e) := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Fair.wit_alloc_mupdBase n f e' $$ H

/-! ## The bill of a thread -/

theorem Th.carriers_kids_subset_mupdBase (n : Nat) (i : ThreadId) (D K : OblIds) :
    Th.carriers i D ⊢@{iProp B GF}
      thKids i K -∗ mupdBase β d n iprop(⌜K ⊆ D⌝ ∗ thCarriers i D ∗ thKids i K) := by
  rw [Th.carriers_unfold, Par.kids_unfold]
  exact Model.OPreds.bill_kids_subset_mupdBase n i D K

theorem Th.carriers_kids_subset (E : NSet Name) (i : ThreadId) (D K : OblIds) :
    Th.carriers i D ⊢@{iProp B GF}
      thKids i K -∗ mupd β d E E iprop(⌜K ⊆ D⌝ ∗ thCarriers i D ∗ thKids i K) := by
  iintro Hb Hk
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_kids_subset_mupdBase n i D K $$ Hb Hk

theorem Th.carriers_resync_mupdBase (n : Nat) (i : ThreadId) (D K : OblIds) :
    Th.carriers i D ⊢@{iProp B GF}
      thKids i K -∗ mupdBase β d n iprop(thCarriers i K ∗ thKids i K) := by
  rw [Th.carriers_unfold, Par.kids_unfold]
  exact Model.OPreds.bill_resync_mupdBase n i D K

/-- The bill of thread `i` becomes its children. -/
theorem Th.carriers_resync (E : NSet Name) (i : ThreadId) (D K : OblIds) :
    Th.carriers i D ⊢@{iProp B GF}
      thKids i K -∗ mupd β d E E iprop(thCarriers i K ∗ thKids i K) := by
  iintro Hb Hk
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_resync_mupdBase n i D K $$ Hb Hk

theorem Th.carriers_erase_discharged_mupdBase (n : Nat) (i : ThreadId) (D : OblIds) (k : OblId) :
    Th.carriers i D ⊢@{iProp B GF}
      Obl.discharged k -∗ mupdBase β d n (thCarriers i (D.erase k)) := by
  rw [Th.carriers_unfold, Obl.discharged_unfold]
  exact Model.OPreds.bill_erase_discharged_mupdBase n i D k

/-- A discharged obligation leaves the bill of thread `i`. -/
theorem Th.carriers_erase_discharged (E : NSet Name) (i : ThreadId) (D : OblIds) (k : OblId) :
    Th.carriers i D ⊢@{iProp B GF} Obl.discharged k -∗ mupd β d E E (thCarriers i (D.erase k)) := by
  iintro Hb Hd
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_erase_discharged_mupdBase n i D k $$ Hb Hd

theorem Obl.check_witness_mupdBase (n : Nat) (r : OblId) (ℓ : Layer) :
    Wit.layer r ℓ ⊢@{iProp B GF} mupdBase β d n iprop(Wit.cred r 0 ∨ Obl.discharged r) := by
  rw [Wit.layer_unfold, Wit.cred_unfold, Obl.discharged_unfold]
  exact Model.OPreds.obl_check_witness_mupdBase n r ℓ

/-- The witness of `r` gets zero credits, or `r` is discharged. -/
theorem Obl.check_witness (E : NSet Name) (r : OblId) (ℓ : Layer) :
    Wit.layer r ℓ ⊢@{iProp B GF} mupd β d E E iprop(Wit.cred r 0 ∨ Obl.discharged r) := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Obl.check_witness_mupdBase n r ℓ $$ H

/-! ## Discharge -/

theorem Obl.discharge_leaf_mupdBase (n : Nat) (p : Parent) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    Par.kids p K ⊢@{iProp B GF} oblKids k ∅ -∗ Obl.assigned k 1 -∗
      mupdBase β d n iprop(Par.kids p (K.erase k) ∗ Obl.discharged k) := by
  rw [Par.kids_unfold, Obl.assigned_unfold, Obl.discharged_unfold]
  exact Model.OPreds.obl_discharge_mupdBase n p K k hk

/-- A leaf `k` below `p`, with its whole assignment, is discharged and leaves the children of
`p`. -/
theorem Obl.discharge_leaf (E : NSet Name) (p : Parent) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    Par.kids p K ⊢@{iProp B GF} oblKids k ∅ -∗ Obl.assigned k 1 -∗
      mupd β d E E iprop(Par.kids p (K.erase k) ∗ Obl.discharged k) := by
  iintro Hp Hk Ha
  iapply mupd_of_base
  iintro %n
  iapply Obl.discharge_leaf_mupdBase n p K k hk $$ Hp Hk Ha

theorem Obl.kids_rank_mupdBase (n : Nat) (S : OblIds) (kids : OblId → OblIds) :
    ([∗set] k ∈ S, (oblKids k (kids k) : iProp B GF)) ⊢ mupdBase β d n
      iprop(⌜∃ r : OblId → Fuel, ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x⌝ ∗
        [∗set] k ∈ S, oblKids k (kids k)) := by
  rw [Par.kids_unfold]
  exact Model.OPreds.kids_rank_mupdBase n S kids

/-- A rank of the obligations of `S` that grows from parent to child. -/
theorem Obl.kids_rank (E : NSet Name) (S : OblIds) (kids : OblId → OblIds) :
    ([∗set] k ∈ S, (oblKids k (kids k) : iProp B GF)) ⊢ mupd β d E E
      iprop(⌜∃ r : OblId → Fuel, ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x⌝ ∗
        [∗set] k ∈ S, oblKids k (kids k)) := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Obl.kids_rank_mupdBase n S kids $$ H

end ForestOperations

/-! ## Physical steps -/

section Physical

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}

/-- A step of thread `i` at the moves `mv` burns one unit of fuel of each obligation of the bill
`D` of `i`, gives one credit for each live witness in `R`, counts the grants among the counts `c`
handed in, and gives each fairness witness handed in its outcome. -/
theorem step_progress (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (D R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat) (P : iProp B GF)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    thCarriers i D ⊢ Obl.fuels D 1 -∗ Wit.layers R -∗ Fair.counts c -∗ Fair.witnesses Rf -∗
      (thCarriers i D -∗ Wit.creds R -∗
        Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗ Fair.outcomes mv Rf -∗
        fupd β d ∅ ∅ P) -∗
      mprog β d n tc crashed mv i P := by
  unfold Obl.fuels Wit.layers Wit.creds Fair.witnesses Fair.outcomes
  rw [Th.carriers_unfold, Obl.fuel_unfold, Wit.layer_unfold, Wit.cred_unfold,
    Obl.discharged_unfold, Fair.counts_unfold, Fair.wit_unfold, Fair.outcome_unfold]
  exact Model.OPreds.mprog_step_bill n tc crashed mv i D R Rf c P hc

/-- A crashed thread steps for free, but for the counts of the assumptions it grants. -/
theorem step_progress_crashed (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    {i : ThreadId} (hcr : crashed i) (D R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat)
    (P : iProp B GF) (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    thCarriers i D ⊢ Wit.layers R -∗ Fair.counts c -∗ Fair.witnesses Rf -∗
      (thCarriers i ∅ -∗ Wit.creds R -∗
        Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗ Fair.outcomes mv Rf -∗
        fupd β d ∅ ∅ P) -∗
      mprog β d n tc crashed mv i P := by
  unfold Wit.layers Wit.creds Fair.witnesses Fair.outcomes
  rw [Th.carriers_unfold, Wit.layer_unfold, Wit.cred_unfold, Obl.discharged_unfold,
    Fair.counts_unfold, Fair.wit_unfold, Fair.outcome_unfold]
  exact Model.OPreds.mprog_step_crashed n tc crashed mv hcr D R Rf c P hc

/-- `step_progress` for a step that grants no assumption, without counts and fairness
witnesses. -/
theorem step_progress_ungranted (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) (i : ThreadId) (D R : OblIds) (P : iProp B GF)
    (hmv : GrantsOnly (fun _ => False) mv) :
    thCarriers i D ⊢ Obl.fuels D 1 -∗ Wit.layers R -∗
      (thCarriers i D -∗ Wit.creds R -∗ fupd β d ∅ ∅ P) -∗ mprog β d n tc crashed mv i P := by
  iintro HD HF HR H
  ihave Hc := Fair.counts_none (B := B) (GF := GF) (Idx := Idx)
  iapply step_progress n tc crashed mv i D R ∅ (fun _ => none) P (hmv.mono fun _ => False.elim)
    $$ HD HF HR Hc [] [H]
  · iunfold Fair.witnesses
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  · iintro HD HC - -
    iapply H $$ HD HC

/-- A crashed thread steps for free. -/
theorem step_progress_crashed_ungranted (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) {i : ThreadId} (hcr : crashed i) (D R : OblIds) (P : iProp B GF)
    (hmv : GrantsOnly (fun _ => False) mv) :
    thCarriers i D ⊢ Wit.layers R -∗ (thCarriers i ∅ -∗ Wit.creds R -∗ fupd β d ∅ ∅ P) -∗
      mprog β d n tc crashed mv i P := by
  iintro HD HR H
  ihave Hc := Fair.counts_none (B := B) (GF := GF) (Idx := Idx)
  iapply step_progress_crashed n tc crashed mv hcr D R ∅ (fun _ => none) P
    (hmv.mono fun _ => False.elim) $$ HD HR Hc [] [H]
  · iunfold Fair.witnesses
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  · iintro HD HC - -
    iapply H $$ HD HC

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and changes the crash map from `crashed₁` to
`crashed₂`. -/
theorem step_physical (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P : iProp B GF) (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr₁ : ∀ j, tc₁ ≤ j → ¬crashed₁ j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      fupd β d ∅ ∅ (mupdBase β d n₂ iprop(Th.nodes tc₂ (fun j => ¬crashed₁ j ∧ crashed₂ j) ∗
        (Th.nodes tc₂ (fun j => crashed₁ j ∧ ¬crashed₂ j) -∗ P)))) ⊢
      mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  dsimp only [Th.nodes]
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold]
  exact Model.OPreds.mphys_step_kids n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P hn htc hcr₁

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and keeps the crash map. -/
theorem step_fork (n₁ n₂ tc₁ tc₂ : Nat) (crashed : ThreadId → Prop) (P : iProp B GF)
    (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr : ∀ j, tc₁ ≤ j → ¬crashed j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      fupd β d ∅ ∅ (mupdBase β d n₂ P)) ⊢ mphys β d n₁ n₂ tc₁ tc₂ crashed crashed P := by
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold]
  exact Model.OPreds.mphys_step_fork n₁ n₂ tc₁ tc₂ crashed P hn htc hcr

end Physical

/-! ## Running the model (for adequacy)

The predicates of new threads, the lookups of the model by the predicates, and the masked model
update run against the model. The model's update, the progress round and the physical round run
by the model's laws (`Model.mupdBase_run`, `Model.mprog_run`, `Model.mphys_run`). -/

section Adequacy

/-- New threads `tc, …, tc + m - 1`: each gets its bill, and its running handle and children
predicate if it is not crashed. -/
theorem Th.alloc_threads (Ω : Model.Obligations) (tc m : Nat) (crashed : ThreadId → Prop) :
    Model.oforest Ω tc crashed ⊢@{iProp B GF} |==> (Model.oforest Ω (tc + m) crashed ∗
      [∗list] j ∈ List.range' tc m,
        (⌜¬crashed j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) := by
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold]
  exact Model.OPreds.thKids_alloc_threads Ω tc m crashed

theorem Fair.counts_of_ofair (c : FunMap Idx Nat) :
    Model.OFair.counts c ⊢@{iProp B GF} Fair.counts c := by
  rw [Fair.counts_unfold]

open Iris.Std LawfulPartialMap in
theorem Obl.assigned_modelInterp_lookup (k : OblId) (q : Qp) (g : List Model.MEvent) (v : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Obl.assigned k q ∗ Model.modelInterp g v Ω W FW n tc crashed ⊢@{iProp B GF}
      ⌜∃ a t, get? Ω k = some (Model.Obligation.assigned a t)⌝ := by
  rw [Obl.assigned_unfold]
  unfold Model.OPreds.oblAssigned Model.modelInterp
  iintro ⟨⟨-, Ha⟩, -, Hs, -⟩
  iapply Model.osat_lookup_assigned Ω k _
  iframe Hs Ha

open Iris.Std LawfulPartialMap in
theorem Obl.discharged_modelInterp_lookup (k : OblId) (g : List Model.MEvent) (v : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Obl.discharged k ∗ Model.modelInterp g v Ω W FW n tc crashed ⊢@{iProp B GF}
      ⌜get? Ω k = some Model.Obligation.discharged⌝ := by
  rw [Obl.discharged_unfold]
  unfold Model.OPreds.oblDischarged Model.modelInterp
  iintro ⟨⟨-, Hd⟩, -, Hs, -⟩
  iapply Model.osat_lookup_discharged Ω k
  iframe Hs Hd

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}
variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- Running a model update against the model at any view, which it keeps. -/
theorem mupd_modelInterp_run (γ : ThreadId → Fuel → Fuel) (hγ : Model.OWitInvLbMonoFair γ)
    (δ : Idx → Nat) (E₁ E₂ : NSet Name) (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations)
    (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) (P : iProp B GF) (hLb : Model.OWitInvLb γ Ω W)
    (hFLb : Model.FairInvLb δ FW) :
    mupd β d E₁ E₂ P ⊢
      historyTInterp β d h n σ tp -∗ Model.modelInterp g v Ω W FW n tc crashed -∗
      fupd β d E₁ E₂ iprop(P ∗ historyTInterp β d h n σ tp ∗ ∃ g' v' Ω' W' FW',
        ⌜Model.Obligations.le Ω Ω' ∧ Model.OWitInvLb γ Ω' W' ∧ Model.FairInvLb δ FW'⌝ ∗
        Model.modelInterp (g ++ g') (v + v') Ω' W' FW' n tc crashed) := by
  unfold mupd mupdFancy
  iintro HP HT HM
  imod HP $$ %h %n %σ %tp HT with HP
  imod Model.mupdBase_run n γ hγ δ _ $$ HP %g %v %Ω %W %FW %tc %crashed
    %⟨hLb, hFLb⟩ HM with ⟨HP, %g', %v', %Ω', %W', %FW', %hle, HM⟩
  imod HP with ⟨HT, HP⟩
  imodintro
  iframe HP HT
  iexists g', v', Ω', W', FW'
  iframe HM
  ipureintro
  exact hle

end Adequacy

/-! ## Adequacy bridges (run step)

A terminated thread owns no obligation, nor does a crashed thread. -/

section AdequacyRunStep

open Iris.Std LawfulPartialMap

theorem Th.done_modelInterp_not_owner (i : ThreadId) (g : List Model.MEvent) (v : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Th.done i ∗ Model.modelInterp g v Ω W FW n tc crashed ⊢@{iProp B GF}
      ⌜∀ k fu, get? Ω k ≠ some (.assigned fu i)⌝ := by
  rw [Th.done_unfold]
  unfold Model.modelInterp Model.OPreds.thDone
  iintro ⟨Hd, -, -, Hf, -, -⟩
  icases Model.oforest_done_owned Ω tc i $$ [$Hf $Hd] with %h
  ipureintro
  intro k fu hk
  exact h k (Model.Obligations.ownerOf_eq hk)

theorem modelInterp_not_owner_of_crashed {crashed : ThreadId → Prop} {i : ThreadId}
    (hcr : crashed i) {tc : Nat} (hi : i < tc) (g : List Model.MEvent) (v : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n : Nat) :
    Model.modelInterp g v Ω W FW n tc crashed ⊢@{iProp B GF}
      ⌜∀ k fu, get? Ω k ≠ some (.assigned fu i)⌝ := by
  unfold Model.modelInterp
  iintro ⟨-, -, Hf, -, -⟩
  icases Model.oforest_crashed_owned Ω tc $$ Hf with %h
  ipureintro
  intro k fu hk
  exact h i hcr hi k (Model.Obligations.ownerOf_eq hk)

end AdequacyRunStep

end Lantana
