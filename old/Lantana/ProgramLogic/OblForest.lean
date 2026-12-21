-- Cut down: lines 36–358 (the predicates, the notations, the derived predicates, the structure)
-- and the variant (old 559–568) are `Lantana/ProgramLogic/Obligations/Defs.lean`; the sealed
-- `mupdBase`/`mprog`/`mphys` (170–201) are the model's (`Lantana/Model/Update.lean`); `mupdFancy`
-- and `mupd` (202–229) are `Lantana/ProgramLogic/ModelUpdate/Defs.lean`, without notation. What
-- is left: the rules of the base update and the rounds (C2), the fancy update and the core rules
-- (`Lantana/ProgramLogic/ModelUpdate/Laws.lean`), the rules of the forest.
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI
public import Iris.BI.Lib.Fractional
public import Iris.Std.CoPset
public import Iris.Std.Namespaces
public import Iris.Std.GenSetsInstances
public import Iris.Std.HeapInstances
public import Lantana.Prelude.Ids
public import Lantana.Algebra.Measure
public import Lantana.ProgramLogic.TemporalClass
public import Lantana.BaseLogic.Obligations.Rounds

/-! # The obligation-forest interface

The sealed interface of the obligation model: the predicates (`Par.kids`, `Th.active`,
`Th.carriers`, `Th.done`, `Obl.*`, `Wit.*`, and `Fair.*` for fairness witnesses), the model
updates `|=[n]=>m P` and `|={E₁,E₂}=>m P`, the rounds of a step `mprog` and `mphys`, and their
rules, proved from the model's lemmas through private unfoldings; the last sections give what
adequacy reads of it.
See `docs/model.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (toVal)
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

section Rules

variable {Expr State Event : Type} {Lv : Type _} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Idx : Type} [ModelGS_gen Idx G]


/-! ## Rules of the base model update and of the rounds of a step

Their structural rules, used by the program logic to prove the rules of `lWP`. -/

section Base
variable [DecGS PROP K]

theorem mupdBase_intro (n : Nat) (P : PROP) : P ⊢ |=[n]=>m P := by
  rw [mupdBase_unfold]; exact Model.mupd_intro n P

theorem fupd_mupdBase_elim (n : Nat) (P : PROP) :
    (|={∅}=> |=[n]=>m P) ⊢ |=[n]=>m P := by
  rw [mupdBase_unfold]; exact Model.fupd_mupd_elim n P

theorem mupdBase_bind (n : Nat) (P Q : PROP) :
    (P -∗ |=[n]=>m Q) ⊢ (|=[n]=>m P) -∗ |=[n]=>m Q := by
  rw [mupdBase_unfold]; exact Model.mupd_bind n P Q

theorem mprog_wand (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P Q : PROP) :
    (P -∗ Q) ⊢ mprog n tc crashed mv i P -∗ mprog n tc crashed mv i Q := by
  rw [mprog_unfold]; exact Model.mprog_wand n tc crashed mv i P Q

theorem mphys_wand (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P Q : PROP) :
    (P -∗ Q) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P -∗ mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ Q := by
  rw [mphys_unfold]; exact Model.mphys_wand n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P Q

theorem fupd_mprog (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (P : PROP) :
    (|={∅}=> mprog n tc crashed mv i P) ⊢ mprog n tc crashed mv i P := by
  rw [mprog_unfold]; exact Model.fupd_mprog n tc crashed mv i P

theorem fupd_mphys (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : PROP) :
    (|={∅}=> mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  rw [mphys_unfold]; exact Model.fupd_mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P

/-! ### The fancy model update at a position -/

theorem fupd_mupdFancy (E₁ E₂ : CoPset) (n : Nat) (P : PROP) :
    (|={E₁,E₂}=> P) ⊢ mupdFancy E₁ E₂ n P := by
  unfold mupdFancy
  iintro HP
  imod HP with HP
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iapply mupdBase_intro
  imod Hclose with -
  imodintro
  iexact HP

theorem mupdFancy_wand (E₁ E₂ : CoPset) (n : Nat) (P Q : PROP) :
    (P -∗ Q) ⊢ mupdFancy E₁ E₂ n P -∗ mupdFancy E₁ E₂ n Q := by
  unfold mupdFancy
  iintro HPQ HP
  imod HP with HP
  imodintro
  iapply mupdBase_bind n _ _ $$ [HPQ] HP
  iintro HP
  iapply mupdBase_intro
  imod HP with HP
  imodintro
  iapply HPQ $$ HP

theorem mupdFancy_elim (E₁ E₂ : CoPset) (n : Nat) (P Q : PROP) :
    mupdFancy E₁ E₂ n P ⊢ (P -∗ |={E₂,∅}=> |=[n]=>m Q) -∗ |={E₁,∅}=> |=[n]=>m Q := by
  unfold mupdFancy
  iintro HP HPQ
  imod HP with HP
  imodintro
  iapply mupdBase_bind n _ _ $$ [HPQ] HP
  iintro HP
  iapply fupd_mupdBase_elim
  imod HP with HP
  iapply HPQ $$ HP

end Base

/-! ## The model update: the three core rules (the rest is derived) -/

section ModelUpdate
variable [DecGS PROP K] [TemporalGS_gen Expr State Event Lv G]
  [StateInterp_gen Expr State Event PROP]
  [TemporalInterp_gen Expr State Event PROP]

theorem fupd_mupd (E₁ E₂ : CoPset) (P : PROP) :
    (|={E₁,E₂}=> P) ⊢ |={E₁,E₂}=>m P := by
  unfold mupd
  iintro HP %h %n %σ %tp HT
  iapply fupd_mupdFancy
  imod HP with HP
  imodintro
  iframe HT HP

theorem mupd_bind (E₁ E₂ E₃ : CoPset) (P Q : PROP) :
    (P -∗ |={E₂,E₃}=>m Q) ⊢ (|={E₁,E₂}=>m P) -∗ |={E₁,E₃}=>m Q := by
  unfold mupd mupdFancy
  iintro HPQ HP %h %n %σ %tp HT
  imod HP $$ %h %n %σ %tp HT with HP
  imodintro
  iapply mupdBase_bind n _ _ $$ [HPQ] HP
  iintro HP
  iapply fupd_mupdBase_elim
  imod HP with ⟨HT, HP⟩
  iapply HPQ $$ HP %h %n %σ %tp HT

/-- A base model update at every position is a model update at one mask: how the forest
operations are lifted from their base forms. -/
private theorem mupd_of_base (E : CoPset) (P : PROP) :
    (∀ n, |=[n]=>m P) ⊢ |={E}=>m P := by
  unfold mupd mupdFancy
  iintro H %h %n %σ %tp HT
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  ihave H := H $$ %n
  iapply mupdBase_bind n P _ $$ [Hclose HT] H
  iintro HP
  iapply mupdBase_intro
  imod Hclose with -
  imodintro
  iframe HT HP

end ModelUpdate

/-! ## Logical rules -/

theorem Obl.assigned_discharged_false (k : OblId) (q : Qp) :
    Obl.assigned (PROP := PROP) k q ⊢ Obl.discharged k -∗ False := by
  rw [Obl.assigned_unfold, Obl.discharged_unfold]
  exact Model.OPreds.oblAssigned_discharged_false k q

theorem Obl.kids_discharged_false (k : OblId) (K : OblIds) :
    oblKids k K ⊢ Obl.discharged (PROP := PROP) k -∗ False := by
  rw [Par.kids_unfold, Obl.discharged_unfold]
  exact Model.OPreds.oblKids_discharged_false k K

theorem Par.kids_discharged (k : OblId) (p : Parent) (K : OblIds) :
    Par.kids (PROP := PROP) p K ⊢ Obl.discharged k -∗ ⌜k ∉ K⌝ := by
  rw [Par.kids_unfold, Obl.discharged_unfold]
  exact Model.OPreds.parKids_discharged k p K

theorem Par.kids_excl (p : Parent) (K₁ K₂ : OblIds) :
    Par.kids (PROP := PROP) p K₁ ⊢ Par.kids p K₂ -∗ False := by
  rw [Par.kids_unfold]
  iintro H₁ H₂
  icases (Model.OPreds.parKids_unfold p K₁).1 $$ H₁ with ⟨-, H₁, -⟩
  icases (Model.OPreds.parKids_unfold p K₂).1 $$ H₂ with ⟨-, H₂, -⟩
  iapply Model.OForest.kids_excl p K₁ K₂ $$ [$H₁ $H₂]

theorem Th.active_done_false (i : ThreadId) : Th.active (PROP := PROP) i ⊢ Th.done i -∗ False := by
  rw [Th.active_unfold, Th.done_unfold]
  exact Model.OPreds.thActive_done_false i

theorem Obl.fuel_eq_of_rep (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ = Measure.rep ℓ μ₂) :
    Obl.fuel (PROP := PROP) k ℓ μ₁ ⊣⊢ Obl.fuel k ℓ μ₂ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_eq_of_rep k ℓ h

section BUpd

theorem Obl.fuel_layer_measure_mono (k : OblId) {ℓ₁ ℓ₂ : Layer} {μ₁ μ₂ : Measure} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : Measure.rep ℓ₁ μ₁ ≤ Measure.rep ℓ₂ μ₂) :
    Obl.fuel (PROP := PROP) k ℓ₂ μ₂ ⊢ |==> Obl.fuel k ℓ₁ μ₁ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_mono k hℓ h

theorem Obl.fuel_extend (k : OblId) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    Obl.fuel (PROP := PROP) k ℓ₂ 1 ⊢ |==> Obl.fuel k ℓ₁ μ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_extend k h μ

theorem Wit.cred_mono (k : OblId) {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    Wit.cred (PROP := PROP) k a₁ ⊢ |==> Wit.cred k a₀ := by
  rw [Wit.cred_unfold]; exact Model.OPreds.witCred_mono k h

end BUpd

theorem Obl.fuel_add (k : OblId) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    Obl.fuel (PROP := PROP) k ℓ (μ₁ + μ₂) ⊣⊢ Obl.fuel k ℓ μ₁ ∗ Obl.fuel k ℓ μ₂ := by
  rw [Obl.fuel_unfold]; exact Model.OPreds.oblFuel_add k ℓ μ₁ μ₂

theorem Wit.cred_split (k : OblId) (a₀ a₁ : Fuel) :
    Wit.cred (PROP := PROP) k (a₀ +ₕ a₁) ⊣⊢ Wit.cred k a₀ ∗ Wit.cred k a₁ := by
  rw [Wit.cred_unfold]; exact Model.OPreds.witCred_split k a₀ a₁

/-! ## Invariants over obligations -/

section FUpd
variable [DecGS PROP K]

theorem Obl.inv_alloc_assigned (E : CoPset) (N : Namespace) (k : OblId) (P R : PROP) {c : K}
    [Stored (Obl.content k P R) c] :
    ⊢@{PROP} Obl.assigned k (Qp.half 1) -∗ P ={E}=∗ Obl.inv N k P R := by
  rw [Obl.assigned_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_alloc_assigned E N k P R

theorem Obl.inv_alloc_discharged (E : CoPset) (N : Namespace) (k : OblId) (P R : PROP) {c : K}
    [Stored (Obl.content k P R) c] :
    ⊢@{PROP} Obl.discharged k -∗ R ={E}=∗ Obl.inv N k P R := by
  rw [Obl.discharged_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_alloc_discharged E N k P R

theorem Obl.inv_acc (E : CoPset) (N : Namespace) (k : OblId) (P R : PROP) {c : K}
    [Stored (Obl.content k P R) c] (hN : ↑N ⊆ E) :
    Obl.inv N k P R ⊢ |={E, E \ ↑N}=> Obl.variant k P R ∗
      (Obl.variant k P R ={E \ ↑N, E}=∗ True) := by
  unfold Obl.variant
  rw [Obl.assigned_unfold, Obl.discharged_unfold, Obl.inv_unfold]
  exact Model.OPreds.oblInv_acc E N k P R hN

end FUpd

/-! ## Witness induction -/

section WitnessInduction

theorem Wit.fuels_init (k : OblId) (ℓ : Layer) :
    Wit.layer (PROP := PROP) k ℓ ⊢ ∃ α : Fuel, Wit.fuels k ℓ α ∅ := by
  rw [Wit.layer_unfold, Wit.fuels_unfold]; exact Model.OPreds.witFuels_init k ℓ

/-- The layer of a package of collected fuels; it is persistent, so the package is kept. -/
theorem Wit.fuels_layer (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Wit.fuels (PROP := PROP) k ℓ α F ⊢ Wit.layer k ℓ := by
  rw [Wit.fuels_unfold, Wit.layer_unfold]
  exact Model.OPreds.witFuels_layer k ℓ α F

/-- Collecting the fuel of `f`; an entry that `F` already has for `f` is replaced, and the fuel
collected for it is dropped. -/
theorem Wit.fuels_add (k : OblId) {ℓ₁ ℓ₂ : Layer} (α : Fuel) (F : OblMap (Layer × Measure))
    (f : OblId) (μ : Measure) (h : ℓ₁ < ℓ₂) :
    Wit.fuels (PROP := PROP) k ℓ₁ α F ⊢ Obl.fuel f ℓ₂ (μ * ▽) ==∗
      Wit.fuels k ℓ₁ α (F.insert f (ℓ₂, μ)) := by
  rw [Wit.fuels_unfold, Obl.fuel_unfold, OblMap.insert_eq]
  exact Model.OPreds.witFuels_add k α F f μ h

theorem Wit.fuels_decr (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Wit.fuels (PROP := PROP) k ℓ α F ⊢ Wit.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Wit.fuels k ℓ α₀ F ∗
        [∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 lm.2 := by
  rw [Wit.fuels_unfold, Wit.cred_unfold, Obl.fuel_unfold]
  exact Model.OPreds.witFuels_decr k ℓ α F

end WitnessInduction

/-! ## Fairness witnesses -/

theorem Fair.granted_mono {f : Idx} {e e' : Nat} (h : e' ≤ e) :
    Fair.granted f e ⊢@{PROP} Fair.granted f e' := by
  rw [Fair.granted_unfold]; exact Model.OFair.granted_mono h

theorem Fair.granted_zero (f : Idx) : ⊢@{PROP} |==> Fair.granted f 0 := by
  rw [Fair.granted_unfold]; exact Model.OFair.granted_zero f

theorem Fair.count_granted (f : Idx) (e : Nat) : Fair.count f e ⊢@{PROP} Fair.granted f e := by
  rw [Fair.count_unfold, Fair.granted_unfold]; exact Model.OFair.count_granted f e

theorem Fair.count_granted_le (f : Idx) (e e' : Nat) :
    Fair.count f e ∗ Fair.granted f e' ⊢@{PROP} ⌜e' ≤ e⌝ := by
  rw [Fair.count_unfold, Fair.granted_unfold]; exact Model.OFair.count_granted_le f e e'

theorem Fair.count_granted_false {f : Idx} {e e' : Nat} (h : e < e') :
    Fair.count f e ∗ Fair.granted f e' ⊢@{PROP} False :=
  (Fair.count_granted_le f e e').trans (BI.pure_elim' fun hle => absurd h (Nat.not_lt.mpr hle))

theorem Fair.counts_granted {c : FunMap Idx Nat} {f : Idx} {e : Nat} (h : c f = some e) :
    Fair.counts c ⊢@{PROP} Fair.granted f e := by
  rw [Fair.counts_unfold, Fair.granted_unfold]; exact Model.OFair.counts_granted h

theorem Fair.counts_granted_le {c : FunMap Idx Nat} {f : Idx} {e e' : Nat}
    (h : c f = some e) : Fair.counts c ∗ Fair.granted f e' ⊢@{PROP} ⌜e' ≤ e⌝ := by
  rw [Fair.counts_unfold, Fair.granted_unfold]; exact Model.OFair.counts_granted_le h

theorem Fair.counts_granted_false {c : FunMap Idx Nat} {f : Idx} {e e' : Nat}
    (h : c f = some e) (he : e < e') : Fair.counts c ∗ Fair.granted f e' ⊢@{PROP} False :=
  (Fair.counts_granted_le h).trans (BI.pure_elim' fun hle => absurd he (Nat.not_lt.mpr hle))

theorem Fair.counts_union {c₁ c₂ : FunMap Idx Nat} (h : ∀ f, c₁ f = none ∨ c₂ f = none) :
    Fair.counts (fun f => (c₁ f).or (c₂ f)) ⊣⊢@{PROP} Fair.counts c₁ ∗ Fair.counts c₂ := by
  rw [Fair.counts_unfold]; exact Model.OFair.counts_union h

theorem Fair.counts_none : ⊢@{PROP} |==> Fair.counts fun (_ : Idx) => none := by
  rw [Fair.counts_unfold]; exact Model.OFair.counts_none

theorem Fair.counts_congr {c c' : FunMap Idx Nat} (h : ∀ f, c f = c' f) :
    Fair.counts c ⊢@{PROP} Fair.counts c' := by
  rw [funext h]

open Iris.Std in
theorem Fair.counts_delete [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = some e) : Fair.counts c ⊣⊢@{PROP} Fair.count f e ∗ Fair.counts (delete c f) := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_delete h

open Iris.Std in
theorem Fair.counts_insert [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = none) : Fair.counts (insert c f e) ⊣⊢@{PROP} Fair.count f e ∗ Fair.counts c := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_insert h

open Iris.Std in
theorem Fair.counts_singleton [DecidableEq Idx] (f : Idx) (e : Nat) :
    Fair.counts (insert ∅ f e) ⊣⊢@{PROP} Fair.count f e := by
  rw [Fair.counts_unfold, Fair.count_unfold]; exact Model.OFair.counts_singleton f e

theorem Fair.wit_granted (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit k f e ⊢@{PROP} Fair.granted f e := by
  rw [Fair.wit_unfold, Fair.granted_unfold]; exact Model.OFair.wit_granted k f e

theorem Fair.wit_agree (k : FairWitId) (f f' : Idx) (e e' : Nat) :
    Fair.wit k f e ⊢@{PROP} Fair.wit k f' e' -∗ ⌜f = f' ∧ e = e'⌝ := by
  rw [Fair.wit_unfold]; exact Model.OFair.wit_agree k f f' e e'

theorem Fair.wit_count_le (k : FairWitId) (f : Idx) (e e' : Nat) :
    Fair.wit k f e ∗ Fair.count f e' ⊢@{PROP} ⌜e ≤ e'⌝ := by
  rw [Fair.wit_unfold, Fair.count_unfold]; exact Model.OFair.wit_count_le k f e e'

theorem Fair.wit_counts_le {c : FunMap Idx Nat} {k : FairWitId} {f : Idx} {e e' : Nat}
    (h : c f = some e') : Fair.wit k f e ∗ Fair.counts c ⊢@{PROP} ⌜e ≤ e'⌝ := by
  rw [Fair.wit_unfold, Fair.counts_unfold]; exact Model.OFair.wit_counts_le h

theorem Fair.fuels_init (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit (PROP := PROP) k f e ⊢ ∃ α : Fuel, Fair.fuels k α ∅ := by
  rw [Fair.wit_unfold, Fair.fuels_unfold]; exact Model.OFair.fuels_init k f e

/-- Collecting the fuel of `g` at any layer; an entry that `F` already has for `g` is replaced,
and the fuel collected for it is dropped. -/
theorem Fair.fuels_add (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) (g : OblId)
    (ℓ : Layer) (μ : Measure) :
    Fair.fuels (PROP := PROP) k α F ⊢
      Obl.fuel g ℓ (μ * ▽) ==∗ Fair.fuels k α (F.insert g (ℓ, μ)) := by
  rw [Fair.fuels_unfold, Obl.fuel_unfold, OblMap.insert_eq]
  exact Model.OFair.fuels_add k α F g ℓ μ

theorem Fair.fuels_decr (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    Fair.fuels (PROP := PROP) k α F ⊢ Fair.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Fair.fuels k α₀ F ∗
        [∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2 := by
  rw [Fair.fuels_unfold, Fair.cred_unfold, Obl.fuel_unfold]
  exact Model.OFair.fuels_decr k α F

/-! ## Model updates that keep every obligation live

Each operation here and in the next two sections is a base model update at every position
(`…_mupdBase`, for where only the state interpretation is at hand) and a model update. -/

section ForestOperations
variable [DecGS PROP K] [TemporalGS_gen Expr State Event Lv G]
  [StateInterp_gen Expr State Event PROP]
  [TemporalInterp_gen Expr State Event PROP]

theorem Th.terminate_mupdBase (n : Nat) (i : ThreadId) :
    Th.active (PROP := PROP) i ⊢ thKids i ∅ -∗ |=[n]=>m Th.done i := by
  rw [Th.active_unfold, Par.kids_unfold, Th.done_unfold, mupdBase_unfold]
  exact Model.OPreds.thread_terminate_mupd n i

/-- A thread without children trades its active handle for `Th.done i`. -/
theorem Th.terminate (E : CoPset) (i : ThreadId) :
    Th.active (PROP := PROP) i ⊢ thKids i ∅ -∗ |={E}=>m Th.done i := by
  iintro Ha H
  iapply mupd_of_base
  iintro %n
  iapply Th.terminate_mupdBase n i $$ Ha H

theorem Obl.new_mupdBase (n : Nat) (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (PROP := PROP) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |=[n]=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ := by
  rw [Par.kids_unfold, Par.bill_unfold, Obl.assigned_unfold, Obl.fuel_unfold, Wit.layer_unfold,
    Par.le_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_new_mupd n p K B ℓ μ

/-- A new obligation below `p`, at layer `ℓ` with fuel `μ`, added to the children and the bill of
`p`. -/
theorem Obl.new (E : CoPset) (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (PROP := PROP) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ := by
  iintro Hb Hp HB
  iapply mupd_of_base
  iintro %n
  iapply Obl.new_mupdBase n p K B ℓ μ $$ Hb Hp HB

theorem Obl.new_discharged_mupdBase (n : Nat) (ℓ : Layer) :
    ⊢ |=[n]=>m ∃ k : OblId, Obl.discharged (PROP := PROP) k ∗ Wit.layer k ℓ := by
  rw [Obl.discharged_unfold, Wit.layer_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_new_discharged_mupd n ℓ

/-- A new obligation, already discharged, with its witness at layer `ℓ`. -/
theorem Obl.new_discharged (E : CoPset) (ℓ : Layer) :
    ⊢ |={E}=>m ∃ k : OblId, Obl.discharged (PROP := PROP) k ∗ Wit.layer k ℓ := by
  iapply mupd_of_base
  iintro %n
  iapply Obl.new_discharged_mupdBase n ℓ

theorem Obl.move_mupdBase (n : Nat) (p₁ p₂ : Parent) (K₁ K₂ B₂ : OblIds) (k : OblId) (ℓ : Layer)
    (hk : k ∈ K₁) :
    Par.below (PROP := PROP) p₂ ℓ ⊢ Par.kids p₁ K₁ -∗ Par.kids p₂ K₂ -∗ Par.bill p₂ B₂ -∗
      Obl.fuel k ℓ 1 -∗ |=[n]=>m ⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗
        Par.kids p₂ (K₂.insert k) ∗ Par.bill p₂ (B₂.insert k) := by
  rw [Par.kids_unfold, Par.bill_unfold, Obl.fuel_unfold, Par.below_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_move_mupd n p₁ p₂ K₁ K₂ B₂ k ℓ hk

/-- With one unit of its fuel at layer `ℓ`, a child `k` of `p₁` moves to the children and the bill
of `p₂`. -/
theorem Obl.move (E : CoPset) (p₁ p₂ : Parent) (K₁ K₂ B₂ : OblIds) (k : OblId) (ℓ : Layer)
    (hk : k ∈ K₁) :
    Par.below (PROP := PROP) p₂ ℓ ⊢ Par.kids p₁ K₁ -∗ Par.kids p₂ K₂ -∗ Par.bill p₂ B₂ -∗
      Obl.fuel k ℓ 1 -∗ |={E}=>m ⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗
        Par.kids p₂ (K₂.insert k) ∗ Par.bill p₂ (B₂.insert k) := by
  iintro Hb H₁ H₂ HB Hf
  iapply mupd_of_base
  iintro %n
  iapply Obl.move_mupdBase n p₁ p₂ K₁ K₂ B₂ k ℓ hk $$ Hb H₁ H₂ HB Hf

theorem Obl.move_up_mupdBase (n : Nat) (p : Parent) (K B : OblIds) (k : OblId) (Kk : OblIds)
    (x : OblId) (hk : k ∈ K) (hx : x ∈ Kk) :
    Par.kids (PROP := PROP) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗
      |=[n]=>m ⌜x ∉ K⌝ ∗ Par.kids p (K.insert x) ∗ Par.bill p (B.insert x) ∗
        oblKids k (Kk.erase x) := by
  rw [Par.kids_unfold, Par.bill_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_move_up_mupd n p K B k Kk x hk hx

/-- A child `x` of the child `k` of `p` moves up to the children and the bill of `p`. -/
theorem Obl.move_up (E : CoPset) (p : Parent) (K B : OblIds) (k : OblId) (Kk : OblIds) (x : OblId)
    (hk : k ∈ K) (hx : x ∈ Kk) :
    Par.kids (PROP := PROP) p K ⊢ Par.bill p B -∗ oblKids k Kk -∗
      |={E}=>m ⌜x ∉ K⌝ ∗ Par.kids p (K.insert x) ∗ Par.bill p (B.insert x) ∗
        oblKids k (Kk.erase x) := by
  iintro Hp HB Hk
  iapply mupd_of_base
  iintro %n
  iapply Obl.move_up_mupdBase n p K B k Kk x hk hx $$ Hp HB Hk

theorem Fair.wit_alloc_mupdBase (n : Nat) (f : Idx) (e' : Nat) :
    Fair.granted (PROP := PROP) f e' ⊢ |=[n]=>m ∃ k e, ⌜e' ≤ e⌝ ∗ Fair.wit k f e := by
  rw [Fair.granted_unfold, Fair.wit_unfold, mupdBase_unfold]
  exact Model.OPreds.fair_alloc_mupd n f e'

/-- A new fairness witness of `f`, allocated after at least `e'` grants. -/
theorem Fair.wit_alloc (E : CoPset) (f : Idx) (e' : Nat) :
    Fair.granted (PROP := PROP) f e' ⊢ |={E}=>m ∃ k e, ⌜e' ≤ e⌝ ∗ Fair.wit k f e := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Fair.wit_alloc_mupdBase n f e' $$ H

/-! ## The bill of a thread -/

theorem Th.carriers_kids_subset_mupdBase (n : Nat) (i : ThreadId) (B K : OblIds) :
    Th.carriers (PROP := PROP) i B ⊢
      thKids i K -∗ |=[n]=>m ⌜K ⊆ B⌝ ∗ thCarriers i B ∗ thKids i K := by
  rw [Th.carriers_unfold, Par.kids_unfold, mupdBase_unfold]
  exact Model.OPreds.bill_kids_subset_mupd n i B K

theorem Th.carriers_kids_subset (E : CoPset) (i : ThreadId) (B K : OblIds) :
    Th.carriers (PROP := PROP) i B ⊢
      thKids i K -∗ |={E}=>m ⌜K ⊆ B⌝ ∗ thCarriers i B ∗ thKids i K := by
  iintro Hb Hk
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_kids_subset_mupdBase n i B K $$ Hb Hk

theorem Th.carriers_resync_mupdBase (n : Nat) (i : ThreadId) (B K : OblIds) :
    Th.carriers (PROP := PROP) i B ⊢ thKids i K -∗ |=[n]=>m thCarriers i K ∗ thKids i K := by
  rw [Th.carriers_unfold, Par.kids_unfold, mupdBase_unfold]
  exact Model.OPreds.bill_resync_mupd n i B K

/-- The bill of thread `i` becomes its children. -/
theorem Th.carriers_resync (E : CoPset) (i : ThreadId) (B K : OblIds) :
    Th.carriers (PROP := PROP) i B ⊢ thKids i K -∗ |={E}=>m thCarriers i K ∗ thKids i K := by
  iintro Hb Hk
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_resync_mupdBase n i B K $$ Hb Hk

theorem Th.carriers_erase_discharged_mupdBase (n : Nat) (i : ThreadId) (B : OblIds) (k : OblId) :
    Th.carriers (PROP := PROP) i B ⊢ Obl.discharged k -∗ |=[n]=>m thCarriers i (B.erase k) := by
  rw [Th.carriers_unfold, Obl.discharged_unfold, mupdBase_unfold]
  exact Model.OPreds.bill_erase_discharged_mupd n i B k

/-- A discharged obligation leaves the bill of thread `i`. -/
theorem Th.carriers_erase_discharged (E : CoPset) (i : ThreadId) (B : OblIds) (k : OblId) :
    Th.carriers (PROP := PROP) i B ⊢ Obl.discharged k -∗ |={E}=>m thCarriers i (B.erase k) := by
  iintro Hb Hd
  iapply mupd_of_base
  iintro %n
  iapply Th.carriers_erase_discharged_mupdBase n i B k $$ Hb Hd

theorem Obl.check_witness_mupdBase (n : Nat) (r : OblId) (ℓ : Layer) :
    Wit.layer (PROP := PROP) r ℓ ⊢ |=[n]=>m (Wit.cred r 0 ∨ Obl.discharged r) := by
  rw [Wit.layer_unfold, Wit.cred_unfold, Obl.discharged_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_check_witness_mupd n r ℓ

/-- The witness of `r` gets zero credits, or `r` is discharged. -/
theorem Obl.check_witness (E : CoPset) (r : OblId) (ℓ : Layer) :
    Wit.layer (PROP := PROP) r ℓ ⊢ |={E}=>m (Wit.cred r 0 ∨ Obl.discharged r) := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Obl.check_witness_mupdBase n r ℓ $$ H

/-! ## Discharge -/

theorem Obl.discharge_leaf_mupdBase (n : Nat) (p : Parent) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    Par.kids (PROP := PROP) p K ⊢ oblKids k ∅ -∗ Obl.assigned k 1 -∗
      |=[n]=>m Par.kids p (K.erase k) ∗ Obl.discharged k := by
  rw [Par.kids_unfold, Obl.assigned_unfold, Obl.discharged_unfold, mupdBase_unfold]
  exact Model.OPreds.obl_discharge_mupd n p K k hk

/-- A leaf `k` below `p`, with its whole assignment, is discharged and leaves the children of
`p`. -/
theorem Obl.discharge_leaf (E : CoPset) (p : Parent) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    Par.kids (PROP := PROP) p K ⊢ oblKids k ∅ -∗ Obl.assigned k 1 -∗
      |={E}=>m Par.kids p (K.erase k) ∗ Obl.discharged k := by
  iintro Hp Hk Ha
  iapply mupd_of_base
  iintro %n
  iapply Obl.discharge_leaf_mupdBase n p K k hk $$ Hp Hk Ha

theorem Obl.kids_rank_mupdBase (n : Nat) (S : OblIds) (kids : OblId → OblIds) :
    ([∗set] k ∈ S, (oblKids k (kids k) : PROP)) ⊢ |=[n]=>m
      ⌜∃ r : OblId → Fuel, ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x⌝ ∗
      [∗set] k ∈ S, oblKids k (kids k) := by
  rw [Par.kids_unfold, mupdBase_unfold]
  exact Model.OPreds.kids_rank_mupd n S kids

/-- A rank of the obligations of `S` that grows from parent to child. -/
theorem Obl.kids_rank (E : CoPset) (S : OblIds) (kids : OblId → OblIds) :
    ([∗set] k ∈ S, (oblKids k (kids k) : PROP)) ⊢ |={E}=>m
      ⌜∃ r : OblId → Fuel, ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x⌝ ∗
      [∗set] k ∈ S, oblKids k (kids k) := by
  iintro H
  iapply mupd_of_base
  iintro %n
  iapply Obl.kids_rank_mupdBase n S kids $$ H

end ForestOperations

/-! ## Physical steps -/

section Physical
variable [DecGS PROP K]

/-- A step of thread `i` at the moves `mv` burns one unit of fuel of each obligation of the bill
of `i`, gives one credit for each live witness in `R`, counts the grants among the counts `c`
handed in, and gives each fairness witness handed in its outcome. -/
theorem step_progress (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (B R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat) (P : PROP)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    thCarriers i B ⊢ Obl.fuels B 1 -∗ Wit.layers R -∗ Fair.counts c -∗ Fair.witnesses Rf -∗
      (thCarriers i B -∗ Wit.creds R -∗
        Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗ Fair.outcomes mv Rf ={∅}=∗ P) -∗
      mprog n tc crashed mv i P := by
  unfold Obl.fuels Wit.layers Wit.creds Fair.witnesses Fair.outcomes
  rw [Th.carriers_unfold, Obl.fuel_unfold, Wit.layer_unfold, Wit.cred_unfold,
    Obl.discharged_unfold, Fair.counts_unfold, Fair.wit_unfold, Fair.outcome_unfold, mprog_unfold]
  exact Model.OPreds.mprog_step_bill n tc crashed mv i B R Rf c P hc

/-- A crashed thread steps for free, but for the counts of the assumptions it grants. -/
theorem step_progress_crashed (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    {i : ThreadId} (hcr : crashed i) (B R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat)
    (P : PROP) (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    thCarriers i B ⊢ Wit.layers R -∗ Fair.counts c -∗ Fair.witnesses Rf -∗
      (thCarriers i ∅ -∗ Wit.creds R -∗
        Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗ Fair.outcomes mv Rf ={∅}=∗ P) -∗
      mprog n tc crashed mv i P := by
  unfold Wit.layers Wit.creds Fair.witnesses Fair.outcomes
  rw [Th.carriers_unfold, Wit.layer_unfold, Wit.cred_unfold, Obl.discharged_unfold,
    Fair.counts_unfold, Fair.wit_unfold, Fair.outcome_unfold, mprog_unfold]
  exact Model.OPreds.mprog_step_crashed n tc crashed mv hcr B R Rf c P hc

/-- `step_progress` for a step that grants no assumption, without counts and fairness
witnesses. -/
theorem step_progress_ungranted (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) (i : ThreadId) (B R : OblIds) (P : PROP)
    (hmv : GrantsOnly (fun _ => False) mv) :
    thCarriers i B ⊢ Obl.fuels B 1 -∗ Wit.layers R -∗
      (thCarriers i B -∗ Wit.creds R ={∅}=∗ P) -∗ mprog n tc crashed mv i P := by
  iintro HB HF HR H
  iapply fupd_mprog
  imod Fair.counts_none (PROP := PROP) (Idx := Idx) with Hc
  imodintro
  iapply step_progress n tc crashed mv i B R ∅ (fun _ => none) P (hmv.mono fun _ => False.elim)
    $$ HB HF HR Hc [] [H]
  · iunfold Fair.witnesses
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  · iintro HB HC - -
    iapply H $$ HB HC

/-- A crashed thread steps for free. -/
theorem step_progress_crashed_ungranted (n tc : Nat) (crashed : ThreadId → Prop)
    (mv : Idx → CounterMove) {i : ThreadId} (hcr : crashed i) (B R : OblIds) (P : PROP)
    (hmv : GrantsOnly (fun _ => False) mv) :
    thCarriers i B ⊢ Wit.layers R -∗ (thCarriers i ∅ -∗ Wit.creds R ={∅}=∗ P) -∗
      mprog n tc crashed mv i P := by
  iintro HB HR H
  iapply fupd_mprog
  imod Fair.counts_none (PROP := PROP) (Idx := Idx) with Hc
  imodintro
  iapply step_progress_crashed n tc crashed mv hcr B R ∅ (fun _ => none) P
    (hmv.mono fun _ => False.elim) $$ HB HR Hc [] [H]
  · iunfold Fair.witnesses
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  · iintro HB HC - -
    iapply H $$ HB HC

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and changes the crash map from `crashed₁` to
`crashed₂`. -/
theorem step_physical (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : PROP)
    (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr₁ : ∀ j, tc₁ ≤ j → ¬crashed₁ j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) ={∅}=∗
      |=[n₂]=>m Th.nodes tc₂ (fun j => ¬crashed₁ j ∧ crashed₂ j) ∗
        (Th.nodes tc₂ (fun j => crashed₁ j ∧ ¬crashed₂ j) -∗ P)) ⊢
      mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  dsimp only [Th.nodes]
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold, mupdBase_unfold, mphys_unfold]
  exact Model.OPreds.mphys_step_kids n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P hn htc hcr₁

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and keeps the crash map. -/
theorem step_fork (n₁ n₂ tc₁ tc₂ : Nat) (crashed : ThreadId → Prop) (P : PROP) (hn : n₁ ≤ n₂)
    (htc : tc₁ ≤ tc₂) (hcr : ∀ j, tc₁ ≤ j → ¬crashed j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁), thActive j ∗ thKids j ∅ ∗ thCarriers j ∅)
      ={∅}=∗ |=[n₂]=>m P) ⊢ mphys n₁ n₂ tc₁ tc₂ crashed crashed P := by
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold, mupdBase_unfold, mphys_unfold]
  exact Model.OPreds.mphys_step_fork n₁ n₂ tc₁ tc₂ crashed P hn htc hcr

end Physical

/-! ## Running the model (for adequacy)

The predicates of new threads, and the model updates and rounds against `Model.modelInterp`. -/

section Adequacy

/-- New threads `tc, …, tc + m - 1`: each gets its bill, and its running handle and children
predicate if it is not crashed. -/
theorem Th.alloc_threads (Ω : Model.Obligations) (tc m : Nat) (crashed : ThreadId → Prop) :
    Model.oforest Ω tc crashed ⊢@{PROP} |==> (Model.oforest Ω (tc + m) crashed ∗
      [∗list] j ∈ List.range' tc m,
        (⌜¬crashed j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) := by
  rw [Th.active_unfold, Par.kids_unfold, Th.carriers_unfold]
  exact Model.OPreds.thKids_alloc_threads Ω tc m crashed

theorem Fair.counts_of_ofair (c : FunMap Idx Nat) :
    Model.OFair.counts c ⊢@{PROP} Fair.counts c := by
  rw [Fair.counts_unfold]

variable [DecGS PROP K]

/-- `Model.mupd_run` through the interface. -/
theorem mupdBase_modelInterp_run (n : Nat) (γ : ThreadId → Fuel → Fuel)
    (hγ : Model.OWitInvLbMonoFair γ) (δ : Idx → Nat) (P : PROP) :
    (|=[n]=>m P) ⊢ ∀ (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations)
      (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)) (tc : Nat)
      (crashed : ThreadId → Prop), ⌜Model.OWitInvLb γ Ω W ∧ Model.FairInvLb δ FW⌝ →
        Model.modelInterp g v Ω W FW n tc crashed ={∅}=∗
        P ∗ ∃ g' v' Ω' W' FW',
          ⌜Model.Obligations.le Ω Ω' ∧ Model.OWitInvLb γ Ω' W' ∧ Model.FairInvLb δ FW'⌝ ∗
          Model.modelInterp (g ++ g') (v + v') Ω' W' FW' n tc crashed := by
  rw [mupdBase_unfold]
  exact Model.mupd_run n γ hγ δ P

theorem mupdBase_read (n : Nat) (P : PROP) :
    (∀ (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations) (W : Model.Witnesses)
      (FW : FairWitMap (Idx × Model.FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      Model.modelInterp g v Ω W FW n tc crashed -∗ Model.modelInterp g v Ω W FW n tc crashed ∗ P) ⊢
      |=[n]=>m P := by
  rw [mupdBase_unfold]
  exact Model.mupd_read n P

omit [DecGS PROP K] in
open Iris.Std LawfulPartialMap in
theorem Obl.assigned_modelInterp_lookup (k : OblId) (q : Qp) (g : List Model.MEvent) (v : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Obl.assigned (PROP := PROP) k q ∗ Model.modelInterp g v Ω W FW n tc crashed ⊢
      ⌜∃ a t, get? Ω k = some (Model.Obligation.assigned a t)⌝ := by
  rw [Obl.assigned_unfold]
  unfold Model.OPreds.oblAssigned Model.modelInterp
  iintro ⟨⟨-, Ha⟩, -, Hs, -⟩
  iapply Model.osat_lookup_assigned Ω k _
  iframe Hs Ha

omit [DecGS PROP K] in
open Iris.Std LawfulPartialMap in
theorem Obl.discharged_modelInterp_lookup (k : OblId) (g : List Model.MEvent) (v : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Obl.discharged (PROP := PROP) k ∗ Model.modelInterp g v Ω W FW n tc crashed ⊢
      ⌜get? Ω k = some Model.Obligation.discharged⌝ := by
  rw [Obl.discharged_unfold]
  unfold Model.OPreds.oblDischarged Model.modelInterp
  iintro ⟨⟨-, Hd⟩, -, Hs, -⟩
  iapply Model.osat_lookup_discharged Ω k
  iframe Hs Hd

/-- `Model.mprog_run` through the interface. -/
theorem mprog_modelInterp_run (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (δ₁ δ₂ : Idx → Nat) (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f)) (P : PROP) :
    mprog n tc crashed mv i P ⊢ ∀ (g : List Model.MEvent) (v : Nat) (Ω₁ : Model.Obligations)
      (W₁ : Model.Witnesses) (FW₁ : FairWitMap (Idx × Model.FairWitness)),
      ⌜Model.FairInvLb δ₁ FW₁⌝ → Model.modelInterp g v Ω₁ W₁ FW₁ n tc crashed ={∅}=∗
        ∃ Ω₂, ⌜Model.Obligations.CondProgress (Model.Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
        ∀ W₂, ⌜Model.Witnesses.CondProgress Model.Witness.CondAssigned W₁ W₂ ∧
          Model.OWitInvFair Ω₂ W₂⌝ ={∅}=∗ ∃ FW₂, ⌜Model.FairInvLb δ₂ FW₂⌝ ∗
          Model.modelInterp (g ++ [(n, Ω₂)]) (v + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P := by
  rw [mprog_unfold]
  exact Model.mprog_run n tc crashed mv i δ₁ δ₂ hδ P

/-- The physical round against the model: the definition of `mphys`. -/
theorem mphys_modelInterp (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P : PROP) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢
      ∀ (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations)
      (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)),
      Model.modelInterp g v Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
        Model.modelInterp (g ++ [(n₂, Ω)]) (v + 1) Ω W FW n₂ tc₂ crashed₁ ∗
        |=[n₂]=>m Model.mcrash n₂ tc₂ crashed₁ crashed₂ P := by
  rw [mphys_unfold, mupdBase_unfold]
  exact .rfl

/-- `Model.mphys_run` through the interface. -/
theorem mphys_modelInterp_run (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (γ : ThreadId → Fuel → Fuel) (hγ : Model.OWitInvLbMonoFair γ) (δ : Idx → Nat)
    (P : PROP) :
    mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P ⊢
      ∀ (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations)
      (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)),
      ⌜Model.OWitInvLb γ Ω W ∧ Model.FairInvLb δ FW⌝ →
        Model.modelInterp g v Ω W FW n₁ tc₁ crashed₁ ={∅}=∗
        P ∗ ∃ g' v' Ω' W' FW',
          ⌜Model.Obligations.le Ω Ω' ∧ Model.OWitInvLb γ Ω' W' ∧ Model.FairInvLb δ FW'⌝ ∗
          Model.modelInterp (g ++ g') (v + v') Ω' W' FW' n₂ tc₂ crashed₂ := by
  rw [mphys_unfold]
  exact Model.mphys_run n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ γ hγ δ P

variable [TemporalGS_gen Expr State Event Lv G] [StateInterp_gen Expr State Event PROP]
  [TemporalInterp_gen Expr State Event PROP]

/-- Running a model update against the model at any view, which it keeps. -/
theorem mupd_modelInterp_run (γ : ThreadId → Fuel → Fuel) (hγ : Model.OWitInvLbMonoFair γ)
    (δ : Idx → Nat) (E₁ E₂ : CoPset) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations)
    (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) (P : PROP) (hLb : Model.OWitInvLb γ Ω W)
    (hFLb : Model.FairInvLb δ FW) :
    (|={E₁,E₂}=>m P) ⊢
      historyTInterp h n σ tp -∗ Model.modelInterp g v Ω W FW n tc crashed ={E₁,E₂}=∗
      P ∗ historyTInterp h n σ tp ∗ ∃ g' v' Ω' W' FW',
        ⌜Model.Obligations.le Ω Ω' ∧ Model.OWitInvLb γ Ω' W' ∧ Model.FairInvLb δ FW'⌝ ∗
        Model.modelInterp (g ++ g') (v + v') Ω' W' FW' n tc crashed := by
  unfold mupd mupdFancy
  rw [mupdBase_unfold]
  iintro HP HT HM
  imod HP $$ %h %n %σ %tp HT with HP
  imod Model.mupd_run n γ hγ δ _ $$ HP %g %v %Ω %W %FW %tc %crashed
    %⟨hLb, hFLb⟩ HM with ⟨HP, %g', %v', %Ω', %W', %FW', %hle, HM⟩
  imod HP with ⟨HT, HP⟩
  imodintro
  iframe HP HT
  iexists g', v', Ω', W', FW'
  iframe HM
  ipureintro
  exact hle

end Adequacy

end Rules

/-! ## Adequacy bridges (run step)

A terminated thread owns no obligation, nor does a crashed thread. -/

section AdequacyRunStep

open Iris.Std LawfulPartialMap

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type}
  [ModelGS_gen Idx G]

theorem Th.done_modelInterp_not_owner (i : ThreadId) (g : List Model.MEvent) (v : Nat)
    (Ω : Model.Obligations) (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness))
    (n tc : Nat) (crashed : ThreadId → Prop) :
    Th.done i ∗ Model.modelInterp g v Ω W FW n tc crashed ⊢@{PROP}
      ⌜∀ k fu, get? Ω k ≠ some (.assigned fu i)⌝ := by
  rw [Th.done_unfold]
  unfold Model.modelInterp Model.OPreds.thDone
  iintro ⟨Hd, -, -, Hf, -, -⟩
  icases Model.oforest_done_owned Ω tc i $$ [$Hf $Hd] with %h
  ipureintro
  intro k fu hk
  exact h k (Model.Obligations.ownerOf_eq hk)

theorem modelInterp_not_owner_of_crashed {crashed : ThreadId → Prop} {i : ThreadId}
    (hcr : crashed i)
    {tc : Nat} (hi : i < tc) (g : List Model.MEvent) (v : Nat) (Ω : Model.Obligations)
    (W : Model.Witnesses) (FW : FairWitMap (Idx × Model.FairWitness)) (n : Nat) :
    Model.modelInterp g v Ω W FW n tc crashed ⊢@{PROP}
      ⌜∀ k fu, get? Ω k ≠ some (.assigned fu i)⌝ := by
  unfold Model.modelInterp
  iintro ⟨-, -, Hf, -, -⟩
  icases Model.oforest_crashed_owned Ω tc $$ Hf with %h
  ipureintro
  intro k fu hk
  exact h i hcr hi k (Model.Obligations.ownerOf_eq hk)

end AdequacyRunStep

end Lantana
