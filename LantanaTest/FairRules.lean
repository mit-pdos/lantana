/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the interface of fairness witnesses (`Fair.*`): a count out of the initial counts
and back, the allocation of a witness, with and without the count of its assumption, the
package of a witness made twice from its handle, and steps run against the model with
`mprog_modelInterp_run`: at a drop the witness allocated at the count the thread holds gets a
credit, which `Fair.fuels_decr` spends; at a reset the count comes back incremented and the
witness learns the grant; at a stay nothing changes; a step that names two witnesses gives each
its outcome. -/

namespace LantanaTest.FairRules

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Lantana.Model
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure

section Counts

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [DecidableEq Idx]

/-- The count of `f` out of the initial counts, and back. -/
example (f : Idx) :
    Fair.counts (fun (_ : Idx) => some 0) ⊢@{IProp GF}
      Fair.count f 0 ∗ (Fair.count f 0 -∗ Fair.counts fun (_ : Idx) => some 0) := by
  iintro Hc
  icases (Fair.counts_delete (c := fun _ => some 0) (f := f) rfl).1 $$ Hc with ⟨Hf, Hc⟩
  iframe Hf
  iintro Hf
  have hback : ∀ g, (insert (delete (fun _ => some 0 : FunMap Idx Nat) f) f 0 : FunMap Idx Nat) g =
      some 0 := fun g => by
    by_cases hg : f = g <;> simp [FunMap.insert_apply, FunMap.delete_apply, hg]
  iapply Fair.counts_congr hback
  iapply (Fair.counts_insert (by simp [FunMap.delete_apply])).2
  iframe Hf Hc

/-- The count of `f` contradicts more grants of `f`. -/
example (f : Idx) (e : Nat) : Fair.count f e ∗ Fair.granted f (e + 2) ⊢@{IProp GF} False :=
  Fair.count_granted_false (by omega)

end Counts

section Alloc

variable {Expr State Event : Type} {GF : WorldSig} {Idx : Type} [InvGS GF]
  [ModelGS Idx GF.G]
variable [TemporalGS Expr State Event GF.I GF.G] [StateInterp Expr State Event (IProp GF)]
  [TemporalInterp Expr State Event (IProp GF)]

/-- A thread that holds the count `e` of `f` allocates a witness of `f`: at exactly `e`. -/
example (E : CoPset) (f : Idx) (e : Nat) :
    Fair.count (PROP := IProp GF) f e ⊢ |={E}=>m ∃ k, Fair.count f e ∗ Fair.wit k f e :=
  Fair.wit_alloc_of_count E f e

/-- Without the count, a witness of `f` at some count, and its package. -/
example (E : CoPset) (f : Idx) :
    ⊢@{IProp GF} |={E}=>m ∃ k e α, Fair.wit k f e ∗ Fair.fuels k α ∅ := by
  imod Fair.granted_zero (PROP := IProp GF) f with #Hg
  imod Fair.wit_alloc E f 0 $$ Hg with ⟨%k, %e, -, #Hw⟩
  icases Fair.fuels_init k f e $$ Hw with ⟨%α, HF⟩
  imodintro
  iexists k, e, α
  iframe Hw HF

end Alloc

section Package

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G]

/-- The handle of a witness gives its package as often as needed. -/
example (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit (PROP := IProp GF) k f e ⊢ (∃ α, Fair.fuels k α ∅) ∗ ∃ α, Fair.fuels k α ∅ := by
  iintro #Hw
  isplitl
  · iapply Fair.fuels_init k f e $$ Hw
  · iapply Fair.fuels_init k f e $$ Hw

end Package

section Steps

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G]

/-- The progress round of thread `i` run against the model from `(h, a, Ω₁, W₁)`: for the
witnesses that the environment chooses, the model at fairness witnesses above `δ₂`, and `Q`. -/
noncomputable def runProgress (n tc : Nat) (crashed : ThreadId → Prop) (i : ThreadId)
    (δ₂ : Idx → Nat) (h : List MEvent) (a : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
    (Q : IProp GF) : IProp GF :=
  iprop(∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
    ∀ W₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧ OWitInvFair Ω₂ W₂⌝ ={∅}=∗
      ∃ FW₂, ⌜FairInvLb δ₂ FW₂⌝ ∗
        modelInterp (h ++ [(n, Ω₂)]) (a + 1) Ω₂ W₂ FW₂ n tc crashed ∗ Q)

/-- A progress round at the moves `mv`, run against the model. -/
theorem runProgress_of_mprog {n tc : Nat} {crashed : ThreadId → Prop} {mv : Idx → CounterMove}
    {i : ThreadId} {δ₁ δ₂ : Idx → Nat} (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f)) {h : List MEvent}
    {a : Nat} {Ω₁ : Obligations} {W₁ : Witnesses} {FW₁ : FairWitMap (Idx × FairWitness)}
    (hFW : FairInvLb δ₁ FW₁) (Q : IProp GF) :
    Lantana.mprog n tc crashed mv i Q ∗ modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁ Q := by
  iintro ⟨H, HM⟩
  unfold runProgress
  iapply mprog_modelInterp_run n tc crashed mv i δ₁ δ₂ hδ Q $$ H %h %a %Ω₁ %W₁ %FW₁ %hFW HM

variable [DecidableEq Idx]
variable (n tc : Nat) (crashed : ThreadId → Prop) (i : ThreadId) (h : List MEvent) (a : Nat)
  (Ω₁ : Obligations) (W₁ : Witnesses) (FW₁ : FairWitMap (Idx × FairWitness))

/-- A step that drops every assumption, presenting the count `e` of `f` and the witness `k` of
`f` allocated at `e`: the witness gets a credit, which `Fair.fuels_decr` spends. -/
example (f : Idx) (e : Nat) (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure))
    (δ₁ δ₂ : Idx → Nat) (hδ : ∀ g, δ₂ g < δ₁ g) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗ Fair.fuels k α F ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{IProp GF}
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁ iprop(thCarriers i ∅ ∗ Fair.count f e ∗
        ∃ α₀, ⌜α₀ < α⌝ ∗ Fair.fuels k α₀ F ∗ [∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2) := by
  iintro ⟨HB, Hc, #Hw, HF, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .drop) hδ hFW
  iframe HM
  ihave Hc := (Fair.counts_singleton f e).2 $$ Hc
  iapply step_progress n tc crashed (fun _ => .drop) i ∅ ∅ {k} (insert ∅ f e) _
    (fun _ h => nomatch h) $$ HB [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply Fair.witnesses_singleton $$ Hw
  iintro HB - Hc HO
  icases (Fair.counts_singleton_grants (PROP := IProp GF) (fun _ => .drop) f e).1 $$ Hc with Hc
  simp only [CounterMove.grants_drop, Nat.add_zero]
  icases Fair.outcomes_singleton _ k f e $$ Hw HO with HO
  icases Fair.count_outcome_drop f e k $$ [$Hc $HO] with ⟨Hc, H1⟩
  imod Fair.fuels_decr k α F $$ HF H1 with ⟨%α₀, %hα, HF, HC⟩
  imodintro
  iframe HB Hc
  iexists α₀
  iframe HF HC
  ipureintro
  exact hα

/-- A step that grants `f` alone, presenting the count `e` of `f` and the witness `k` of `f`
allocated at `e`: the count comes back as `e + 1`, and the witness learns the grant. -/
example (mv : Idx → CounterMove) (f : Idx) (e : Nat) (k : FairWitId)
    (hf : mv f = .reset) (honly : GrantsOnly (· = f) mv) (δ₁ δ₂ : Idx → Nat)
    (hδ : ∀ g, (mv g).Rel (δ₁ g) (δ₂ g)) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{IProp GF}
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁
        iprop(thCarriers i ∅ ∗ Fair.count f (e + 1) ∗ Fair.granted f (e + 1)) := by
  iintro ⟨HB, Hc, #Hw, HM⟩
  iapply runProgress_of_mprog hδ hFW
  iframe HM
  ihave Hc := (Fair.counts_singleton f e).2 $$ Hc
  iapply mprog_step_fair
  imodintro
  iexists ∅
  iframe HB
  isplitr
  · iapply Obl.fuels_empty
  iexists ∅, {k}, insert ∅ f e
  iframe Hc
  isplitr
  · ipureintro
    exact Fair.grantsOnly_singleton_iff.2 honly
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro ⟨HB, -, Hc, HO⟩
  icases (Fair.counts_singleton_grants (PROP := IProp GF) mv f e).1 $$ Hc with Hc
  icases Fair.outcomes_singleton mv k f e $$ Hw HO with HO
  rw [hf, CounterMove.grants_reset]
  imodintro
  iframe HB Hc HO

/-- A step that moves no assumption, presenting the count `e` of `f` and the witness `k` of `f`:
the count comes back unchanged, and the witness gets nothing. -/
example (f : Idx) (e : Nat) (k : FairWitId) (δ₁ δ₂ : Idx → Nat)
    (hδ : ∀ g, δ₂ g ≤ δ₁ g)
    (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{IProp GF}
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁ iprop(thCarriers i ∅ ∗ Fair.count f e) := by
  iintro ⟨HB, Hc, #Hw, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .stay) hδ hFW
  iframe HM
  ihave Hc := (Fair.counts_singleton f e).2 $$ Hc
  iapply step_progress n tc crashed (fun _ => .stay) i ∅ ∅ {k} (insert ∅ f e) _
    (fun _ h => nomatch h) $$ HB [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply Fair.witnesses_singleton $$ Hw
  iintro HB - Hc -
  icases (Fair.counts_singleton_grants (PROP := IProp GF) (fun _ => .stay) f e).1 $$ Hc with Hc
  simp only [CounterMove.grants_stay, Nat.add_zero]
  imodintro
  iframe HB Hc

/-- A step that drops every assumption, naming two witnesses `k₁` of `f₁` and `k₂` of `f₂`
without their counts: each gets a credit or the next grant of its assumption. -/
example (f₁ f₂ : Idx) (e₁ e₂ : Nat) (k₁ k₂ : FairWitId) (hk : k₁ ≠ k₂) (δ₁ δ₂ : Idx → Nat)
    (hδ : ∀ g, δ₂ g < δ₁ g) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.wit k₁ f₁ e₁ ∗ Fair.wit k₂ f₂ e₂ ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{IProp GF}
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁ iprop(thCarriers i ∅ ∗
        Fair.outcome k₁ f₁ e₁ .drop ∗ Fair.outcome k₂ f₂ e₂ .drop) := by
  iintro ⟨HB, #Hw₁, #Hw₂, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .drop) hδ hFW
  iframe HM
  iapply Lantana.fupd_mprog
  imod Fair.counts_none (PROP := IProp GF) (Idx := Idx) with Hc
  imodintro
  iapply step_progress n tc crashed (fun _ => .drop) i ∅ ∅ {k₁, k₂} (fun _ => none) _
    (fun _ h => nomatch h) $$ HB [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iunfold Fair.witnesses
    rw [show ({k₁, k₂} : FairWitIds) = ({k₂} : FairWitIds).insert k₁ from rfl,
      insert_eq_singleton_union_extTreeSet]
    iapply (BigSepS.bigSepS_union fun x ⟨h₁, h₂⟩ =>
      hk ((LawfulSet.mem_singleton.mp h₁).symm.trans (LawfulSet.mem_singleton.mp h₂))).mpr
    iapply (sep_congr BigSepS.bigSepS_singleton BigSepS.bigSepS_singleton).mpr
    isplitl
    · iexists f₁, e₁
      iexact Hw₁
    · iexists f₂, e₂
      iexact Hw₂
  iintro HB - - HO
  icases Fair.outcomes_delete (by simp) _ f₁ e₁ $$ Hw₁ HO with ⟨HO₁, HO⟩
  icases Fair.outcomes_delete (by simp [hk]) _ f₂ e₂ $$ Hw₂ HO with ⟨HO₂, -⟩
  imodintro
  iframe HB HO₁ HO₂

end Steps

/-! The rules depend only on the standard axioms. -/

/--
info: 'Lantana.Fair.wit_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.wit_alloc

/--
info: 'Lantana.Fair.counts_delete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.counts_delete

/--
info: 'Lantana.step_progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_progress

/--
info: 'Lantana.step_progress_crashed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_progress_crashed

/--
info: 'Lantana.mprog_step_fair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mprog_step_fair

/--
info: 'Lantana.mprog_step_crashed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mprog_step_crashed

/--
info: 'Lantana.mprog_step_crashed_fair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mprog_step_crashed_fair

/--
info: 'Lantana.mphys_step_crash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mphys_step_crash

end LantanaTest.FairRules
