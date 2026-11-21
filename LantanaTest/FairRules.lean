/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the interface of fairness witnesses (`Fair.*`): the allocation of a witness, with
and without the count of its assumption, and one step under each move, run against the model
with `mprog_modelInterp_run`: at a drop the witness allocated at the count the thread holds gets
a credit, which `Fair.fuels_decr` spends; at a reset the count comes back incremented and the
witness learns the grant; at a stay nothing changes. -/

namespace LantanaTest.FairRules

open Iris Iris.BI Iris.ProofMode Lantana Lantana.Model
open Fairness.FairnessAssumption (CounterMove)
open scoped Lantana.Measure

section Alloc

variable {Expr State : Type} {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]
variable [TemporalGS Expr State GF] [StateInterp Expr State GF] [TemporalInterp Expr State GF]

/-- A thread that holds the count `e` of `f` allocates a witness of `f`: at exactly `e`. -/
example (E : CoPset) (f : Idx) (e : Nat) :
    Fair.count (GF := GF) f e ⊢
      |={E}=>m ∃ k α, Fair.count f e ∗ Fair.wit k f e ∗ Fair.fuels k α ∅ := by
  iintro Hc
  ihave #Hg := Fair.counts_granted (Fair.single_self f e) $$ Hc
  imod Fair.alloc (Expr := Expr) (State := State) E f e $$ Hg
    with ⟨%k, %e', %α, %he, #Hw, HF⟩
  icases Fair.wit_counts_le (Fair.single_self f e) $$ [$Hw $Hc] with %hle
  obtain rfl : e' = e := Nat.le_antisymm hle he
  imodintro
  iexists k, α
  iframe Hc Hw HF

/-- Without the count, a witness of `f` at some count. -/
example (E : CoPset) (f : Idx) :
    ⊢@{IProp GF} |={E}=>m ∃ k e α, Fair.wit k f e ∗ Fair.fuels k α ∅ := by
  imod Fair.granted_zero (GF := GF) f with #Hg
  imod Fair.alloc (Expr := Expr) (State := State) E f 0 $$ Hg
    with ⟨%k, %e, %α, -, #Hw, HF⟩
  imodintro
  iexists k, e, α
  iframe Hw HF

end Alloc

section Steps

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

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
    {a : Nat} {Ω₁ : Obligations} {W₁ : Witnesses} {FW₁ : OidMap (Idx × FairWitness)}
    (hFW : FairInvLb δ₁ FW₁) (Q : IProp GF) :
    Lantana.mprog n tc crashed mv i Q ∗ modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁ Q := by
  iintro ⟨H, HM⟩
  unfold runProgress
  iapply mprog_modelInterp_run n tc crashed mv i δ₁ δ₂ hδ Q $$ H %h %a %Ω₁ %W₁ %FW₁ %hFW HM

variable (n tc : Nat) (crashed : ThreadId → Prop) (i : ThreadId) (h : List MEvent) (a : Nat)
  (Ω₁ : Obligations) (W₁ : Witnesses) (FW₁ : OidMap (Idx × FairWitness))

/-- A step that drops every assumption, presenting the count `e` of `f` and the witness `k` of
`f` allocated at `e`: the witness gets a credit, which `Fair.fuels_decr` spends. -/
example (f : Idx) (e : Nat) (k : Oid) (α : Fuel) (F : OidMap (Layer × Measure))
    (δ₁ δ₂ : Idx → Nat) (hδ : ∀ g, δ₂ g < δ₁ g) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗ Fair.fuels k α F ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{IProp GF}
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁ iprop(thCarriers i ∅ ∗ Fair.count f e ∗
        ∃ α₀, ⌜α₀ < α⌝ ∗ Fair.fuels k α₀ F ∗ [∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2) := by
  iintro ⟨HB, Hc, #Hw, HF, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .drop) hδ hFW
  iframe HM
  iapply step_progress n tc crashed (fun _ => .drop) i ∅ ∅ {k} (Fair.single f e) _
    (fun _ h => nomatch h) $$ HB [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply BigSepS.bigSepS_singleton.2
    iexists f, e
    iexact Hw
  iintro HB - Hc HO
  icases (Fair.counts_map_single (GF := GF) (fun _ => .drop) f e).mp $$ Hc with Hc
  rw [show (if CounterMove.drop = .reset then e + 1 else e) = e from rfl]
  icases BigSepS.bigSepS_singleton.1 $$ HO with ⟨%f', %e', #Hw', HO⟩
  icases Fair.wit_agree k f f' e e' $$ Hw Hw' with %⟨rfl, rfl⟩
  icases HO with (H1 | #Hg)
  · imod Fair.fuels_decr k α F $$ HF H1 with ⟨%α₀, %hα, HF, HC⟩
    imodintro
    iframe HB Hc
    iexists α₀
    iframe HF HC
    ipureintro
    exact hα
  · iexfalso
    iapply Fair.count_granted_succ_false f e $$ [$Hc $Hg]

/-- A step that grants `f` alone, presenting the count `e` of `f` and the witness `k` of `f`
allocated at `e`: the count comes back as `e + 1`, and the witness learns the grant. -/
example (mv : Idx → CounterMove) (f : Idx) (e : Nat) (k : Oid) (hf : mv f = .reset)
    (honly : ∀ g, mv g = .reset → g = f) (δ₁ δ₂ : Idx → Nat)
    (hδ : ∀ g, (mv g).Rel (δ₁ g) (δ₂ g)) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{IProp GF}
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁
        iprop(thCarriers i ∅ ∗ Fair.count f (e + 1) ∗ Fair.granted f (e + 1)) := by
  iintro ⟨HB, Hc, #Hw, HM⟩
  iapply runProgress_of_mprog hδ hFW
  iframe HM
  iapply step_progress n tc crashed mv i ∅ ∅ {k} (Fair.single f e) _
    (Fair.single_isSome_iff.mpr honly) $$ HB [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply BigSepS.bigSepS_singleton.2
    iexists f, e
    iexact Hw
  iintro HB - Hc HO
  icases (Fair.counts_map_single (GF := GF) mv f e).mp $$ Hc with Hc
  icases BigSepS.bigSepS_singleton.1 $$ HO with ⟨%f', %e', #Hw', HO⟩
  icases Fair.wit_agree k f f' e e' $$ Hw Hw' with %⟨rfl, rfl⟩
  have he : (if mv f = .reset then e + 1 else e) = e + 1 := by simp [hf]
  rw [he, hf]
  imodintro
  iframe HB Hc HO

/-- A step that moves no assumption, presenting the count `e` of `f` and the witness `k` of `f`:
the count comes back unchanged, and the witness gets nothing. -/
example (f : Idx) (e : Nat) (k : Oid) (δ₁ δ₂ : Idx → Nat) (hδ : ∀ g, δ₂ g ≤ δ₁ g)
    (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{IProp GF}
      |={∅}=> runProgress n tc crashed i δ₂ h a Ω₁ W₁ iprop(thCarriers i ∅ ∗ Fair.count f e) := by
  iintro ⟨HB, Hc, #Hw, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .stay) hδ hFW
  iframe HM
  iapply step_progress n tc crashed (fun _ => .stay) i ∅ ∅ {k} (Fair.single f e) _
    (fun _ h => nomatch h) $$ HB [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply BigSepS.bigSepS_singleton.2
    iexists f, e
    iexact Hw
  iintro HB - Hc -
  icases (Fair.counts_map_single (GF := GF) (fun _ => .stay) f e).mp $$ Hc with Hc
  rw [show (if CounterMove.stay = .reset then e + 1 else e) = e from rfl]
  imodintro
  iframe HB Hc

end Steps

/-! The rules depend only on the standard axioms. -/

/--
info: 'Lantana.Fair.alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.alloc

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

end LantanaTest.FairRules
