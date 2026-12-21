/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.Obligations.ForestRules
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the rules of the obligation forest

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, under any bound at any
decoder: a count out of the initial counts and back; the allocation of a fairness witness with
and without the count of its assumption, its package made twice from its handle; steps run
against the model with `Model.mprog_run`: at a drop the witness gets a credit, at a reset the
count comes back incremented and the witness learns the grant, at a stay nothing changes, and a
step that names two witnesses gives each its outcome. Last, the rounds of a step under a masked
update. See `Lantana/ProgramLogic/Obligations/Forest.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Obligations.Forest

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure
open LantanaTest.ProgramLogic.TraceCells (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

section Counts

/-- The count of `f` out of the initial counts, and back. -/
example (f : Nat) :
    Fair.counts (fun (_ : Nat) => some 0) ⊢@{iProp Base GF}
      Fair.count f 0 ∗ (Fair.count f 0 -∗ Fair.counts fun (_ : Nat) => some 0) := by
  iintro Hc
  icases (Fair.counts_delete (c := fun _ => some 0) (f := f) rfl).1 $$ Hc with ⟨Hf, Hc⟩
  iframe Hf
  iintro Hf
  have hback : ∀ g, (insert (delete (fun _ => some 0 : FunMap Nat Nat) f) f 0 : FunMap Nat Nat) g =
      some 0 := fun g => by
    by_cases hg : f = g <;> simp [FunMap.insert_apply, FunMap.delete_apply, hg]
  iapply Fair.counts_congr hback
  iapply (Fair.counts_insert (by simp [FunMap.delete_apply])).2
  iframe Hf Hc

/-- The count of `f` contradicts more grants of `f`. -/
example (f : Nat) (e : Nat) : Fair.count f e ∗ Fair.granted f (e + 2) ⊢@{iProp Base GF} False :=
  Fair.count_granted_false (by omega)

end Counts

section Alloc

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]

/-- A thread that holds the count `e` of `f` allocates a witness of `f` at exactly `e`. -/
example (E : NSet Name) (f : Nat) (e : Nat) :
    (Fair.count f e : iProp Base GF) ⊢ mupd β d E E iprop(∃ k, Fair.count f e ∗ Fair.wit k f e) :=
  Fair.wit_alloc_of_count E f e

/-- Without the count, a witness of `f` at some count, and its package; no grant is owned with no
update. -/
example (E : NSet Name) (f : Nat) :
    ⊢@{iProp Base GF} mupd β d E E iprop(∃ k e α, Fair.wit k f e ∗ Fair.fuels k α ∅) := by
  ihave #Hg := Fair.granted_zero (B := Base) (GF := GF) f
  imod Fair.wit_alloc E f 0 $$ Hg with ⟨%k, %e, -, #Hw⟩
  icases Fair.fuels_init k f e $$ Hw with ⟨%α, HF⟩
  imodintro
  iexists k, e, α
  iframe Hw HF

end Alloc

section Package

/-- The handle of a witness gives its package as often as needed. -/
example (k : FairWitId) (f : Nat) (e : Nat) :
    (Fair.wit k f e : iProp Base GF) ⊢ (∃ α, Fair.fuels k α ∅) ∗ ∃ α, Fair.fuels k α ∅ := by
  iintro #Hw
  isplitl
  · iapply Fair.fuels_init k f e $$ Hw
  · iapply Fair.fuels_init k f e $$ Hw

end Package

section Steps

variable {U : Type 3 → Type 3} [InvIn GF U]

/-- The progress round of thread `i` run against the model from `(h, a, Ω₁, W₁)`: for the
witnesses that the environment chooses, the model at fairness witnesses above `δ₂`, and `Q`. -/
def runProgress (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} Base GF U → iProp Base GF)
    (n tc : Nat) (crashed : ThreadId → Prop) (i : ThreadId) (δ₂ : Nat → Nat) (h : List MEvent)
    (a : Nat) (Ω₁ : Obligations) (W₁ : Witnesses) (Q : iProp Base GF) : iProp Base GF :=
  iprop(∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
    ∀ W₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧ OWitInvFair Ω₂ W₂⌝ -∗
      fupd β d ∅ ∅ iprop(∃ FW₂, ⌜FairInvLb δ₂ FW₂⌝ ∗
        modelInterp (h ++ [(n, Ω₂)]) (a + 1) Ω₂ W₂ FW₂ n tc crashed ∗ Q))

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}

theorem runProgress_of_mprog {n tc : Nat} {crashed : ThreadId → Prop} {mv : Nat → CounterMove}
    {i : ThreadId} {δ₁ δ₂ : Nat → Nat} (hδ : ∀ f, (mv f).Rel (δ₁ f) (δ₂ f)) {h : List MEvent}
    {a : Nat} {Ω₁ : Obligations} {W₁ : Witnesses} {FW₁ : FairWitMap (Nat × FairWitness)}
    (hFW : FairInvLb δ₁ FW₁) (Q : iProp Base GF) :
    mprog β d n tc crashed mv i Q ∗ modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢
      fupd β d ∅ ∅ (runProgress β d n tc crashed i δ₂ h a Ω₁ W₁ Q) := by
  iintro ⟨H, HM⟩
  unfold runProgress
  iapply mprog_run n tc crashed mv i δ₁ δ₂ hδ Q $$ H %h %a %Ω₁ %W₁ %FW₁ %hFW HM

variable (n tc : Nat) (crashed : ThreadId → Prop) (i : ThreadId) (h : List MEvent) (a : Nat)
  (Ω₁ : Obligations) (W₁ : Witnesses) (FW₁ : FairWitMap (Nat × FairWitness))

/-- A step that drops every assumption, presenting the count `e` of `f` and the witness `k` of
`f` allocated at `e`: the witness gets a credit, which `Fair.fuels_decr` spends. -/
example (f : Nat) (e : Nat) (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure))
    (δ₁ δ₂ : Nat → Nat) (hδ : ∀ g, δ₂ g < δ₁ g) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗ Fair.fuels k α F ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{iProp Base GF}
      fupd β d ∅ ∅ (runProgress β d n tc crashed i δ₂ h a Ω₁ W₁ iprop(thCarriers i ∅ ∗
        Fair.count f e ∗
        ∃ α₀, ⌜α₀ < α⌝ ∗ Fair.fuels k α₀ F ∗ [∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2)) := by
  iintro ⟨HD, Hc, #Hw, HF, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .drop) hδ hFW
  iframe HM
  ihave Hc := (Fair.counts_singleton f e).2 $$ Hc
  iapply step_progress n tc crashed (fun _ => .drop) i ∅ ∅ {k} (insert ∅ f e) _
    (fun _ h => nomatch h) $$ HD [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply Fair.witnesses_singleton $$ Hw
  iintro HD - Hc HO
  icases (Fair.counts_singleton_grants (fun _ => .drop) f e).1 $$ Hc with Hc
  simp only [CounterMove.grants_drop, Nat.add_zero]
  icases Fair.outcomes_singleton _ k f e $$ Hw HO with HO
  icases Fair.count_outcome_drop f e k $$ [$Hc $HO] with ⟨Hc, H1⟩
  imod Fair.fuels_decr k α F $$ HF H1 with ⟨%α₀, %hα, HF, HC⟩
  imodintro
  iframe HD Hc
  iexists α₀
  iframe HF HC
  ipureintro
  exact hα

/-- A step that grants `f` alone, presenting the count `e` of `f` and the witness `k` of `f`
allocated at `e`: the count comes back as `e + 1`, and the witness learns the grant. -/
example (mv : Nat → CounterMove) (f : Nat) (e : Nat) (k : FairWitId)
    (hf : mv f = .reset) (honly : GrantsOnly (· = f) mv) (δ₁ δ₂ : Nat → Nat)
    (hδ : ∀ g, (mv g).Rel (δ₁ g) (δ₂ g)) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{iProp Base GF}
      fupd β d ∅ ∅ (runProgress β d n tc crashed i δ₂ h a Ω₁ W₁
        iprop(thCarriers i ∅ ∗ Fair.count f (e + 1) ∗ Fair.granted f (e + 1))) := by
  iintro ⟨HD, Hc, #Hw, HM⟩
  iapply runProgress_of_mprog hδ hFW
  iframe HM
  ihave Hc := (Fair.counts_singleton f e).2 $$ Hc
  iapply step_progress n tc crashed mv i ∅ ∅ {k} (insert ∅ f e) _
    (Fair.grantsOnly_singleton_iff.2 honly) $$ HD [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply Fair.witnesses_singleton $$ Hw
  iintro HD - Hc HO
  icases (Fair.counts_singleton_grants mv f e).1 $$ Hc with Hc
  icases Fair.outcomes_singleton mv k f e $$ Hw HO with HO
  rw [hf, CounterMove.grants_reset]
  imodintro
  iframe HD Hc HO

/-- A step that moves no assumption, presenting the count `e` of `f` and the witness `k` of `f`:
the count comes back unchanged, and the witness gets nothing. -/
example (f : Nat) (e : Nat) (k : FairWitId) (δ₁ δ₂ : Nat → Nat) (hδ : ∀ g, δ₂ g ≤ δ₁ g)
    (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.count f e ∗ Fair.wit k f e ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{iProp Base GF}
      fupd β d ∅ ∅ (runProgress β d n tc crashed i δ₂ h a Ω₁ W₁
        iprop(thCarriers i ∅ ∗ Fair.count f e)) := by
  iintro ⟨HD, Hc, #Hw, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .stay) hδ hFW
  iframe HM
  ihave Hc := (Fair.counts_singleton f e).2 $$ Hc
  iapply step_progress n tc crashed (fun _ => .stay) i ∅ ∅ {k} (insert ∅ f e) _
    (fun _ h => nomatch h) $$ HD [] [] Hc []
  · iapply Obl.fuels_empty
  · iapply Wit.layers_empty
  · iapply Fair.witnesses_singleton $$ Hw
  iintro HD - Hc -
  icases (Fair.counts_singleton_grants (fun _ => .stay) f e).1 $$ Hc with Hc
  simp only [CounterMove.grants_stay, Nat.add_zero]
  imodintro
  iframe HD Hc

/-- A step that drops every assumption, naming two witnesses `k₁` of `f₁` and `k₂` of `f₂`
without their counts: each gets a credit or the next grant of its assumption. -/
example (f₁ f₂ : Nat) (e₁ e₂ : Nat) (k₁ k₂ : FairWitId) (hk : k₁ ≠ k₂) (δ₁ δ₂ : Nat → Nat)
    (hδ : ∀ g, δ₂ g < δ₁ g) (hFW : FairInvLb δ₁ FW₁) :
    thCarriers i ∅ ∗ Fair.wit k₁ f₁ e₁ ∗ Fair.wit k₂ f₂ e₂ ∗
      modelInterp h a Ω₁ W₁ FW₁ n tc crashed ⊢@{iProp Base GF}
      fupd β d ∅ ∅ (runProgress β d n tc crashed i δ₂ h a Ω₁ W₁ iprop(thCarriers i ∅ ∗
        Fair.outcome k₁ f₁ e₁ .drop ∗ Fair.outcome k₂ f₂ e₂ .drop)) := by
  iintro ⟨HD, #Hw₁, #Hw₂, HM⟩
  iapply runProgress_of_mprog (mv := fun _ => .drop) hδ hFW
  iframe HM
  ihave Hc := Fair.counts_none (B := Base) (GF := GF) (Idx := Nat)
  iapply step_progress n tc crashed (fun _ => .drop) i ∅ ∅ {k₁, k₂} (fun _ => none) _
    (fun _ h => nomatch h) $$ HD [] [] Hc []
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
  iintro HD - - HO
  icases Fair.outcomes_delete (by simp) _ f₁ e₁ $$ Hw₁ HO with ⟨HO₁, HO⟩
  icases Fair.outcomes_delete (by simp [hk]) _ f₂ e₂ $$ Hw₂ HO with ⟨HO₂, -⟩
  imodintro
  iframe HD HO₁ HO₂

end Steps

/-! ## The rounds of a step under a masked update

In the shapes a proof by hand meets them. -/

section Shapes

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} Base GF U → iProp Base GF}
variable (n tc : Nat) (crashed : ThreadId → Prop) (mv : Nat → CounterMove) (P : iProp Base GF)

/-- A step of a thread with the counts of the assumptions it grants and its fairness witnesses. -/
example (i : ThreadId) :
    fupd β d ∅ ∅ iprop(∃ D : OblIds, thCarriers i D ∗ Obl.fuels D 1 ∗
        ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Nat Nat),
          ⌜GrantsOnly (fun f => (c f).isSome) mv⌝ ∗ Wit.layers R ∗ Fair.counts c ∗
          Fair.witnesses Rf ∗
          (thCarriers i D ∗ Wit.creds R ∗
            Fair.counts (fun f => (c f).map (· + (mv f).grants)) ∗ Fair.outcomes mv Rf -∗
            fupd β d ∅ ∅ P)) ⊢
      mprog β d n tc crashed mv i P := by
  iintro H
  iapply fupd_mprog
  imod H with ⟨%D, T, F, %R, %Rf, %c, %hc, W, C, Ws, H⟩
  imodintro
  iapply step_progress n tc crashed mv i D R Rf c P hc $$ T F W C Ws
  iintro T Cr C O
  iapply H
  iframe T Cr C O

/-- A step of a crashed thread that grants nothing: it pays no fuel and its bill is emptied. -/
example {i : ThreadId} (hcr : crashed i) (hmv : GrantsOnly (fun _ => False) mv) :
    fupd β d ∅ ∅ iprop(∃ D : OblIds, thCarriers i D ∗
        ∃ R : OblIds, Wit.layers R ∗ (thCarriers i ∅ ∗ Wit.creds R -∗ fupd β d ∅ ∅ P)) ⊢
      mprog β d n tc crashed mv i P := by
  iintro H
  iapply fupd_mprog
  imod H with ⟨%D, T, %R, W, H⟩
  imodintro
  iapply step_progress_crashed_ungranted n tc crashed mv hcr D R P hmv $$ T W
  iintro T C
  iapply H
  iframe T C

/-- A step of a crashed thread with counts and fairness witnesses. -/
example {i : ThreadId} (hcr : crashed i) :
    fupd β d ∅ ∅ iprop(∃ D : OblIds, thCarriers i D ∗
        ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Nat Nat),
          ⌜GrantsOnly (fun f => (c f).isSome) mv⌝ ∗ Wit.layers R ∗ Fair.counts c ∗
          Fair.witnesses Rf ∗
          (thCarriers i ∅ ∗ Wit.creds R ∗
            Fair.counts (fun f => (c f).map (· + (mv f).grants)) ∗ Fair.outcomes mv Rf -∗
            fupd β d ∅ ∅ P)) ⊢
      mprog β d n tc crashed mv i P := by
  iintro H
  iapply fupd_mprog
  imod H with ⟨%D, T, %R, %Rf, %c, %hc, W, C, Ws, H⟩
  imodintro
  iapply step_progress_crashed n tc crashed mv hcr D R Rf c P hc $$ T W C Ws
  iintro T Cr C O
  iapply H
  iframe T Cr C O

/-- A step that forks threads and changes the crash map, under a masked update. -/
example (n₂ tc₂ : Nat) (crashed₂ : ThreadId → Prop) (hn : n ≤ n₂) (htc : tc ≤ tc₂)
    (hcr : ∀ j, tc ≤ j → ¬crashed j) :
    fupd β d ∅ ∅ iprop(([∗list] j ∈ List.range' tc (tc₂ - tc),
        thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      fupd β d ∅ ∅ (mupdBase β d n₂ iprop(Th.nodes tc₂ (fun j => ¬crashed j ∧ crashed₂ j) ∗
        (Th.nodes tc₂ (fun j => crashed j ∧ ¬crashed₂ j) -∗ P)))) ⊢
      mphys β d n n₂ tc tc₂ crashed crashed₂ P :=
  (NoStepIndex.fupd_mono (step_physical n n₂ tc tc₂ crashed crashed₂ P hn htc hcr)).trans
    (fupd_mphys n n₂ tc tc₂ crashed crashed₂ P)

end Shapes

end LantanaTest.ProgramLogic.Obligations.Forest
