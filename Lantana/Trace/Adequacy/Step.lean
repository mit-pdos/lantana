/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model
public import Lantana.BaseLogic.Ranks
public import Lantana.ProgramLogic.OblForest
public import Lantana.ProgramLogic.Ranks

/-! # Adequacy: facts about one step

The witnesses after the progress round of the thread the schedule names (`mprog_exists_step`),
the drop of the fair-scheduler measures across a step (`obligationsDrop_step`,
`obligationsDrop_inactive`) and the facts of a step about the obligations (`OblStep`,
`OblStep.cases`), and the activity of the owners of obligations
(`modelInterp_obligationsThreadActive`). See `docs/adequacy.md`, §5.4.
-/

@[expose] public section

namespace Lantana

open Lantana.Model Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)

variable {Expr State Event Val : Type} [Λ : Language Expr State Event Val]

section Active
variable [Crash Expr State Event Val]

/-- Every assigned obligation is owned by a thread that is active at the configuration `ρ`. -/
def ObligationsThreadActive (Ω : Obligations) (ρ : Cfg Expr State) : Prop :=
  ∀ k a i, get? Ω k = some (.assigned a i) → ρ.Active i

/-- The fair-scheduler measure drops from `n` to `n + 1` for an obligation of the thread the
schedule names whose fuel dropped, and for an obligation of another active owner. -/
theorem fairMeasure_next_lt {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId}
    {γ : Nat → ThreadId → Nat} (hcnt : schedCounters sched γ ⟨0, τf⟩) {n : Nat} {i o o' : ThreadId}
    {a a' : Fuel} (hi : sched n = i) (hact : (τf n).cfg.Active o)
    (h : (o = i ∧ a' < a) ∨ (o ≠ i ∧ a' = a ∧ o' = o)) :
    fairMeasure (γ (n + 1)) o' a' < fairMeasure (γ n) o a := by
  rcases h with ⟨-, hlt⟩ | ⟨hne, ha, ho⟩
  · exact fairMeasure_lt_mono hlt
  · rw [ha, ho]
    have hdec : γ (n + 1) o < γ n o := by
      rcases schedCounters_iff.mp hcnt n (Nat.zero_le n) o with hna | ⟨-, hturn | hlt⟩
      · exact absurd hact hna
      · exact absurd (hturn.symm.trans hi) hne
      · exact hlt
    unfold fairMeasure
    exact Ordinals.Ordinal.nadd_lt_nadd_left (Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr hdec) _

/-- After the progress round of the thread `i` the schedule names at `n`, the witnesses
`fairMeasure (γ (n + 1))` decrease strictly and keep the witness invariant and its lower bound. -/
theorem mprog_exists_step {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId}
    {γ : Nat → ThreadId → Nat} {n : Nat} {i : ThreadId} {Ω₁ Ω₂ : Obligations} {W₁ : Witnesses}
    (hi : sched n = i) (hact : ObligationsThreadActive Ω₁ (τf n).cfg) (hI : OWitInvFair Ω₁ W₁)
    (hLb : OWitInvLb (fairMeasure (γ n)) Ω₁ W₁) (hcnt : schedCounters sched γ ⟨0, τf⟩)
    (hprog : Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂) :
    ∃ W₂ : Witnesses, Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧ OWitInvFair Ω₂ W₂ ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω₂ W₂ := by
  obtain ⟨W₂, hW₂⟩ := MapForall2.choice (B := Witness)
    (P := fun _ g₂ w₂ => w₂ = witOf (fairMeasure (γ (n + 1))) g₂) Ω₂
    (fun _ g₂ _ => ⟨_, rfl⟩)
  -- the new obligation of every old one
  have hnew : ∀ k g₁, get? Ω₁ k = some g₁ → ∃ g₂, get? Ω₂ k = some g₂ ∧ Obligation.Keep g₁ g₂ ∧
      ((Obligation.CondOwner i k g₁ ∧ Obligation.Progress g₁ g₂) ∨
        (¬Obligation.CondOwner i k g₁ ∧ g₁ = g₂)) := by
    intro k g₁ e₁
    obtain ⟨g₂, e₂, hr⟩ := MapForall2.lookup_left hprog.1 e₁
    have hkeep : Obligation.Keep g₁ g₂ := MapForall2.lookup hprog.2 e₁ e₂
    refine ⟨g₂, e₂, hkeep, ?_⟩
    rcases hr with ⟨hc, hs | hs⟩ | hn
    · exact .inl ⟨hc, hs⟩
    · exfalso
      cases g₁ <;> cases g₂ <;> first | exact hs.elim | exact hkeep.elim
    · exact .inr hn
  refine ⟨W₂, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- the assigned witnesses decrease strictly, the discharged ones stay
    refine MapForall2.intro fun k => ?_
    rcases e₁ : get? W₁ k with _ | w₁
    · left
      refine ⟨rfl, ?_⟩
      rcases e₂ : get? W₂ k with _ | w₂
      · rfl
      · obtain ⟨g₂, eg₂, -⟩ := MapForall2.lookup_right hW₂ e₂
        obtain ⟨g₁, eg₁, -⟩ := MapForall2.lookup_right hprog.2 eg₂
        obtain ⟨w₁', ew₁', -⟩ := MapForall2.lookup_left hI eg₁
        rw [e₁] at ew₁'
        cases ew₁'
    · right
      obtain ⟨g₁, eg₁, hr₁⟩ := MapForall2.lookup_right hI e₁
      obtain ⟨g₂, eg₂, hkeep, hstep⟩ := hnew k g₁ eg₁
      obtain ⟨w₂, ew₂, rfl⟩ := MapForall2.lookup_left hW₂ eg₂
      refine ⟨w₁, _, rfl, ew₂, ?_⟩
      cases g₁ with
      | discharged =>
        cases w₁ with
        | assigned b => simp [OWitRel] at hr₁
        | discharged =>
          cases g₂ with
          | assigned a' o' => simp [Obligation.Keep] at hkeep
          | discharged => exact .inr ⟨fun h => h, rfl⟩
      | assigned a o =>
        cases w₁ with
        | discharged => simp [OWitRel] at hr₁
        | assigned b =>
          cases g₂ with
          | discharged => simp [Obligation.Keep] at hkeep
          | assigned a' o' =>
            left
            refine ⟨trivial, .inl ?_⟩
            change fairMeasure (γ (n + 1)) o' a' < b
            have hlb : fairMeasure (γ n) o a ≤ b := MapForall2.lookup hLb eg₁ e₁
            refine Ordinals.Ordinal.lt_of_lt_of_le ?_ hlb
            refine fairMeasure_next_lt hcnt hi (hact k a o eg₁) ?_
            rcases hstep with ⟨ho, hlt⟩ | ⟨hno, heq⟩
            · exact .inl ⟨ho, hlt⟩
            · cases heq
              exact .inr ⟨fun h => hno h, rfl, rfl⟩
  · -- statuses are kept
    refine MapForall2.intro fun k => ?_
    rcases e₁ : get? W₁ k with _ | w₁
    · left
      refine ⟨rfl, ?_⟩
      rcases e₂ : get? W₂ k with _ | w₂
      · rfl
      · obtain ⟨g₂, eg₂, -⟩ := MapForall2.lookup_right hW₂ e₂
        obtain ⟨g₁, eg₁, -⟩ := MapForall2.lookup_right hprog.2 eg₂
        obtain ⟨w₁', ew₁', -⟩ := MapForall2.lookup_left hI eg₁
        rw [e₁] at ew₁'
        cases ew₁'
    · right
      obtain ⟨g₁, eg₁, hr₁⟩ := MapForall2.lookup_right hI e₁
      obtain ⟨g₂, eg₂, hkeep, -⟩ := hnew k g₁ eg₁
      obtain ⟨w₂, ew₂, rfl⟩ := MapForall2.lookup_left hW₂ eg₂
      refine ⟨w₁, _, rfl, ew₂, ?_⟩
      cases g₁ <;> cases g₂ <;> cases w₁ <;>
        simp_all [OWitRel, Obligation.Keep, Witness.Keep, witOf]
  · -- the witness invariant
    exact hW₂.imp fun _ g₂ w₂ h => by
      subst h
      cases g₂ with
      | assigned a o => exact fairMeasure_le_ub _ o a
      | discharged => trivial
  · -- the lower bound
    exact hW₂.imp fun _ g₂ w₂ h => by
      subst h
      cases g₂ with
      | assigned a o => exact Ordinals.Ordinal.le_rfl
      | discharged => trivial

/-! ## The drop of the fair-scheduler measures across a step -/

/-- The measures of all obligations drop from `Ω` to `Ω'`. -/
def ObligationsDrop (m m' : ThreadId → Fuel → Fuel) (Ω Ω' : Obligations) : Prop :=
  ∀ k fu o fu' o', get? Ω k = some (.assigned fu o) → get? Ω' k = some (.assigned fu' o') →
    m' o' fu' < m o fu

/-- A step of the thread `i` the schedule names at `n`, through the model updates and its
progress round, drops every measure. -/
theorem obligationsDrop_step {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId}
    {γ : Nat → ThreadId → Nat} {n : Nat} {i : ThreadId} (hi : sched n = i)
    (hcnt : schedCounters sched γ ⟨0, τf⟩) {Ω Ω₀ Ω₂ Ω' : Obligations} (h₀ : Obligations.le Ω Ω₀)
    (hprog : Obligations.CondProgress (Obligation.CondOwner i) Ω₀ Ω₂) (h₂ : Obligations.le Ω₂ Ω')
    (hact : ObligationsThreadActive Ω₂ (τf n).cfg) :
    ObligationsDrop (fairMeasure (γ n)) (fairMeasure (γ (n + 1))) Ω Ω' := by
  intro k fu o fu' o' hk hk'
  obtain ⟨g₀, hk₀⟩ : ∃ g₀, get? Ω₀ k = some g₀ :=
    Option.isSome_iff_exists.mp (h₀.1 k (by rw [hk]; rfl))
  have hle₀ : Obligation.le (.assigned fu o) g₀ := h₀.2 k _ _ hk hk₀
  obtain ⟨g₂, hk₂, hr⟩ := MapForall2.lookup_left hprog.1 hk₀
  have hkeep : Obligation.Keep g₀ g₂ := MapForall2.lookup hprog.2 hk₀ hk₂
  have hle₂ : Obligation.le g₂ (.assigned fu' o') := h₂.2 k _ _ hk₂ hk'
  cases g₂ with
  | discharged => exact hle₂.elim
  | assigned fu₂ o₂ =>
    cases g₀ with
    | discharged => exact hkeep.elim
    | assigned fu₀ o₀ =>
      have hfu₀ : fu₀ ≤ fu := by
        rcases hle₀ with ⟨h, -⟩ | h
        · exact h
        · exact Ordinals.Ordinal.le_of_lt h
      have hfu' : fu' ≤ fu₂ := by
        rcases hle₂ with ⟨h, -⟩ | h
        · exact h
        · exact Ordinals.Ordinal.le_of_lt h
      rcases hr with ⟨-, hs | hs⟩ | ⟨hno, heq⟩
      · exact fairMeasure_lt_mono
          (Ordinals.Ordinal.lt_of_le_of_lt hfu' (Ordinals.Ordinal.lt_of_lt_of_le hs hfu₀))
      · exact hs.elim
      · injection heq with hf ho
        subst hf
        subst ho
        rcases Ordinals.Ordinal.lt_or_eq_of_le (Ordinals.Ordinal.le_trans hfu' hfu₀)
          with hlt | heq'
        · exact fairMeasure_lt_mono hlt
        · have hfu₀' : fu₀ = fu := Ordinals.Ordinal.le_antisymm hfu₀ (heq' ▸ hfu')
          have ho₀ : o = o₀ := by
            rcases hle₀ with ⟨-, h⟩ | h
            · exact h
            · exact absurd (hfu₀' ▸ h) (Ordinals.Ordinal.lt_irrefl _)
          have ho' : o₀ = o' := by
            rcases hle₂ with ⟨-, h⟩ | h
            · exact h
            · exact absurd ((heq'.trans hfu₀'.symm) ▸ h) (Ordinals.Ordinal.lt_irrefl _)
          subst ho₀
          subst ho'
          exact fairMeasure_next_lt hcnt hi (hact k fu₀ o hk₂) (.inr ⟨fun h => hno h, heq', rfl⟩)

/-- When the thread the schedule names is inactive, every measure drops through the fairness
counters. -/
theorem obligationsDrop_inactive {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId}
    {γ : Nat → ThreadId → Nat} (hcnt : schedCounters sched γ ⟨0, τf⟩) {n : Nat}
    (hna : (τf n).cfg.Inactive (sched n)) {Ω : Obligations}
    (hact : ObligationsThreadActive Ω (τf n).cfg) :
    ObligationsDrop (fairMeasure (γ n)) (fairMeasure (γ (n + 1))) Ω Ω := by
  intro k fu o fu' o' hk hk'
  rw [hk] at hk'
  cases hk'
  refine fairMeasure_next_lt hcnt rfl (hact k fu o hk) (.inr ⟨?_, rfl, rfl⟩)
  intro ho
  exact Cfg.not_active_and_inactive o _ ⟨hact k fu o hk, by rw [ho]; exact hna⟩

/-- The facts about the obligations across the step from `n`: the order of the model, and the drop
of the measures of the assigned obligations. -/
structure OblStep (γ : Nat → ThreadId → Nat) (n : Nat) (Ω Ω' : Obligations) : Prop where
  le : Obligations.le Ω Ω'
  drop : ObligationsDrop (fairMeasure (γ n)) (fairMeasure (γ (n + 1))) Ω Ω'

/-- An obligation assigned before a step is discharged by it or has a smaller measure after it. -/
theorem OblStep.cases {γ : Nat → ThreadId → Nat} {n : Nat} {Ω Ω' : Obligations} {k : OblId}
    {fu : Fuel} {o : ThreadId} (hs : OblStep γ n Ω Ω') (hk : get? Ω k = some (.assigned fu o)) :
    get? Ω' k = some .discharged ∨ ∃ fu' o', get? Ω' k = some (.assigned fu' o') ∧
      fairMeasure (γ (n + 1)) o' fu' < fairMeasure (γ n) o fu := by
  obtain ⟨g, hg⟩ : ∃ g, get? Ω' k = some g :=
    Option.isSome_iff_exists.mp (hs.le.1 k (by rw [hk]; rfl))
  cases g with
  | discharged => exact .inl hg
  | assigned fu' o' => exact .inr ⟨fu', o', hg, hs.drop k fu o fu' o' hk hg⟩

/-! ## A stutter of a finished thread -/

/-- When the thread the schedule names is inactive, the lower bound of the witnesses holds with
the counters of the next position. -/
theorem owitInvLb_step_inactive_turn {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId}
    {γ : Nat → ThreadId → Nat} (hcnt : schedCounters sched γ ⟨0, τf⟩) {n : Nat}
    (hna : (τf n).cfg.Inactive (sched n)) {Ω : Obligations} {W : Witnesses}
    (hact : ObligationsThreadActive Ω (τf n).cfg) (hLb : OWitInvLb (fairMeasure (γ n)) Ω W) :
    OWitInvLb (fairMeasure (γ (n + 1))) Ω W := by
  refine MapForall2.intro fun k => (hLb.inv k).imp id fun ⟨g, w, eg, ew, hr⟩ => ⟨g, w, eg, ew, ?_⟩
  cases g with
  | discharged => cases w <;> first | exact hr.elim | trivial
  | assigned a o =>
    cases w with
    | discharged => exact hr.elim
    | assigned b =>
      refine Ordinals.Ordinal.le_trans (Ordinals.Ordinal.le_of_lt ?_) (show _ ≤ b from hr)
      refine fairMeasure_next_lt hcnt rfl (hact k a o eg) (.inr ⟨?_, rfl, rfl⟩)
      intro ho
      exact Cfg.not_active_and_inactive o _ ⟨hact k a o eg, by rw [ho]; exact hna⟩

end Active

/-! ## The owners of the obligations are active -/

section Ghost

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (toVal)

variable {GF : WorldSig} {Idx : Type} [ModelGS Idx GF.G]

/-- The `Th.done` token of a finished thread `j` running `e` (`True` for a running one). -/
noncomputable def doneToken (j : ThreadId) (e : Expr) : IProp GF :=
  match toVal e with
  | some _ => Th.done j
  | none => iprop(True)

instance doneToken_persistent (j : ThreadId) (e : Expr) :
    Persistent (doneToken (GF := GF) j e) := by
  unfold doneToken
  split <;> infer_instance

/-- The `Th.done` tokens of the finished threads of the pool `tp`. -/
noncomputable def doneTokens (tp : ThreadPool Expr) : IProp GF :=
  iprop([∗list] j ↦ e ∈ tp, doneToken j e)

instance doneTokens_persistent (tp : ThreadPool Expr) :
    Persistent (doneTokens (GF := GF) tp) := by
  unfold doneTokens
  infer_instance

/-- The owners of the obligations are below the thread count of the model. -/
theorem modelInterp_owner_lt (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (PROP := IProp GF) h a Ω W FW n tc crashed ⊢
      ⌜∀ k fu o, get? Ω k = some (.assigned fu o) → o < tc⌝ := by
  unfold modelInterp
  iintro ⟨-, -, Hf, -, -⟩
  icases oforest_owner_lt Ω tc $$ Hf with %h
  ipureintro
  intro k fu o hk
  exact h k o (Obligations.ownerOf_eq hk)

/-- Every owner of an obligation is active at `ρ`, given the `Th.done` tokens of the finished
threads and the model at the crashed threads of `ρ`. -/
theorem modelInterp_obligationsThreadActive [Crash Expr State Event Val] {tp : ThreadPool Expr}
    {ρ : Cfg Expr State} (hτ : ρ.1 = tp) (h : List MEvent) (a : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (n : Nat) :
    doneTokens tp ∗ modelInterp (PROP := IProp GF) h a Ω W FW n tp.length (Cfg.Crashed ρ) ⊢
      ⌜ObligationsThreadActive Ω ρ⌝ := by
  classical
  by_cases hact : ObligationsThreadActive Ω ρ
  · exact pure_intro hact
  simp only [ObligationsThreadActive, Classical.not_forall] at hact
  obtain ⟨k, fu, o, hk, hna⟩ := hact
  unfold doneTokens
  iintro ⟨#HD, HM⟩
  icases persistent_entails_left (modelInterp_owner_lt h a Ω W FW n tp.length _) $$ HM
    with ⟨HM, %hlt⟩
  obtain ⟨e, he⟩ : ∃ e, tp[o]? = some e :=
    Option.isSome_iff_exists.mp (by simpa using hlt k fu o hk)
  have heρ : ρ.1[o]? = some e := by rw [hτ]; exact he
  rcases hv : toVal e with _ | v
  · have hc : ρ.Crashed o := ⟨e, heρ, Classical.byContradiction fun hc => hna ⟨e, heρ, hv, hc⟩⟩
    icases Th.crashed_modelInterp_not_owner hc (hlt k fu o hk) h a Ω W FW n $$ HM with %hno
    exact (hno k fu hk).elim
  ihave Hd := BigSepL.bigSepL_lookup he $$ HD
  have hd : doneToken (GF := GF) o e = Th.done o := by simp [doneToken, hv]
  rw [hd]
  icases Th.done_modelInterp_not_owner o h a Ω W FW n tp.length _ $$ [$Hd $HM] with %hno
  exact (hno k fu hk).elim

/-- A stutter moves the model to the next step index. -/
theorem modelInterp_step_idx (h : List MEvent) (a : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (PROP := IProp GF) h a Ω W FW n tc crashed ⊢
      |==> modelInterp (h ++ [(n + 1, Ω)]) (a + 1) Ω W FW (n + 1) tc crashed := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI⟩
  imod modelHistoryInterp_step h a (Nat.le_succ n) (Obligations.le_refl Ω) $$ HH with HH
  imodintro
  iframe HH Hs Hf Hw HFW
  ipureintro
  exact hI

end Ghost

end Lantana
