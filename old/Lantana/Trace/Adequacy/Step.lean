/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations
public import Lantana.ProgramLogic.OblForest

/-! # Adequacy: facts about one step

The witnesses after the progress round of the thread the schedule names, the drop of the
fair-scheduler measures across a step, the facts of a step about the obligations (`OblStep`), and
the activity of the owners of obligations. See `docs/adequacy.md`, §5.4.
-/

@[expose] public section

namespace Lantana

open Lantana.Model Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)

/-! ## The owners of the obligations are active -/

section Ghost

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (toVal)

variable {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] {Idx : Type}
  [ModelGS_gen Idx GS]

/-- The `Th.done` token of a finished thread `j` running `e` (`True` for a running one). -/
noncomputable def doneToken (j : ThreadId) (e : Expr) : PROP :=
  match toVal e with
  | some _ => Th.done j
  | none => iprop(True)

instance doneToken_persistent (j : ThreadId) (e : Expr) :
    Persistent (doneToken (PROP := PROP) j e) := by
  unfold doneToken
  split <;> infer_instance

/-- The `Th.done` tokens of the finished threads of the pool `tp`. -/
noncomputable def doneTokens (tp : ThreadPool Expr) : PROP :=
  iprop([∗list] j ↦ e ∈ tp, doneToken j e)

instance doneTokens_persistent (tp : ThreadPool Expr) :
    Persistent (doneTokens (PROP := PROP) tp) := by
  unfold doneTokens
  infer_instance

theorem modelInterp_owner_lt (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (PROP := PROP) g v Ω W FW n tc crashed ⊢
      ⌜∀ k fu o, get? Ω k = some (.assigned fu o) → o < tc⌝ := by
  iintro HM
  icases (modelInterp_unfold ..).mp $$ HM with ⟨-, -, Hf, -, -⟩
  icases oforest_owner_lt Ω tc $$ Hf with %h
  ipureintro
  intro k fu o hk
  exact h k o (Obligations.ownerOf_eq hk)

/-- Every owner of an obligation is active at `ρ`, given the `Th.done` tokens of the finished
threads and the model at the crashed threads of `ρ`. -/
theorem modelInterp_obligationsThreadActive [Crash Expr State Event Val] {tp : ThreadPool Expr}
    {ρ : Cfg Expr State} (hτ : ρ.1 = tp) (g : List MEvent) (v : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (n : Nat) :
    doneTokens tp ∗ modelInterp (PROP := PROP) g v Ω W FW n tp.length (Cfg.Crashed ρ) ⊢
      ⌜ObligationsThreadActive Ω ρ⌝ := by
  classical
  by_cases hact : ObligationsThreadActive Ω ρ
  · exact pure_intro hact
  simp only [ObligationsThreadActive, Classical.not_forall] at hact
  obtain ⟨k, fu, o, hk, hna⟩ := hact
  unfold doneTokens
  iintro ⟨#HD, HM⟩
  icases persistent_entails_left (modelInterp_owner_lt g v Ω W FW n tp.length _) $$ HM
    with ⟨HM, %hlt⟩
  obtain ⟨e, he⟩ : ∃ e, tp[o]? = some e :=
    Option.isSome_iff_exists.mp (by simpa using hlt k fu o hk)
  have heρ : ρ.1[o]? = some e := by rw [hτ]; exact he
  rcases hv : toVal e with _ | w
  · have hc : ρ.Crashed o := ⟨e, heρ, Classical.byContradiction fun hc => hna ⟨e, heρ, hv, hc⟩⟩
    icases modelInterp_not_owner_of_crashed hc (hlt k fu o hk) g v Ω W FW n $$ HM with %hno
    exact (hno k fu hk).elim
  ihave Hd := BigSepL.bigSepL_lookup he $$ HD
  have hd : doneToken (PROP := PROP) o e = Th.done o := by simp [doneToken, hv]
  rw [hd]
  icases Th.done_modelInterp_not_owner o g v Ω W FW n tp.length _ $$ [$Hd $HM] with %hno
  exact (hno k fu hk).elim

/-- A stutter moves the model to the next position. -/
theorem modelInterp_step_pos (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    modelInterp (PROP := PROP) g v Ω W FW n tc crashed ⊢
      |==> modelInterp (g ++ [(n + 1, Ω)]) (v + 1) Ω W FW (n + 1) tc crashed := by
  unfold modelInterp
  iintro ⟨HH, Hs, Hf, Hw, HFW, %hI⟩
  imod modelHistoryInterp_step g v (Nat.le_succ n) (Obligations.le_refl Ω) $$ HH with HH
  imodintro
  iframe HH Hs Hf Hw HFW
  ipureintro
  exact hI

end Ghost

end Lantana
