/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Cut
public import Lantana.Trace.TemporalFormula

/-! Tests for the weakest precondition over a cut (`Lantana/ProgramLogic/Cut.lean`). -/

public section

namespace LantanaTest.LwpCut

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Iris.ProgramLogic (Language EvContext fill)

section Generic

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [Fairness.Assumptions Idx Expr State] [Crash Expr State Event Val]
  [M : ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
variable {b : GF.I} {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
  {Φ Ψ : Val → IProp GF}

/-- The temporal layer inside `lwpCut` is `emp`, not the global `regTemporalInterp`. -/
theorem layer_emp (v : Val) :
    lwpCut b s i E (v : Expr) Φ ⊢
      ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗
      (letI := M.cut b; mupdFancy E E n iprop((historyInterp h n σ tp ∗ emp) ∗ Φ v)) := by
  refine lwpCut_unfold.1.trans ?_
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  rw [lwp.pre_of_toVal_some (Iris.ProgramLogic.ToVal.toVal_coe v)]
  unfold mupd historyTInterp
  iintro H %h %n %σ %tp Hh
  iapply H
  iframe
  iapply (show iprop(emp) ⊢ temporalInterp Expr State Event from .rfl)
  iempintro

theorem value_tac (v : Val) : Φ v ⊢ lwpCut b s i E (v : Expr) Φ := by
  rw [lwpCut_eq]
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  iintro H
  iapply lwp_value'
  iexact H

theorem wand_tac : lwpCut b s i E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lwpCut b s i E e Ψ := by
  rw [lwpCut_eq, lwpCut_eq]
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  iintro ⟨H, HΦ⟩
  iapply lwp_wand $$ H HΦ

theorem imod_tac (P : IProp GF) :
    (letI := M.cut b; iprop(|={E}=> P)) ∗ (P -∗ lwpCut b s i E e Φ) ⊢
      lwpCut b s i E e Φ := by
  rw [lwpCut_eq]
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

theorem bind_tac (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lwpCut b s i E e (fun v => lwpCut b s i E (fill K ((v : Val) : Expr)) Φ) ⊢
      lwpCut b s i E (fill K e) Φ := by
  simp only [lwpCut_eq]
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  iintro H
  iapply lwp_bind K $$ H

/--
info: 'LantanaTest.LwpCut.layer_emp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms layer_emp

/--
info: 'LantanaTest.LwpCut.imod_tac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms imod_tac

/--
info: 'LantanaTest.LwpCut.bind_tac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bind_tac

end Generic

end LantanaTest.LwpCut

end
