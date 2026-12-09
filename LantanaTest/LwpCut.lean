/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Cut
public import Lantana.Trace.TemporalFormula
public import Lantana.HeapLang.Examples.Flag

/-! Tests for the weakest precondition over a cut (`Lantana/ProgramLogic/Cut.lean`): the temporal
layer inside `lwpCut` is `emp` although the registry is a global instance; the rules of `lWP`
over a cut, entered by hand and by `lwp_cut`, checked by the kernel; a HeapLang load that opens
an invariant below the cut. -/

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

/-- Entering the cut by hand: the equation, then the cut's model and the empty layer as local
instances (both are needed: without the second, a rule takes the global registry). -/
theorem value_by_hand (v : Val) : Φ v ⊢ lwpCut b s i E (v : Expr) Φ := by
  rw [lwpCut_eq]
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  iintro H
  iapply lwp_value'
  iexact H

theorem value_tac (v : Val) : Φ v ⊢ lwpCut b s i E (v : Expr) Φ := by
  iintro H
  lwp_cut
  iapply lwp_value'
  iexact H

/-- A hypothesis that is the goal's judgment is unfolded with it. -/
theorem imod_tac (P : IProp GF) :
    (letI := M.cut b; iprop(|={E}=> P)) ∗ (P -∗ lwpCut b s i E e Φ) ⊢
      lwpCut b s i E e Φ := by
  iintro ⟨HP, H⟩
  lwp_cut
  imod HP
  iapply H $$ HP

/-- Another judgment over the same cut is used as it is. -/
theorem bind_tac (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lwpCut b s i E e (fun v => lwpCut b s i E (fill K ((v : Val) : Expr)) Φ) ⊢
      lwpCut b s i E (fill K e) Φ := by
  iintro H
  lwp_cut
  iapply lwp_bind K $$ H

example : lwpCut b s i E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lwpCut b s i E e Ψ := by
  iintro ⟨H, HΦ⟩
  iapply lwpCut_wand $$ H HΦ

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

section HeapLang

open Lantana.HeapLang

variable {GF : WorldSig} {Idx : Type} [M : ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

instance forkPostRank : ForkPostRank Exp State Empty Val GF := ⟨fun _ _ => ⟨fits_true _⟩⟩

/-- A load from a location that an invariant of rank zero, below the cut, keeps at `0`; the
carriers and fuels are those of the cut's model. -/
theorem load_cut (b : GF.I) (hb : Rank.zero < b) (N : Namespace) (l : Loc) (i : ThreadId)
    (C : List ECtxItem) (G : OblIds) :
    inv N (l ↦ some hl_val(#0)) ∗ threadExpr i C hl(!#l) ∗
      (letI := M.cut b; iprop(thCarriers i G ∗ Obl.fuels G ((1 : Nat) : Measure))) ⊢
      lwpCut b .NotStuck i ⊤ hl(!#l)
        (fun v => iprop(⌜v = hl_val(#0)⌝ ∗ threadExpr i C hl(&v))) := by
  iintro ⟨#Hinv, HT, HG, HF⟩
  lwp_cut
  haveI := InDomain.cut_of_lt M.toInvGS hb
  iinv Hinv with Hl
  iapply lwp_load l (DFrac.own 1) hl_val(#0) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, -, Hl⟩
  imodintro
  iframe Hl HT
  ipureintro
  rfl

/--
info: 'LantanaTest.LwpCut.load_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms load_cut

end HeapLang

end LantanaTest.LwpCut

end
