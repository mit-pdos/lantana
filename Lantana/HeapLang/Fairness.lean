/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Fairness
public import Lantana.HeapLang.Instances

/-! # Declared fairness assumptions of HeapLang

`ChoiceAssumptions`, the fairness assumptions that a program of HeapLang declares: a granted
attempt turns some thread's `chooseNat` into a number, which gives the stutter law
(`ChoiceAssumptions.ofGrantedChooseNat`).  Under it, a base step of another redex is never granted
(`move_ne_reset_of_baseStep`), nor is a pure step (`neverGranted_of_purePrimStep`).
See `docs/fairness.md`.
-/

@[expose] public section

namespace Lantana.HeapLang

open Iris.ProgramLogic
open Iris.ProgramLogic.PrimStep (primStep)

/-- The fairness assumptions that a program of HeapLang declares: a granted attempt turns some
thread's `chooseNat` into a number. -/
class ChoiceAssumptions (Idx : Type) extends Fairness.Assumptions Idx Exp State where
  granted_chooseNat : ∀ (f : Idx) (c c' : Cfg Exp State), (get f).attempt c c' →
    (get f).grant c c' →
    ∃ (j : ThreadId) (K : List ECtxItem) (n : Nat), c.1[j]? = some (fill K .chooseNat) ∧
      c'.1[j]? = some (fill K (.ofVal (.lit (.int n))))

/-- A declaration of HeapLang from its assumptions and their law alone: since `chooseNat` is not
a number, a stutter is not a granted attempt. -/
abbrev ChoiceAssumptions.ofGrantedChooseNat {Idx : Type}
    (get : Idx → Fairness.FairnessAssumption (Cfg Exp State))
    (granted_chooseNat : ∀ (f : Idx) (c c' : Cfg Exp State), (get f).attempt c c' →
      (get f).grant c c' →
      ∃ (j : ThreadId) (K : List ECtxItem) (n : Nat), c.1[j]? = some (fill K .chooseNat) ∧
        c'.1[j]? = some (fill K (.ofVal (.lit (.int n))))) :
    ChoiceAssumptions Idx where
  get := get
  stutter_ungranted f c := fun ⟨ha, hg⟩ =>
    have ⟨_, _, _, h₁, h₂⟩ := granted_chooseNat f c c ha hg
    nomatch EvContext.fill_inj (Option.some.inj (h₁.symm.trans h₂))
  granted_chooseNat := granted_chooseNat

instance : ChoiceAssumptions Empty where
  toAssumptions := inferInstance
  granted_chooseNat := nofun

variable {Idx : Type} [ChoiceAssumptions Idx]

/-- A granted attempt at a step of thread `i` turns thread `i`'s `chooseNat` into a number. -/
private theorem exists_chooseNat_of_move {tp : ThreadPool Exp} {i : ThreadId} {σ₁ σ₂ : State}
    {e : Exp} {efs : List Exp} {f : Idx}
    (hmv : Fairness.Assumptions.move (tp, σ₁) (tp.set i e ++ efs, σ₂) f = .reset) :
    ∃ K : List ECtxItem, tp[i]? = some (fill K .chooseNat) := by
  obtain ⟨ha, hg⟩ := Fairness.FairnessAssumption.counterMove_eq_reset_iff.1 hmv
  obtain ⟨j, K, n, h₁, h₂⟩ := ChoiceAssumptions.granted_chooseNat f _ _ ha hg
  by_cases hji : j = i
  · exact ⟨K, hji ▸ h₁⟩
  · have hlt : j < tp.length := (List.getElem?_eq_some_iff.mp h₁).1
    dsimp only at h₁ h₂
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_ne (Ne.symm hji),
      h₁] at h₂
    cases EvContext.fill_inj (Option.some.inj h₂)

/-- A base step of a redex other than `chooseNat` is not a granted attempt. -/
theorem move_ne_reset_of_baseStep {e₁ : Exp} {σ₁ : State} {e₂ : Exp} {σ₂ : State}
    {efs : List Exp} (hb : BaseStep e₁ σ₁ e₂ σ₂ efs) (hne : e₁ ≠ .chooseNat)
    {K : List ECtxItem} {tp : ThreadPool Exp} {i : ThreadId} (hi : tp[i]? = some (fill K e₁)) :
    ∀ f : Idx, Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f ≠ .reset :=
  fun _ hmv =>
    have ⟨_, hK⟩ := exists_chooseNat_of_move hmv
    hne (EctxLanguage.base_redex_unique (Option.some.inj (hi.symm.trans hK))
      ⟨[], _, _, _, hb⟩ ⟨[], _, _, _, BaseStep.chooseNatS 0 σ₁⟩).2

/-- A pure step is never a granted attempt. -/
theorem neverGranted_of_purePrimStep {e e' : Exp} (h : Language.PurePrimStep e e')
    {i : ThreadId} : NeverGranted (Ectx := List ECtxItem) (Idx := Idx) i e := by
  intro K tp σ₁ _ _ _ _ _ hi hstep f hmv
  obtain ⟨K', hK'⟩ := exists_chooseNat_of_move hmv
  have heq : fill K e = fill K' .chooseNat := Option.some.inj (hi.symm.trans hK')
  obtain ⟨K'', rfl⟩ := EctxLanguage.step_by_val (obs := []) heq (Language.val_stuck hstep)
    (BaseStep.chooseNatS 0 σ₁)
  rw [← EvContext.fill_comp, EvContext.fill_inj.eq_iff] at heq
  subst heq
  have hchoose (n : Nat) : primStep (fill K'' Exp.chooseNat, σ₁) []
      (fill K'' (Exp.ofVal (.lit (.int n))), σ₁, []) :=
    EctxLanguage.fill_primStep K'' (EctxLanguage.primStep_of_baseStep (BaseStep.chooseNatS n σ₁))
  have h₀ := (h.deterministic (hchoose 0)).2.2.1
  have h₁ := (h.deterministic (hchoose 1)).2.2.1
  cases EvContext.fill_inj (h₀.symm.trans h₁)

end Lantana.HeapLang
