/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Fairness
public import Lantana.HeapLang.Instances

/-! # Fair choices of HeapLang

`FairChoices Idx`, the fair choices that a program of HeapLang declares (`FairChoice`: a thread's
`chooseNat`, granted by some results), and the declared assumptions derived from them, the strong
recipe of each choice's `action` (`toAssumptions`, `hold_iff_strongFair`).  `FairChoices.MovesAt`:
the moves of a `chooseNat` step (`movesAt_move`).  A base step of another redex is never granted
(`move_ne_reset_of_baseStep`), nor is a pure step (`neverGranted_of_purePrimStep`).
See `docs/fairness.md`.
-/

@[expose] public section

namespace Lantana.HeapLang

open Iris.ProgramLogic
open Iris.ProgramLogic.PrimStep (primStep)
open Lantana.Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff
  counterMove_eq_drop_iff)

/-- A fair choice: the `chooseNat` steps of `thread` are its attempts, granted when the result
satisfies `granted`. -/
structure FairChoice where
  thread : ThreadId
  granted : Nat → Prop

/-- The action of a fair choice: enabled where its thread is at a `chooseNat`, granted when
that step returns a granted result. -/
def FairChoice.action (a : FairChoice) : Fairness.Action (Cfg Exp State) where
  enabled c := ∃ K, c.1[a.thread]? = some (fill K .chooseNat)
  grant c c' := ∃ (K : List ECtxItem) (n : Nat), c.1[a.thread]? = some (fill K .chooseNat) ∧
    c'.1[a.thread]? = some (fill K (.ofVal (.lit (.int n)))) ∧ a.granted n

/-- The fair choices that a program of HeapLang declares. -/
class FairChoices (Idx : Type) where
  choice : Idx → FairChoice

namespace FairChoices

variable {Idx : Type} [FairChoices Idx]

/-- The declared assumptions of a program of HeapLang: the strong fairness of its fair choices. -/
instance (priority := high) toAssumptions : Fairness.Assumptions Idx Exp State where
  get f := (choice f).action.strong
  stutter_ungranted _ _ := fun ⟨_, _, _, h₁, h₂, _⟩ =>
    nomatch EvContext.fill_inj (Option.some.inj (h₁.symm.trans h₂))

instance : FairChoices Empty := ⟨nofun⟩

theorem hold_iff_strongFair {τ : Trace (Cfg Exp State)} :
    Fairness.Assumptions.hold (Idx := Idx) τ ↔ ∀ f : Idx, (choice f).action.strongFair τ :=
  forall_congr' fun _ => Fairness.Action.holds_strong

/-- The moves of a `chooseNat` step of thread `i` that returns `n`: a fair choice of `i` is
granted or refused by `n`, and no fair choice of another thread is granted. -/
def MovesAt (i : ThreadId) (n : Nat) (mv : Idx → CounterMove) : Prop :=
  ∀ f, ((choice f).thread = i →
      ((choice f).granted n → mv f = .reset) ∧ (¬ (choice f).granted n → mv f = .drop)) ∧
    ((choice f).thread ≠ i → mv f ≠ .reset)

/-- A step of thread `i` grants only fair choices of `i`, from a `chooseNat`. -/
private theorem thread_eq_of_move {tp : ThreadPool Exp} {i : ThreadId} {σ₁ σ₂ : State}
    {e : Exp} {efs : List Exp} {f : Idx}
    (hmv : Fairness.Assumptions.move (tp, σ₁) (tp.set i e ++ efs, σ₂) f = .reset) :
    (choice f).thread = i ∧ ∃ K : List ECtxItem, tp[i]? = some (fill K .chooseNat) := by
  obtain ⟨-, K, n, h₁, h₂, -⟩ := counterMove_eq_reset_iff.1 hmv
  by_cases hfi : (choice f).thread = i
  · exact ⟨hfi, K, hfi ▸ h₁⟩
  · have hlt : (choice f).thread < tp.length := (List.getElem?_eq_some_iff.mp h₁).1
    dsimp only at h₁ h₂
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_ne (Ne.symm hfi),
      h₁] at h₂
    cases EvContext.fill_inj (Option.some.inj h₂)

/-- The moves of a step of thread `i` from `chooseNat` to `n`. -/
theorem movesAt_move {tp : ThreadPool Exp} {i : ThreadId} {K : List ECtxItem} {σ₁ σ₂ : State}
    (n : Nat) (hi : tp[i]? = some (fill K .chooseNat)) :
    MovesAt i n (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
      (tp.set i (fill K (.ofVal (.lit (.int n)))), σ₂)) := by
  have hset : (tp.set i (fill K (.ofVal (.lit (.int n)))))[i]? =
      some (fill K (.ofVal (.lit (.int n)))) := by
    simp [(List.getElem?_eq_some_iff.mp hi).1]
  refine fun f => ⟨fun hfi => ?_, fun hfi hmv => ?_⟩
  · subst hfi
    refine ⟨fun hg => counterMove_eq_reset_iff.2 ⟨⟨K, hi⟩, K, n, hi, hset, hg⟩,
      fun hg => counterMove_eq_drop_iff.2 ⟨⟨K, hi⟩, ?_⟩⟩
    rintro ⟨K', n', h₁, h₂, hg'⟩
    obtain rfl : K' = K := EctxItemLanguage.fill_ctx_step_inj
      (EctxLanguage.primStep_of_baseStep (obs := []) (BaseStep.chooseNatS 0 σ₁))
      (Option.some.inj (h₁.symm.trans hi))
    have h := EvContext.fill_inj (Option.some.inj (h₂.symm.trans hset))
    simp only [Exp.ofVal, Exp.val.injEq, Val.lit.injEq, BaseLit.int.injEq, Int.natCast_inj] at h
    exact hg (h ▸ hg')
  · rw [← List.append_nil (tp.set i _)] at hmv
    exact hfi (thread_eq_of_move hmv).1

/-- At a `chooseNat` step of thread `i`, only fair choices of `i` are granted. -/
theorem MovesAt.grantsOnly {i : ThreadId} {n : Nat} {mv : Idx → CounterMove}
    (h : MovesAt i n mv) : GrantsOnly (fun f => (choice f).thread = i) mv :=
  fun f hf => Decidable.byContradiction fun hfi => (h f).2 hfi hf

end FairChoices

variable {Idx : Type} [FairChoices Idx]

/-- A base step of a redex other than `chooseNat` is not a granted attempt. -/
theorem move_ne_reset_of_baseStep {e₁ : Exp} {σ₁ : State} {e₂ : Exp} {σ₂ : State}
    {efs : List Exp} (hb : BaseStep e₁ σ₁ e₂ σ₂ efs) (hne : e₁ ≠ .chooseNat)
    {K : List ECtxItem} {tp : ThreadPool Exp} {i : ThreadId} (hi : tp[i]? = some (fill K e₁)) :
    ∀ f : Idx, Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f ≠ .reset :=
  fun _ hmv =>
    have ⟨_, _, hK⟩ := FairChoices.thread_eq_of_move hmv
    hne (EctxLanguage.base_redex_unique (Option.some.inj (hi.symm.trans hK))
      ⟨[], _, _, _, hb⟩ ⟨[], _, _, _, BaseStep.chooseNatS 0 σ₁⟩).2

/-- A pure step is never a granted attempt. -/
theorem neverGranted_of_purePrimStep {e e' : Exp} (h : Language.PurePrimStep e e')
    {i : ThreadId} : NeverGranted (Ectx := List ECtxItem) (Idx := Idx) i e := by
  intro K tp σ₁ _ _ _ _ _ hi hstep f hmv
  obtain ⟨_, K', hK'⟩ := FairChoices.thread_eq_of_move hmv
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
