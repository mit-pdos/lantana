/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashWorker.Lang
public import Lantana.ProgramLogic.WeakestPre.Lifting

/-! # A language whose threads crash: the step rule and the facts about the pool

`glwp_step`, the library's `glwp_lift_step_nodes_si` for this language, and which threads a step
crashes or recovers. See `docs/adequacy.md`, §6.

## Main statements
`crashed_cfg_iff`, `crashed_set_eq`, `crashed_set_eq_worker`, `Shape.set_ne`, `Shape.set_zero`,
`not_crashed_of_fin`, `glwp_step` -/

@[expose] public noncomputable section

namespace Lantana.CrashWorker

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (Reducible)
open Ordinals (Ordinal)

/-! ## The pool -/

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

theorem crashed_cfg_iff {tp : ThreadPool Exp} {σ : St} {j : ThreadId} :
    Cfg.Crashed (tp, σ) j ↔ (∃ n, tp[j]? = some (.work n)) ∧ σ = false := by
  constructor
  · rintro ⟨e, he, ⟨n, rfl⟩, hσ⟩
    exact ⟨⟨n, he⟩, hσ⟩
  · rintro ⟨⟨n, hn⟩, hσ⟩
    exact ⟨_, hn, ⟨n, rfl⟩, hσ⟩

theorem not_crashed_true (tp : ThreadPool Exp) (j : ThreadId) : ¬ Cfg.Crashed (tp, true) j :=
  fun h => Bool.noConfusion (crashed_cfg_iff.mp h).2

theorem crashed_set_eq {tp : ThreadPool Exp} {i : ThreadId} {e₁ e₂ : Exp} {σ : St}
    (hi : tp[i]? = some e₁) (h₁ : ∀ n, e₁ ≠ .work n) (h₂ : ∀ n, e₂ ≠ .work n) :
    Cfg.Crashed (tp.set i e₂, σ) = Cfg.Crashed (tp, σ) :=
  Cfg.crashed_set_eq hi
    ⟨fun ⟨⟨n, hn⟩, _⟩ => (h₂ n hn).elim, fun ⟨⟨n, hn⟩, _⟩ => (h₁ n hn).elim⟩
    fun _ => .rfl

theorem crashed_set_eq_worker {tp : ThreadPool Exp} {n : Nat} {e₂ : Exp} {σ₁ σ₂ : St}
    (hi : tp[0]? = some (.work n)) (hs : Step (.work n) σ₁ e₂ σ₂) :
    Cfg.Crashed (tp.set 0 e₂, σ₂) = Cfg.Crashed (tp, σ₁) := by
  cases hs with
  | work n =>
    exact Cfg.crashed_eq_of_iff fun j =>
      ⟨fun h => (not_crashed_true _ j h).elim, fun h => (not_crashed_true _ j h).elim⟩
  | finish =>
    exact Cfg.crashed_eq_of_iff fun j =>
      ⟨fun h => (not_crashed_true _ j h).elim, fun h => (not_crashed_true _ j h).elim⟩
  | idle n =>
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
    rw [← heq, List.set_getElem_self hlt]

theorem fin_set_ne {tp : ThreadPool Exp} {i : ThreadId} (hi : i ≠ 0) (e : Exp) :
    fin (tp.set i e) = fin tp := by
  unfold fin
  rw [List.getElem?_set_ne hi]

theorem Shape.set_ne {tp : ThreadPool Exp} (hS : Shape tp) {i : ThreadId} (hi : i ≠ 0) {e : Exp}
    (he : ∀ n, e ≠ .work n) : Shape (tp.set i e) := by
  refine ⟨fun j n hj => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hlt : i < tp.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simpa using this
      rw [List.getElem?_set_self hlt] at hj
      exact (he n (Option.some.inj hj)).elim
    · rw [List.getElem?_set_ne hij] at hj
      exact hS.1 j n hj
  · rw [List.getElem?_set_ne hi]
    exact hS.2

theorem Shape.set_zero {tp : ThreadPool Exp} (hS : Shape tp) {e : Exp}
    (he : (∃ n, e = .work n) ∨ e = .ret) : Shape (tp.set 0 e) := by
  have hlt : 0 < tp.length := by
    rcases hS.2 with ⟨n, h⟩ | h <;> exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨fun j n hj => ?_, ?_⟩
  · by_cases hj0 : 0 = j
    · exact hj0.symm
    · rw [List.getElem?_set_ne hj0] at hj
      exact hS.1 j n hj
  · rw [List.getElem?_set_self hlt]
    rcases he with ⟨n, rfl⟩ | rfl
    · exact .inl ⟨n, rfl⟩
    · exact .inr rfl

theorem Shape.work_of_fin_eq_false {tp : ThreadPool Exp} (hS : Shape tp) (hf : fin tp = false) :
    ∃ n, tp[0]? = some (.work n) := by
  rcases hS.2 with h | h
  · exact h
  · unfold fin at hf
    rw [h] at hf
    simp at hf

theorem not_crashed_of_fin {tp : ThreadPool Exp} (hS : Shape tp) (hf : fin tp = true) (σ : St)
    (j : ThreadId) : ¬ Cfg.Crashed (tp, σ) j := by
  rintro h
  obtain ⟨⟨n, hn⟩, -⟩ := crashed_cfg_iff.mp h
  have hj := hS.1 j n hn
  subst hj
  unfold fin at hf
  rw [hn] at hf
  simp at hf

/-! ## The step rule -/

section Lifting
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] [ModelIn Empty B] [TraceIn Exp St Empty B] [StVarIn B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Unit} {r g : LConf B GF Exp Unit → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e₁ : Exp} {Φ : Unit → iProp B GF}

/-- `glwp_lift_step_nodes_si` for this language, which has no context, no fork, no event, no
witness and no declared fairness assumption; the thread continues at `g, g`. -/
theorem glwp_step (he : toVal e₁ = none) :
    (∀ (σ₁ : St) (es : List Empty) (tp : ThreadPool Exp), ⌜tp[i]? = some e₁⌝ →
      stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜Reducible (e₁, σ₁)⌝ ∗
        ∃ D D', thCarriers i D ∗ (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
        ∀ (e₂ : Exp) (σ₂ : St), ⌜Step e₁ σ₁ e₂ σ₂⌝ -∗ fupd β d ∅ ∅ iprop(
          stateInterp σ₂ es (tp.set i e₂) ∗
          (thCarriers i D' -∗ mupd β d ∅ ∅ iprop(
            Th.nodes tp.length (fun j =>
              ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i e₂, σ₂) j) ∗
            (Th.nodes tp.length (fun j =>
                Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i e₂, σ₂) j) -∗
              fupd β d ∅ E (mupd β d E E (glwp β d J g g i E e₂ Φ))))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_si he
  iintro %K %σ₁ %es %tp %_ %hi Hs
  imod H $$ %σ₁ %es %tp %hi Hs with ⟨%hred, %D, %D', HD, HF, H⟩
  ihave Hc := Fair.counts_none (B := B) (GF := GF) (Idx := Empty)
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists D, D'
  iframe HD HF
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hst, rfl⟩ := primStep_iff.mp hstep
  obtain rfl : es' = [] := by
    cases es' with
    | nil => rfl
    | cons x _ => exact x.elim
  imod H $$ %e₂ %σ₂ %hst with ⟨Hs, H⟩
  imodintro
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitr
  · ipureintro
    exact nofun
  iframe Hs
  iintro HD - - - -
  ispecialize H $$ HD
  iapply mupd_wand $$ [] H
  iintro ⟨Hin, Hout⟩
  iframe Hin
  iintro Hout'
  imod Hout $$ Hout' with H
  imodintro
  iapply mupd_wand $$ [] H
  iintro H
  iframe H
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end Lifting

end Lantana.CrashWorker
