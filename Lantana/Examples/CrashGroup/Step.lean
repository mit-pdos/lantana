/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashGroup.Lang
public import Lantana.ProgramLogic.WeakestPre.Lifting

/-! # A group of workers crashed together: the step rule and the facts about the pool

`glwp_step`, the library's `glwp_lift_step_nodes_si_late` for this language, whose premise after
the state interpretation is `stepBody`; which threads a step crashes; and how the steps keep the
state interpretation. See `docs/adequacy.md`, §6.1.

## Main statements
`crashed_cfg_iff`, `crashed_set_eq`, `crashed_set_eq_worker`, `Shape.set`, `FactsHold.ret`,
`FactsHold.kill`, `groupInterp_set`, `groupInterp_finish`, `groupInterp_kill`, `stepBody`,
`glwp_step` -/

@[expose] public noncomputable section

namespace Lantana.CrashGroup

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
    ⟨fun ⟨⟨n, hn⟩, _⟩ => (h₂ n hn).elim, fun ⟨⟨n, hn⟩, _⟩ => (h₁ n hn).elim⟩ fun _ => .rfl

theorem crashed_set_eq_worker {tp : ThreadPool Exp} {i n : Nat} {e₂ : Exp} {σ₁ σ₂ : St}
    (hi : tp[i]? = some (.work n)) (hs : Step (.work n) σ₁ e₂ σ₂) :
    Cfg.Crashed (tp.set i e₂, σ₂) = Cfg.Crashed (tp, σ₁) := by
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

theorem Shape.set {tp : ThreadPool Exp} (hS : Shape tp) {i : ThreadId} {e₁ e : Exp}
    (hi : tp[i]? = some e₁) (he : ∀ n, e = .work n → ∃ m, e₁ = .work m) :
    Shape (tp.set i e) := by
  intro j n hj
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at hj
    obtain ⟨m, rfl⟩ := he n (Option.some.inj hj)
    exact hS i m hi
  · rw [List.getElem?_set_ne hij] at hj
    exact hS j n hj

theorem FactsHold.set {σ : St} {tp : ThreadPool Exp} {l : List Fact} (h : FactsHold σ tp l)
    {i : ThreadId} {e₁ : Exp} (hi : tp[i]? = some e₁) (he₁ : e₁ ≠ .ret) (e : Exp) :
    FactsHold σ (tp.set i e) l := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hr := h.2 j hj
  by_cases hij : i = j
  · subst hij
    rw [hi] at hr
    exact (he₁ (Option.some.inj hr)).elim
  · rw [List.getElem?_set_ne hij]
    exact hr

theorem FactsHold.ret {σ : St} {tp : ThreadPool Exp} {l : List Fact} (h : FactsHold σ tp l)
    {i : ThreadId} {e₁ : Exp} (hi : tp[i]? = some e₁) (he₁ : e₁ ≠ .ret) :
    FactsHold σ (tp.set i .ret) (l ++ [.ret i]) := by
  have h' := h.set hi he₁ .ret
  refine ⟨?_, fun j hj => ?_⟩
  · simpa using h'.1
  · rcases List.mem_append.1 hj with hj | hj
    · exact h'.2 j hj
    · obtain rfl : j = i := by simpa using hj
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1

theorem FactsHold.kill {tp : ThreadPool Exp} {l : List Fact} (h : FactsHold true tp l) :
    FactsHold false tp (l ++ [.dead]) :=
  ⟨by simp, fun j hj => by
    rcases List.mem_append.1 hj with hj | hj
    · exact h.2 j hj
    · simp at hj⟩

/-! ## The state interpretation across steps -/

section Interp
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [FactsIn B]

theorem groupInterp_set {σ : St} {tp : ThreadPool Exp} {i : ThreadId} {e₁ e : Exp}
    (hi : tp[i]? = some e₁) (he₁ : e₁ ≠ .ret) (he : ∀ n, e = .work n → ∃ m, e₁ = .work m) :
    groupInterp (B := B) (GF := GF) σ tp ⊢ groupInterp σ (tp.set i e) := by
  unfold groupInterp
  iintro ⟨%hS, %l, Hl, %hl⟩
  isplitr
  · ipureintro
    exact hS.set hi he
  iexists l
  iframe Hl
  ipureintro
  exact hl.set hi he₁ e

theorem groupInterp_finish {σ : St} {tp : ThreadPool Exp} {i : ThreadId} {n : Nat}
    (hi : tp[i]? = some (.work n)) :
    groupInterp (B := B) (GF := GF) σ tp ⊢ |==> (groupInterp σ (tp.set i .ret) ∗ retRec i) := by
  unfold groupInterp
  iintro ⟨%hS, %l, Hl, %hl⟩
  imod factsAuth_add l (.ret i) $$ Hl with ⟨Hl, Hr⟩
  imodintro
  iframe Hr
  isplitr
  · ipureintro
    exact hS.set hi fun _ h => Exp.noConfusion h
  iexists l ++ [.ret i]
  iframe Hl
  ipureintro
  exact hl.ret hi Exp.noConfusion

theorem groupInterp_kill {σ : St} {tp : ThreadPool Exp} (hi : tp[0]? = some .kill) :
    groupInterp (B := B) (GF := GF) σ tp ⊢ |==> (groupInterp false (tp.set 0 .ret) ∗ deadRec) := by
  iintro Hs
  cases σ
  · icases deadRec_of_state tp $$ Hs with ⟨Hs, #Hd⟩
    iframe Hd
    iapply groupInterp_set hi Exp.noConfusion (fun _ h => Exp.noConfusion h) $$ Hs
  · unfold groupInterp
    icases Hs with ⟨%hS, %l, Hl, %hl⟩
    imod factsAuth_add l .dead $$ Hl with ⟨Hl, Hd⟩
    imodintro
    iframe Hd
    isplitr
    · ipureintro
      exact hS.set hi fun _ h => Exp.noConfusion h
    iexists l ++ [.dead]
    iframe Hl
    ipureintro
    exact hl.kill.set hi Exp.noConfusion .ret

end Interp

/-! ## The step rule -/

section Lifting
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] [ModelIn Empty B] [TraceIn Exp St Empty B] [FactsIn B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Unit} {r g : LConf B GF Exp Unit → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e₁ : Exp} {Φ : Unit → iProp B GF}

variable (β d J) in
/-- What a step of thread `i` from `e₁` proves at the state `σ₁`, the events `es` and the pool
`tp`: the premise of `glwp_lift_step_nodes_si_late` for this language, after the state
interpretation, the thread continuing at `g, g`. -/
def stepBody (i : ThreadId) (E : NSet Name) (e₁ : Exp) (Φ : Unit → iProp B GF) (σ₁ : St)
    (es : List Empty) (tp : ThreadPool Exp) (g : LConf B GF Exp Unit → iProp B GF) :
    iProp B GF :=
  fupd β d E ∅ iprop(⌜Reducible (e₁, σ₁)⌝ ∗
    ∀ (e₂ : Exp) (σ₂ : St), ⌜Step e₁ σ₁ e₂ σ₂⌝ -∗ fupd β d ∅ ∅ iprop(
      ∃ D D', thCarriers i D ∗ (Obl.fuels D 1 ∗ ⌜D' = D⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ D' = ∅⌝) ∗
      (thCarriers i D' -∗ fupd β d ∅ ∅ iprop(stateInterp σ₂ es (tp.set i e₂) ∗
        mupd β d ∅ ∅ iprop(Th.nodes tp.length (fun j =>
            ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i e₂, σ₂) j) ∗
          (Th.nodes tp.length (fun j =>
              Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i e₂, σ₂) j) -∗
            mupd β d ∅ E (glwp β d J g g i E e₂ Φ)))))))

/-- `glwp_lift_step_nodes_si_late` for this language, which has no context, no fork, no event, no
witness and no declared fairness assumption. -/
theorem glwp_step (he : toVal e₁ = none) :
    (∀ (σ₁ : St) (es : List Empty) (tp : ThreadPool Exp), ⌜tp[i]? = some e₁⌝ →
      stateInterp σ₁ es tp -∗ stepBody β d J i E e₁ Φ σ₁ es tp g)
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_nodes_si_late he
  iintro %K %σ₁ %es %tp %_ %hi Hs
  ihave H := H $$ %σ₁ %es %tp %hi Hs
  unfold stepBody
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hst, rfl⟩ := primStep_iff.mp hstep
  obtain rfl : es' = [] := by
    cases es' with
    | nil => rfl
    | cons x _ => exact x.elim
  imod H $$ %e₂ %σ₂ %hst with ⟨%D, %D', HD, HF, H⟩
  ihave Hc := Fair.counts_none (B := B) (GF := GF) (Idx := Empty)
  imodintro
  iexists D, D'
  iframe HD HF
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  iintro HD - - - -
  ispecialize H $$ HD
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply mupd_wand $$ [] H
  iintro ⟨Hin, Hout⟩
  iframe Hin
  iintro Hout'
  ihave H := Hout $$ Hout'
  iapply mupd_wand $$ [] H
  iintro H
  iframe H
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end Lifting

end Lantana.CrashGroup
