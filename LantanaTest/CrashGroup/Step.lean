/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashGroup.Lang

/-! # A group of workers crashed together: the step rule and the facts about the pool

`lwp_step`, the library's `lwp_lift_step_gen_si_late` for this language, whose premise after
the state interpretation is `stepBody`; which threads a step crashes; and how the steps keep the
state interpretation.
See `docs/adequacy.md`, §6.1.
-/

@[expose] public noncomputable section

namespace LantanaTest.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

/-! ## The pool -/

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

theorem crashed_cfg_iff {tp : ThreadPool Exp} {σ : St} {j : ThreadId} :
    Cfg.Crashed (tp, σ) j ↔ (∃ n, tp[j]? = some (.work n)) ∧ σ = false := by
  constructor
  · rintro ⟨e, he, ⟨n, rfl⟩, hσ⟩
    exact ⟨⟨n, he⟩, hσ⟩
  · rintro ⟨⟨n, hn⟩, hσ⟩
    exact ⟨_, hn, ⟨n, rfl⟩, hσ⟩

/-- While the workers are alive, no thread is crashed. -/
theorem not_crashed_true (tp : ThreadPool Exp) (j : ThreadId) : ¬ Cfg.Crashed (tp, true) j :=
  fun h => Bool.noConfusion (crashed_cfg_iff.mp h).2

/-- A step of a thread that is not a worker, to an expression that is not a worker, keeping the
state, keeps the statuses. -/
theorem crashed_set_eq {tp : ThreadPool Exp} {i : ThreadId} {e₁ e₂ : Exp} {σ : St}
    (hi : tp[i]? = some e₁) (h₁ : ∀ n, e₁ ≠ .work n) (h₂ : ∀ n, e₂ ≠ .work n) :
    Cfg.Crashed (tp.set i e₂, σ) = Cfg.Crashed (tp, σ) := by
  refine Cfg.crashed_eq_of_iff fun j => ?_
  simp only [crashed_cfg_iff]
  by_cases hj : i = j
  · subst hj
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hi]
    simp only [Option.some.injEq]
    constructor
    · rintro ⟨⟨n, hn⟩, -⟩
      exact (h₂ n hn).elim
    · rintro ⟨⟨n, hn⟩, -⟩
      exact (h₁ n hn).elim
  · rw [List.getElem?_set_ne hj]

/-- A step of a worker keeps the statuses: alive, nobody is crashed; crashed, it loops. -/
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

/-- A step of thread `i`, to a worker only if `i` was a worker, keeps the shape of the pool. -/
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

/-- A step of a thread that has not returned keeps the facts of the same state. -/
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

/-- A thread that returns is recorded. -/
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

/-- The state becoming `false` is recorded. -/
theorem FactsHold.kill {tp : ThreadPool Exp} {l : List Fact} (h : FactsHold true tp l) :
    FactsHold false tp (l ++ [.dead]) :=
  ⟨by simp, fun j hj => by
    rcases List.mem_append.1 hj with hj | hj
    · exact h.2 j hj
    · simp at hj⟩

/-! ## The state interpretation across steps -/

section
variable {GF : BundledGFunctors} [GroupGS GF]

/-- A step of a thread that has not returned, keeping the state, to a worker only if it was
one. -/
theorem groupInterp_set {σ : St} {tp : ThreadPool Exp} {i : ThreadId} {e₁ e : Exp}
    (hi : tp[i]? = some e₁) (he₁ : e₁ ≠ .ret) (he : ∀ n, e = .work n → ∃ m, e₁ = .work m) :
    groupInterp (GF := GF) σ tp ⊢ groupInterp σ (tp.set i e) := by
  unfold groupInterp
  iintro ⟨%hS, %l, Hl, %hl⟩
  isplitr
  · ipureintro
    exact hS.set hi he
  iexists l
  iframe Hl
  ipureintro
  exact hl.set hi he₁ e

/-- A worker that returns records it. -/
theorem groupInterp_finish {σ : St} {tp : ThreadPool Exp} {i : ThreadId} {n : Nat}
    (hi : tp[i]? = some (.work n)) :
    groupInterp (GF := GF) σ tp ⊢ |==> (groupInterp σ (tp.set i .ret) ∗ retRec i) := by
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

/-- The killer's step that sets the state to `false` records it. -/
theorem groupInterp_kill {σ : St} {tp : ThreadPool Exp} (hi : tp[0]? = some .kill) :
    groupInterp (GF := GF) σ tp ⊢ |==> (groupInterp false (tp.set 0 .ret) ∗ deadRec) := by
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

end

/-! ## The step rule -/

section Lifting
variable {GF : BundledGFunctors} [ModelGS Empty GF] [GroupGS GF]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Exp} {Φ : Unit → IProp GF}

/-- What a step of thread `i` from `e₁` proves at the state `σ₁`, the events `es` and the pool
`tp`: the premise of `lwp_lift_step_gen_si_late` for this language, after the state
interpretation. -/
def stepBody (s : Stuckness) (i : ThreadId) (E : CoPset) (e₁ : Exp) (Φ : Unit → IProp GF)
    (σ₁ : St) (es : List Empty) (tp : ThreadPool Exp) : IProp GF :=
  iprop(|={E,∅}=> ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
    ∀ (e₂ : Exp) (σ₂ : St), ⌜Step e₁ σ₁ e₂ σ₂⌝ ={∅}=∗
      ∃ G G', thCarriers i G ∗
        (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
      (thCarriers i G' -∗ alc iprop(|={∅}=> stateInterp σ₂ es (tp.set i e₂) ∗
        |={∅}=>m (Th.nodes tp.length (fun j =>
            ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i e₂, σ₂) j) ∗
          (Th.nodes tp.length (fun j =>
              Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i e₂, σ₂) j) -∗
            |={∅,E}=>m lWP e₂ @ s; i; E {{ Φ }})))))

/-- `lwp_lift_step_gen_si_late` for this language, which has no context, no fork, no witness and
no declared fairness assumption. -/
theorem lwp_step (he : toVal e₁ = none) :
    (∀ (σ₁ : St) (es : List Empty) (tp : ThreadPool Exp), ⌜tp[i]? = some e₁⌝ →
      stateInterp σ₁ es tp -∗ stepBody s i E e₁ Φ σ₁ es tp)
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_gen_si_late he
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
  imod H $$ %e₂ %σ₂ %hst with ⟨%G, %G', HG, HF, H⟩
  imod Fair.counts_none (GF := GF) (Idx := Empty) with Hc
  imodintro
  iexists G, G'
  iframe HG HF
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
  iintro HG - - - -
  ispecialize H $$ HG
  iapply alc_wand $$ [] H
  iintro H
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

end LantanaTest.CrashGroup
