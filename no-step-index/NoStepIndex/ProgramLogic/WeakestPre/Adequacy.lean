module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import NoStepIndex.Model.Inv.Soundness

/-! # Adequacy of the weakest precondition

The weakest preconditions of a thread pool (`wptp`: the main thread, and the forked threads at
`forkPost`, all at the full mask `NSet.univ`), against the empty call specification at the empty
hypothesis, are preserved along its steps, inside the logic: each statement is a rule of a fixed
point of the step functional (`pwp_empty_fp`). Progress ends at the empty mask, since a non-value
opens the masked update to `∅` until its step, so it is stated thread by thread. A pure fact proved
under a masked update under the bound `β` from the full mask, at a decoder chosen after a basic
update, from a premise initial under `β` with every name enabled (`Initial`,
`fupd_soundness_of_holds`, `Model/Inv/Soundness.lean`) holds, which gives adequacy under every
bound, for any language and any state interpretation: no reachable thread is stuck and a result
satisfies the postcondition (`Adequate`, `pwp_adequacy`). Termination is in
`ProgramLogic/WeakestPre/TotalAdequacy.lean`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode BigSepL BigSepL2 Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]

section ThreadPool

variable [ProgramG (IProp I B GF) State Val] {β : Bound I} {d : Label I B GF U → IProp I B GF}

/-- The weakest preconditions of a thread pool, against the empty call specification at the empty
hypothesis, all at the full mask. -/
abbrev wptp (β : Bound I) (d : Label I B GF U → IProp I B GF) (es : List Expr)
    (Φs : List (Val → IProp I B GF)) : IProp I B GF :=
  iprop([∗list] e;Φ ∈ es;Φs, pwp β d ∅ ⊥ NSet.univ e Φ)

theorem wptp_singleton {e : Expr} {Φ : Val → IProp I B GF} :
    pwp β d ∅ ⊥ NSet.univ e Φ ⊣⊢ wptp β d [e] [Φ] :=
  (bigSepL2_singleton (Φ := fun _ e Φ => pwp β d ∅ ⊥ NSet.univ e Φ)).symm

/-! ## Preservation -/

/-- Preservation along one step; the forked threads are appended with the postcondition `forkPost`.
-/
theorem wptp_step {es es' : List Expr} {σ σ' : State} {obs : List Obs}
    {Φs : List (Val → IProp I B GF)} (h : (es, σ) -<obs>->ₜₚ (es', σ')) :
    stateInterp σ ∗ wptp β d es Φs ⊢
      fupd β d NSet.univ NSet.univ iprop(∃ nt, stateInterp σ' ∗
        wptp β d es' (Φs ++ List.replicate nt forkPost)) := by
  cases h with
  | atomic hstep es₁ es₂ =>
  rename_i e σ₀ e' σ₁ efs
  iintro ⟨HSI, Hwptp⟩
  icases bigSepL2_app_inv_left $$ Hwptp with ⟨%Φs1, %Φs2, %hΦs, Hwptp1, Hwptp2⟩
  icases bigSepL2_cons_inv_left $$ Hwptp2 with ⟨%Φ, %Φs2', %hΦs2, Hwp, Hwptp3⟩
  subst hΦs hΦs2
  icases bigSepL2_length $$ Hwptp1 with %hlen1
  imod wpPre_fp_step_inv (W := pwpConf β d ∅ ⊥) pwp_empty_fp hstep $$
    [$HSI $Hwp] with ⟨HSI, Hwp, Hefs⟩
  imodintro
  iexists efs.length
  iframe HSI
  iapply (bigSepL2_append (Or.inr (List.length_replicate ..).symm)).2
  isplitl [Hwptp1 Hwp Hwptp3]
  · iapply (bigSepL2_append (Or.inl hlen1)).2
    iframe Hwptp1
    iapply bigSepL2_cons.2
    iframe Hwp Hwptp3
  · iapply bigSepL2_replicate_right.2 $$ Hefs

private theorem wptp_steps_aux {n : Nat} {ρ ρ' : List Expr × State} {obs : List Obs}
    (h : ρ -<obs>->ₜₚ^[n] ρ') {Φs : List (Val → IProp I B GF)} :
    stateInterp ρ.2 ∗ wptp β d ρ.1 Φs ⊢
      fupd β d NSet.univ NSet.univ iprop(∃ nt, stateInterp ρ'.2 ∗
        wptp β d ρ'.1 (Φs ++ List.replicate nt forkPost)) := by
  induction h generalizing Φs with
  | refl ρ =>
    iintro ⟨HSI, H⟩
    imodintro
    iexists 0
    rw [List.replicate_zero, List.append_nil]
    iframe HSI H
  | cons hstep _ ih =>
    iintro H
    imod wptp_step hstep $$ H with ⟨%nt₁, H⟩
    imod ih $$ H with ⟨%nt₂, HSI, H⟩
    imodintro
    iexists nt₁ + nt₂
    rw [← List.replicate_append_replicate, ← List.append_assoc]
    iframe HSI H

theorem wptp_steps {n : Nat} {es es' : List Expr} {σ σ' : State} {obs : List Obs}
    {Φs : List (Val → IProp I B GF)} (h : (es, σ) -<obs>->ₜₚ^[n] (es', σ')) :
    stateInterp σ ∗ wptp β d es Φs ⊢
      fupd β d NSet.univ NSet.univ iprop(∃ nt, stateInterp σ' ∗
        wptp β d es' (Φs ++ List.replicate nt forkPost)) :=
  wptp_steps_aux h

/-! ## Progress -/

/-- A thread is a value or reducible in the current state; the mask ends at `∅`. -/
theorem pwp_not_stuck {E : NSet Name} {e : Expr} {σ : State} {Φ : Val → IProp I B GF} :
    stateInterp σ ∗ pwp β d ∅ ⊥ E e Φ ⊢ fupd β d E ∅ iprop(⌜NotStuck (e, σ)⌝) := by
  cases h : toVal e with
  | some v =>
    iintro -
    imod fupd_mask_subset (β := β) (d := d) empty_subset with -
    ipureintro
    exact Or.inl (by rw [h]; rfl)
  | none =>
    iintro ⟨HSI, H⟩
    icases (wpPre_fp_of_toVal_none (W := pwpConf β d ∅ ⊥) pwp_empty_fp
      h).1 $$ H with H
    imod H $$ HSI with ⟨%hred, -⟩
    ipureintro
    exact Or.inr hred

/-- Progress: every thread of the pool is a value or reducible in the current state. -/
theorem wptp_progress {es : List Expr} {σ : State} {Φs : List (Val → IProp I B GF)} {e : Expr}
    (he : e ∈ es) :
    stateInterp σ ∗ wptp β d es Φs ⊢ fupd β d NSet.univ ∅ iprop(⌜NotStuck (e, σ)⌝) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  iintro ⟨HSI, H⟩
  icases bigSepL2_lookup_left hi $$ H with ⟨%Φ, %-, H⟩
  iapply pwp_not_stuck
  iframe HSI H

theorem wptp_progress_steps {n : Nat} {es es' : List Expr} {σ σ' : State} {obs : List Obs}
    {Φs : List (Val → IProp I B GF)} {e : Expr} (h : (es, σ) -<obs>->ₜₚ^[n] (es', σ'))
    (he : e ∈ es') :
    stateInterp σ ∗ wptp β d es Φs ⊢ fupd β d NSet.univ ∅ iprop(⌜NotStuck (e, σ')⌝) := by
  iintro H
  imod wptp_steps h $$ H with ⟨%nt, H⟩
  iapply wptp_progress he $$ H

/-! ## Results -/

theorem wptp_postconditions {es : List Expr} {Φs : List (Val → IProp I B GF)} :
    wptp β d es Φs ⊢
      fupd β d NSet.univ NSet.univ iprop([∗list] e;Φ ∈ es;Φs, (toVal e).elim iprop(True) Φ) := by
  induction es generalizing Φs with
  | nil =>
    cases Φs with
    | nil => exact fupd_intro
    | cons => exact false_elim
  | cons e es ih =>
    iintro H
    icases bigSepL2_cons_inv_left $$ H with ⟨%Φ, %Φs', %hΦs, Hwp, H⟩
    subst hΦs
    imod ih $$ H with H
    iapply fupd_mono bigSepL2_cons.2
    isplitr [H]
    · cases h : toVal e with
      | none =>
        simp only [Option.elim_none]
        imodintro
        ipureintro
        trivial
      | some v =>
        obtain rfl := coe_of_toVal_eq_some h
        imod (wpPre_fp_value (W := pwpConf β d ∅ ⊥) pwp_empty_fp).1 $$ Hwp
    with HΦ
        imodintro
        simp only [Option.elim_some]
        iexact HΦ
    · imodintro
      iexact H

end ThreadPool

/-! ## Adequate programs -/

/-- The program `e` run from the state `σ` is adequate for `φ`: no thread of a thread pool reachable
from `[e]` is stuck, and a value that the main thread returns satisfies `φ`. It is Iris-Lean's
`adequate` at `NotStuck`, which lives with its step-indexed weakest precondition. -/
structure Adequate (e : Expr) (σ : State) (φ : Val → Prop) : Prop where
  /-- No thread of a reachable thread pool is stuck. -/
  not_stuck : ∀ {es' σ'}, ([e], σ) -·->ₜₚ* (es', σ') → ∀ e' ∈ es', NotStuck (e', σ')
  /-- A value that the main thread of a reachable thread pool returns satisfies `φ`. -/
  result : ∀ {v es' σ'}, ([e], σ) -·->ₜₚ* (ofVal v :: es', σ') → φ v

/-! ## Adequacy under a bound -/

section Adequacy

variable [ProgramG (IProp I B GF) State Val] {β : Bound I} {P : IProp I B GF}

/-- Strong adequacy: from a premise `P` initial under the bound `β` (`hP`), under a basic update to
a decoder and a postcondition `Φ` and a masked update under `β` at that decoder from the full mask,
the state interpretation of `σ`, the weakest precondition of `e` with postcondition `Φ` and a wand
that, at a reachable configuration, takes the state interpretation and the postconditions of the
threads that are values to the pure fact `ψ` through a masked update ending at any mask. Then `ψ`
holds. -/
theorem pwp_strong_adequacy (hP : Initial β P) {e : Expr} {σ : State}
    {es' : List Expr} {σ' : State} {E : NSet Name} {ψ : Prop}
    (h : P ⊢ |==> ∃ (d : Label I B GF U → IProp I B GF) (Φ : Val → IProp I B GF),
      fupd β d NSet.univ NSet.univ iprop(stateInterp σ ∗ pwp β d ∅ ⊥ NSet.univ e Φ ∗
        ∀ nt, stateInterp σ' -∗
          ([∗list] e';Ψ ∈ es';Φ :: List.replicate nt forkPost, (toVal e').elim iprop(True) Ψ) -∗
            fupd β d NSet.univ E iprop(⌜ψ⌝)))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ := by
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  refine fupd_soundness_of_holds (E := E) hP
    (h.trans (bupd_mono (exists_mono fun _ => exists_elim fun Φ => fupd_elim ?_)))
  iintro ⟨HSI, Hwp, HR⟩
  imod wptp_steps (Φs := [Φ]) hn $$ [HSI Hwp] with ⟨%nt, HSI, Hwptp⟩
  · iframe HSI
    iapply wptp_singleton.1 $$ Hwp
  rw [List.singleton_append]
  imod wptp_postconditions $$ Hwptp with Hposts
  iapply HR $$ %nt HSI Hposts

/-- Invariance at a result: once the main thread is a value `v`, a pure fact that follows from the
state interpretation and its postcondition at `v`, chosen with the decoder, holds. -/
theorem pwp_invariance_result (hP : Initial β P) {e : Expr} {σ : State}
    {v : Val} {es' : List Expr} {σ' : State} {E : NSet Name} {ψ : Prop}
    (h : P ⊢ |==> ∃ (d : Label I B GF U → IProp I B GF) (Φ : Val → IProp I B GF),
      fupd β d NSet.univ NSet.univ iprop(stateInterp σ ∗ pwp β d ∅ ⊥ NSet.univ e Φ ∗
        (stateInterp σ' -∗ Φ v -∗ fupd β d NSet.univ E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (ofVal v :: es', σ')) : ψ := by
  refine pwp_strong_adequacy (E := E) hP (h.trans (bupd_mono (exists_mono fun _ =>
    exists_mono fun _ => fupd_mono (sep_mono_right (sep_mono_right ?_))))) hsteps
  iintro HR %nt HSI Hposts
  icases bigSepL2_cons.1 $$ Hposts with ⟨HΦ, -⟩
  rw [toVal_coe, Option.elim_some]
  iapply HR $$ HSI HΦ

/-- Progress: every thread of every reachable thread pool is a value or reducible. -/
theorem pwp_progress (hP : Initial β P) {e : Expr} {σ : State} {Φ : Val → IProp I B GF}
    (h : P ⊢ |==> ∃ d : Label I B GF U → IProp I B GF,
      fupd β d NSet.univ NSet.univ iprop(stateInterp σ ∗ pwp β d ∅ ⊥ NSet.univ e Φ))
    {es' : List Expr} {σ' : State} (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  intro e' he'
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  exact fupd_soundness_of_holds (E := ∅) hP (h.trans (bupd_mono (exists_mono fun _ =>
    fupd_elim ((sep_mono_right wptp_singleton.1).trans (wptp_progress_steps hn he')))))

/-- Adequacy: a weakest precondition against `∅` at the empty hypothesis at the full mask with a
pure postcondition `φ`, established under a masked update from the full mask next to the state
interpretation of `σ`, at a decoder chosen after a basic update, from a premise initial under the
bound, is adequate for `φ`. -/
theorem pwp_adequacy (hP : Initial β P) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : P ⊢ |==> ∃ d : Label I B GF U → IProp I B GF, fupd β d NSet.univ NSet.univ
      iprop(stateInterp σ ∗ pwp β d ∅ ⊥ NSet.univ e (fun v => iprop(⌜φ v⌝)))) :
    Adequate e σ φ where
  not_stuck := pwp_progress hP h
  result {v} _ _ hsteps := by
    refine pwp_invariance_result (ψ := φ v) (E := NSet.univ) hP (h.trans (bupd_mono
      (exists_mono fun _ => exists_intro_trans (fun v => iprop(⌜φ v⌝)) (fupd_mono
        ((sep_mono_right sep_emp.2).trans (sep_mono_right (sep_mono_right ?_))))))) hsteps
    iintro - - %hφ
    ipureintro
    exact hφ

end Adequacy

end NoStepIndex

end
