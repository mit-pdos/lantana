import NoStepIndex.ProgramLogic.Judgment.Judgment
import NoStepIndex.Model.Inv.Soundness

/-! # Adequacy of the weakest precondition

**The in-logic half.** The weakest preconditions of a thread pool (`wptp`: the main thread first,
the forked threads at the postcondition `forkPost`, all at the mask `S`, the whole domain),
against the empty interface at the empty hypothesis, are preserved along the steps of the thread
pool, entirely inside the logic and for any `PROP`. The weakest precondition of a closed program
is a fixed point of the step functional of the program (`pwp_empty_fp`,
`ProgramLogic/Judgment/Judgment.lean`), and every statement here is a law of such a fixed point
(`wpPre_fp_*`, `ProgramLogic/Judgment/Core.lean`):

* preservation: `wptp_step`, `wptp_steps` (`n` steps);
* progress: `wptp_progress`, `wptp_progress_steps` (every thread is a value or reducible);
* results: `wptp_postconditions` (the postcondition of every thread that is a value).

Progress ends at the empty mask: a non-value's weakest precondition opens the masked update to
`∅` and only gives it back after a step. So progress is stated thread by thread; the pure fact
is extracted once per thread.

**The model half.** In a logic `Pred M` with a registry, a pure fact proved under a masked
update from a premise `P` is true when `P` holds together with the unregistered cells and the
enabled tokens of the whole domain `S` (`fupd_soundness_of_holds`, `Model/Inv/Soundness.lean`).
Each model of the registry has such a world for the ownership of a valid base, its initial world:
`initW_holds` in the tower (`Model/InvTower/Registry.lean`), `Flat.initW_holds` on the flat
world (`Model/Inv/Flat.lean`). For any language and any state interpretation (`ProgramG`):

* `pwp_adequacy`: a weakest precondition against the empty interface at the empty hypothesis
  (`pwp S d ∅ ⊥`) of a pure postcondition `φ`, established (under a masked update, next to the
  state interpretation of the initial state `σ`) from such a premise, is *adequate*: every thread
  of every reachable thread pool is a value or reducible, and once the main thread is a value
  `v`, `φ v` holds;
* `pwp_strong_adequacy`: the general form, for any postcondition `Φ`. At a reachable
  configuration `(es', σ')`, the state interpretation of `σ'` and the postconditions of the
  threads of `es'` that are values may be combined with the resources kept back at the start
  (a wand delivered next to the weakest precondition) to conclude a pure fact `ψ`, through a
  masked update that may end at any mask (so it may open invariants);
* `pwp_invariance_result` (the main thread's postcondition, once it is a value) and
  `pwp_progress` (progress alone) are the instances of `pwp_strong_adequacy` that
  `pwp_adequacy` combines.

Termination is in `ProgramLogic/Judgment/Total/Adequacy.lean` (`twp_total`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL BigSepL2
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {Nm K : Type _}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]

section InLogic

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K]
  [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- The weakest preconditions of a thread pool, against the empty interface at the empty
hypothesis, all at the mask `S`. -/
abbrev wptp (S : NSet Nm) (d : K → PROP) (es : List Expr) (Φs : List (Val → PROP)) : PROP :=
  iprop([∗list] e;Φ ∈ es;Φs, pwp S d ∅ ⊥ S e Φ)

omit [BIAffine PROP] in
/-- The weakest precondition of one thread is the weakest preconditions of the singleton thread
pool. -/
theorem wptp_singleton {e : Expr} {Φ : Val → PROP} : pwp S d ∅ ⊥ S e Φ ⊣⊢ wptp S d [e] [Φ] :=
  (bigSepL2_singleton (Φ := fun _ e Φ => pwp S d ∅ ⊥ S e Φ)).symm

/-! ## Preservation -/

/-- Preservation along one step of the thread pool; the forked threads are appended with the
postcondition `forkPost`. -/
theorem wptp_step {es es' : List Expr} {σ σ' : State} {obs : List Obs}
    {Φs : List (Val → PROP)} (h : (es, σ) -<obs>->ₜₚ (es', σ')) :
    stateInterp σ ∗ wptp S d es Φs ⊢
      fupd S d S S iprop(∃ nt, stateInterp σ' ∗
        wptp S d es' (Φs ++ List.replicate nt forkPost)) := by
  cases h with
  | atomic hstep t₁ t₂ =>
  rename_i e σ₀ e' σ₁ efs
  iintro ⟨HSI, Hwptp⟩
  icases bigSepL2_app_inv_left $$ Hwptp with ⟨%Φs1, %Φs2, %hΦs, Hwptp1, Hwptp2⟩
  icases bigSepL2_cons_inv_left $$ Hwptp2 with ⟨%Φ, %Φs2', %hΦs2, Hwp, Hwptp3⟩
  subst hΦs hΦs2
  icases bigSepL2_length $$ Hwptp1 with %hlen1
  imod wpPre_fp_step_inv (W := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) pwp_empty_fp hstep $$
    [HSI Hwp] with ⟨HSI, Hwp, Hefs⟩
  · isplitl [HSI]
    · iexact HSI
    · iexact Hwp
  imodintro
  iexists efs.length
  isplitl [HSI]
  · iexact HSI
  iapply (bigSepL2_append (Or.inr (List.length_replicate ..).symm)).2
  isplitl [Hwptp1 Hwp Hwptp3]
  · iapply (bigSepL2_append (Or.inl hlen1)).2
    isplitl [Hwptp1]
    · iexact Hwptp1
    · iapply bigSepL2_cons.2
      isplitl [Hwp]
      · iexact Hwp
      · iexact Hwptp3
  · iapply bigSepL2_replicate_right.2
    iexact Hefs

private theorem wptp_steps_aux {n : Nat} {ρ ρ' : List Expr × State} {obs : List Obs}
    (h : ρ -<obs>->ₜₚ^[n] ρ') {Φs : List (Val → PROP)} :
    stateInterp ρ.2 ∗ wptp S d ρ.1 Φs ⊢
      fupd S d S S iprop(∃ nt, stateInterp ρ'.2 ∗
        wptp S d ρ'.1 (Φs ++ List.replicate nt forkPost)) := by
  induction h generalizing Φs with
  | refl ρ =>
    iintro ⟨HSI, H⟩
    imodintro
    iexists 0
    rw [List.replicate_zero, List.append_nil]
    isplitl [HSI]
    · iexact HSI
    · iexact H
  | cons hstep _ ih =>
    iintro H
    imod wptp_step hstep $$ H with ⟨%nt₁, H⟩
    imod ih $$ H with ⟨%nt₂, HSI, H⟩
    imodintro
    iexists nt₁ + nt₂
    rw [← List.replicate_append_replicate, ← List.append_assoc]
    isplitl [HSI]
    · iexact HSI
    · iexact H

/-- Preservation along `n` steps of the thread pool. -/
theorem wptp_steps {n : Nat} {es es' : List Expr} {σ σ' : State} {obs : List Obs}
    {Φs : List (Val → PROP)} (h : (es, σ) -<obs>->ₜₚ^[n] (es', σ')) :
    stateInterp σ ∗ wptp S d es Φs ⊢
      fupd S d S S iprop(∃ nt, stateInterp σ' ∗ wptp S d es' (Φs ++ List.replicate nt forkPost)) :=
  wptp_steps_aux h

/-! ## Progress -/

/-- A thread's weakest precondition makes it a value or reducible in the current state. The
mask ends at `∅`. -/
theorem pwp_not_stuck {E : NSet Nm} {e : Expr} {σ : State} {Φ : Val → PROP} :
    stateInterp σ ∗ pwp S d ∅ ⊥ E e Φ ⊢ fupd S d E NSet.empty iprop(⌜NotStuck (e, σ)⌝) := by
  cases h : toVal e with
  | some v =>
    iintro -
    imod fupd_mask_subset (S := S) (d := d) (NSet.empty_subset E) with -
    ipureintro
    exact Or.inl (by rw [h]; rfl)
  | none =>
    iintro ⟨HSI, H⟩
    icases (wpPre_fp_of_toVal_none (W := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) pwp_empty_fp
      h).1 $$ H with H
    imod H $$ HSI with ⟨%hred, -⟩
    ipureintro
    exact Or.inr hred

/-- Progress: every thread of the pool is a value or reducible in the current state. -/
theorem wptp_progress {es : List Expr} {σ : State} {Φs : List (Val → PROP)} {e : Expr}
    (he : e ∈ es) :
    stateInterp σ ∗ wptp S d es Φs ⊢ fupd S d S NSet.empty iprop(⌜NotStuck (e, σ)⌝) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  iintro ⟨HSI, H⟩
  icases bigSepL2_lookup_left hi $$ H with ⟨%Φ, %-, H⟩
  iapply pwp_not_stuck
  isplitl [HSI]
  · iexact HSI
  · iexact H

/-- Progress after `n` steps of the thread pool. -/
theorem wptp_progress_steps {n : Nat} {es es' : List Expr} {σ σ' : State} {obs : List Obs}
    {Φs : List (Val → PROP)} {e : Expr} (h : (es, σ) -<obs>->ₜₚ^[n] (es', σ')) (he : e ∈ es') :
    stateInterp σ ∗ wptp S d es Φs ⊢ fupd S d S NSet.empty iprop(⌜NotStuck (e, σ')⌝) := by
  iintro H
  imod wptp_steps h $$ H with ⟨%nt, H⟩
  iapply wptp_progress he
  iexact H

/-! ## Results -/

/-- The postconditions of the threads that are values. -/
theorem wptp_postconditions {es : List Expr} {Φs : List (Val → PROP)} :
    wptp S d es Φs ⊢
      fupd S d S S iprop([∗list] e;Φ ∈ es;Φs, (toVal e).elim iprop(True) Φ) := by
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
        imod (wpPre_fp_value (W := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) pwp_empty_fp).1 $$ Hwp
    with HΦ
        imodintro
        simp only [Option.elim_some]
        iexact HΦ
    · imodintro
      iexact H

end InLogic

/-! ## Adequacy in a model -/

section Model

variable {M : Type _} [UCMRA M] [Registry (Pred M) Nm K] [ProgramG (Pred M) State Val]
  {S : NSet Nm} {d : K → Pred M} {P : Pred M}

/-- Strong adequacy. Start from a premise `P` that holds together with the unregistered cells and
the enabled tokens of the whole domain `S`, and, under a masked update over `S`, establish the
state interpretation of the initial state `σ`, the weakest precondition of `e` with any
postcondition `Φ`, and a wand `R` for the reachable configuration `(es', σ')`. After any number
of steps, the wand receives the state interpretation of `σ'` and the postconditions of the
threads of `es'` that are values (the main thread with `Φ`, the `nt` forked threads with
`forkPost`) and concludes the pure fact `ψ` by a masked update from `S` to any mask `E`. Then
`ψ` holds. -/
theorem pwp_strong_adequacy (hP : ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w)
    {e : Expr} {σ : State} {Φ : Val → Pred M} {es' : List Expr} {σ' : State} {E : NSet Nm}
    {ψ : Prop}
    (h : P ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
      ∀ nt, stateInterp σ' -∗
        ([∗list] e';Ψ ∈ es';Φ :: List.replicate nt forkPost, (toVal e').elim iprop(True) Ψ) -∗
          fupd S d S E iprop(⌜ψ⌝)))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ := by
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  refine fupd_soundness_of_holds (E := E) hP (h.trans (fupd_elim ?_))
  iintro ⟨HSI, Hwp, HR⟩
  imod wptp_steps (Φs := [Φ]) hn $$ [HSI Hwp] with ⟨%nt, HSI, Hwptp⟩
  · isplitl [HSI]
    · iexact HSI
    · iapply wptp_singleton.1
      iexact Hwp
  rw [List.singleton_append]
  imod wptp_postconditions $$ Hwptp with Hposts
  iapply HR $$ %nt HSI Hposts

/-- Invariance at a result: once the main thread is the value `v` in the state `σ'`, a pure fact
that follows from the state interpretation of `σ'` and the main thread's postcondition at `v`
(and the resources kept back at the start) holds. -/
theorem pwp_invariance_result
    (hP : ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w) {e : Expr} {σ : State}
    {Φ : Val → Pred M} {v : Val} {es' : List Expr} {σ' : State} {E : NSet Nm} {ψ : Prop}
    (h : P ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
      (stateInterp σ' -∗ Φ v -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (ofVal v :: es', σ')) : ψ := by
  refine pwp_strong_adequacy (E := E) hP
    (h.trans (fupd_mono (sep_mono_right (sep_mono_right ?_)))) hsteps
  iintro HR %nt HSI Hposts
  icases bigSepL2_cons.1 $$ Hposts with ⟨HΦ, -⟩
  rw [toVal_coe, Option.elim_some]
  iapply HR $$ HSI HΦ

/-- Progress: every thread of every reachable thread pool is a value or reducible. -/
theorem pwp_progress (hP : ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w)
    {e : Expr} {σ : State} {Φ : Val → Pred M}
    (h : P ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ))
    {es' : List Expr} {σ' : State} (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  intro e' he'
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  refine fupd_soundness_of_holds (E := NSet.empty) hP (h.trans (fupd_elim ?_))
  exact (sep_mono_right wptp_singleton.1).trans (wptp_progress_steps hn he')

/-- Adequacy: a weakest precondition against the empty interface, at the empty hypothesis, with
a pure postcondition `φ`, established under a masked update over the domain `S`, next to the
state interpretation of the initial state `σ`, from a premise `P` that holds together with the
unregistered cells and the enabled tokens of the whole domain, is adequate. Every thread of every
thread pool reachable from `([e], σ)` is a value or reducible, and once the main thread is a value
`v`, `φ v` holds. -/
theorem pwp_adequacy (hP : ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w)
    {e : Expr} {σ : State} {φ : Val → Prop}
    (h : P ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e (fun v => iprop(⌜φ v⌝)))) :
    ∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  intro es' σ' hsteps
  refine ⟨pwp_progress hP h hsteps, fun v hv => ?_⟩
  obtain ⟨es'', rfl⟩ : ∃ es'', es' = ofVal v :: es'' := by
    cases es' with
    | nil => exact nomatch hv
    | cons e' es'' => exact ⟨es'', by rw [Option.some.inj hv]⟩
  refine pwp_invariance_result (ψ := φ v) (E := S) hP
    (h.trans (fupd_mono ((sep_mono_right sep_emp.2).trans
      (sep_mono_right (sep_mono_right ?_))))) hsteps
  iintro - - %hφ
  ipureintro
  exact hφ

end Model

end NoStepIndex
