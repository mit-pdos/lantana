module

public import NoStepIndex.ProgramLogic.Judgment.WeakestPre

/-! # Adequacy: the in-logic half

The weakest preconditions of a thread pool (`wptp`: the main thread first, the forked threads at
the postcondition `forkPost`, all at the mask `S`, the whole domain), against the empty interface
at the empty hypothesis, are preserved along the steps of the thread pool, entirely inside the
logic and for any `PROP`. The weakest precondition of a closed program is a fixed point of the
step functional of the program (`pwp_empty_fp`, `NoStepIndex/ProgramLogic/Judgment/Judgment.lean`), and every
statement here is a law of such a fixed point (`wpPre_fp_*`, `NoStepIndex/ProgramLogic/Judgment/Core.lean`):

* preservation: `wptp_step`, `wptp_steps` (`n` steps), `wptp_erasedSteps` (the reflexive
  transitive closure);
* progress: `wptp_progress`, `wptp_progress_steps` (every thread is a value or reducible);
* results: `wptp_result` (the main thread's postcondition once it is a value) and
  `wptp_postconditions` (every value's postcondition).

The extraction of the pure facts from the masked update needs a model and is not done here.
Progress ends at the empty mask: a non-value's weakest precondition opens the masked update to
`∅` and only gives it back after a step. So progress is stated thread by thread; the pure fact
is extracted once per thread. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode BigSepL BigSepL2
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- The weakest preconditions of a thread pool, against the empty interface at the empty
hypothesis, all at the mask `S`. -/
abbrev wptp (S : NSet Nm) (d : K → PROP) (es : List Expr) (Φs : List (Val → PROP)) : PROP :=
  iprop([∗list] e;Φ ∈ es;Φs, pwp S d ∅ ⊥ S e Φ)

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

/-- Preservation along the reflexive transitive closure of the thread-pool step relation. -/
theorem wptp_erasedSteps {es es' : List Expr} {σ σ' : State} {Φs : List (Val → PROP)}
    (h : (es, σ) -·->ₜₚ* (es', σ')) :
    stateInterp σ ∗ wptp S d es Φs ⊢
      fupd S d S S iprop(∃ nt, stateInterp σ' ∗ wptp S d es' (Φs ++ List.replicate nt forkPost)) :=
  have ⟨_, _, h⟩ := (erasedStep_nSteps _ _).1 h
  wptp_steps h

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

/-- Once the main thread is a value, its postcondition holds (with the state interpretation of
the final state). -/
theorem wptp_result {n : Nat} {es es' : List Expr} {σ σ' : State} {obs : List Obs} {v : Val}
    {Φ : Val → PROP} {Φs : List (Val → PROP)}
    (h : (es, σ) -<obs>->ₜₚ^[n] (ofVal v :: es', σ')) :
    stateInterp σ ∗ wptp S d es (Φ :: Φs) ⊢ fupd S d S S iprop(stateInterp σ' ∗ Φ v) := by
  iintro H
  imod wptp_steps h $$ H with ⟨%nt, HSI, H⟩
  rw [List.cons_append]
  icases bigSepL2_cons.1 $$ H with ⟨Hwp, -⟩
  imod (wpPre_fp_value (W := fun a => pwp S d ∅ ⊥ a.1 a.2.1 a.2.2) pwp_empty_fp).1 $$ Hwp
    with HΦ
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iexact HΦ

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

end NoStepIndex

end
