import NoStepIndex.Tower.Registry
import NoStepIndex.Program.Adequacy

/-! # Adequacy of the weakest precondition, in the model

The in-logic half of adequacy (`NoStepIndex/Program/Adequacy.lean`) preserves the weakest
preconditions of a thread pool along its steps under masked updates; the model half
(`NoStepIndex/Tower/Registry.lean`) extracts a pure fact from a masked update proved from
ownership of a valid base. Composing the two, for any language, any state interpretation
(`ProgramG`), any domain `S` of invariant names and any decoder `d`:

* `wp_adequacy`: a weakest precondition of a pure postcondition `φ`, established (under a masked
  update, next to the state interpretation of the initial state `σ`) from a valid base, is
  *adequate*: every thread of every reachable thread pool is a value or reducible, and once the
  main thread is a value `v`, `φ v` holds;
* `wp_strong_adequacy`: the general form, for any postcondition `Φ`. At a reachable
  configuration `(es', σ')`, the state interpretation of `σ'` and the postconditions of the
  threads of `es'` that are values may be combined with the resources kept back at the start
  (a wand delivered next to the weakest precondition) to conclude a pure fact `ψ`, through a
  masked update that may end at any mask (so it may open invariants);
* `wp_invariance` (the state interpretation alone) and `wp_invariance_result` (the main thread's
  postcondition, once it is a value) are the two common instances of `wp_strong_adequacy`.

Progress ends at the empty mask (`wptp_progress_steps`), so the extraction of a pure fact needs
`fupd_soundness` for an update that ends at an arbitrary mask: `fupd_soundness_mask` (and its
form for any logic `Pred M` with a registry, `fupd_soundness_of_holds_mask`). -/

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA Pred BigSepL2
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

universe u

/-! ## Soundness of a masked update ending at any mask -/

section Soundness

/-- Adequacy of masked updates in any logic `Pred M` with a registry, for an update that ends at
any mask `E`: a pure fact proved under a masked update over the domain `S`, from the full mask
`S`, from a premise `P` that holds together with the pending cells and the enabled tokens of all
of `S`, is true. -/
theorem fupd_soundness_of_holds_mask {M : Type _} [UCMRA M] {Nm K : Type _}
    [Registry (Pred M) Nm K] {S E : NSet Nm} {d : K → Pred M} {P : Pred M} {φ : Prop}
    (hP : ∃ w, (iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) : Pred M).holds w)
    (h : P ⊢ fupd S d S E iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) ⊢ (|==> ⌜φ⌝ : Pred M) := by
    have h' := h
    unfold fupd at h'
    iintro ⟨HP, Hp, HE⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    ihave Hu := h' $$ HP
    imod Hu $$ [Hw HE] with ⟨_, _, %hφ⟩
    · isplitl [Hw]
      · iexact Hw
      · iexact HE
    imodintro
    ipureintro
    exact hφ
  obtain ⟨hv, hf⟩ := bupd_holds.mp (H w hw)
  obtain ⟨_, _, hx⟩ := hf unit (by rw [unit_right_id]; exact hv)
  exact hx.1

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u}

/-- Adequacy of masked updates ending at any mask: a pure fact proved under a masked update over
the domain `S`, from the full mask `S` to any mask `E`, from ownership of a valid base resource,
is true. -/
theorem fupd_soundness_mask {S E : NSet (IName I)} {d : Label I B U → IProp I B U} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownM (World.base b) ⊢ fupd S d S E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds_mask ⟨_, initW_holds hb⟩ h

end Soundness

/-! ## Adequacy of the weakest precondition -/

section Adequacy

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {S : NSet (IName I)} {d : Label I B U → IProp I B U}

/-- The weakest precondition of one thread is the weakest preconditions of the singleton thread
pool. -/
theorem wptp_singleton {e : Expr} {Φ : Val → IProp I B U} :
    wp S d S e Φ ⊣⊢ wptp S d [e] [Φ] :=
  (bigSepL2_singleton (Φ := fun _ e Φ => wp S d S e Φ)).symm

/-- Strong adequacy. Start from ownership of a valid base `b` and, under a masked update over the
domain `S`, establish the state interpretation of the initial state `σ`, the weakest
precondition of `e` with any postcondition `Φ`, and a wand `R` for the reachable configuration
`(es', σ')`. After any number of steps, the wand receives the state interpretation of `σ'` and
the postconditions of the threads of `es'` that are values (the main thread with `Φ`, the `nt`
forked threads with `forkPost`) and concludes the pure fact `ψ` by a masked update from `S` to
any mask `E`. Then `ψ` holds. -/
theorem wp_strong_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ wp S d S e Φ ∗
      ∀ nt, stateInterp σ' -∗
        ([∗list] e';Ψ ∈ es';Φ :: List.replicate nt forkPost, (toVal e').elim iprop(True) Ψ) -∗
          fupd S d S E iprop(⌜ψ⌝)))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ := by
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  refine fupd_soundness_mask (E := E) hb (h.trans (fupd_elim ?_))
  iintro ⟨HSI, Hwp, HR⟩
  imod wptp_steps (Φs := [Φ]) hn $$ [HSI Hwp] with ⟨%nt, HSI, Hwptp⟩
  · isplitl [HSI]
    · iexact HSI
    · iapply wptp_singleton.1
      iexact Hwp
  rw [List.singleton_append]
  imod wptp_postconditions $$ Hwptp with Hposts
  iapply HR $$ %nt HSI Hposts

/-- Invariance: a pure fact that follows from the state interpretation of a reachable state `σ'`
(and the resources kept back at the start) holds. -/
theorem wp_invariance {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ wp S d S e Φ ∗
      (stateInterp σ' -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ := by
  refine wp_strong_adequacy (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_right ?_)))) hsteps
  iintro HR %nt HSI -
  iapply HR $$ HSI

/-- Invariance at a result: once the main thread is the value `v` in the state `σ'`, a pure fact
that follows from the state interpretation of `σ'` and the main thread's postcondition at `v`
(and the resources kept back at the start) holds. -/
theorem wp_invariance_result {b : B} (hb : ✓ b) {e : Expr} {σ : State}
    {Φ : Val → IProp I B U} {v : Val} {es' : List Expr} {σ' : State} {E : NSet (IName I)}
    {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ wp S d S e Φ ∗
      (stateInterp σ' -∗ Φ v -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (ofVal v :: es', σ')) : ψ := by
  refine wp_strong_adequacy (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_right ?_)))) hsteps
  iintro HR %nt HSI Hposts
  icases bigSepL2_cons.1 $$ Hposts with ⟨HΦ, -⟩
  rw [toVal_coe, Option.elim_some]
  iapply HR $$ HSI HΦ

/-- Progress: every thread of every reachable thread pool is a value or reducible. -/
theorem wp_progress {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ wp S d S e Φ))
    {es' : List Expr} {σ' : State} (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  intro e' he'
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  refine fupd_soundness_mask (E := NSet.empty) hb (h.trans (fupd_elim ?_))
  exact (sep_mono_right wptp_singleton.1).trans (wptp_progress_steps hn he')

/-- Adequacy of the partial weakest precondition: a weakest precondition with a pure
postcondition `φ`, established under a masked update over the domain `S`, next to the state
interpretation of the initial state `σ`, from ownership of a valid base, is adequate. Every
thread of every thread pool reachable from `([e], σ)` is a value or reducible, and once the main
thread is a value `v`, `φ v` holds. -/
theorem wp_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : ownM (World.base b) ⊢
      fupd S d S S iprop(stateInterp σ ∗ wp S d S e (fun v => iprop(⌜φ v⌝)))) :
    ∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  intro es' σ' hsteps
  refine ⟨wp_progress hb h hsteps, fun v hv => ?_⟩
  obtain ⟨es'', rfl⟩ : ∃ es'', es' = ofVal v :: es'' := by
    cases es' with
    | nil => exact nomatch hv
    | cons e' es'' => exact ⟨es'', by rw [Option.some.inj hv]⟩
  refine wp_invariance_result (ψ := φ v) (E := S) hb
    (h.trans (fupd_mono ((sep_mono_right sep_emp.2).trans
      (sep_mono_right (sep_mono_right ?_))))) hsteps
  iintro - - %hφ
  ipureintro
  exact hφ

end Adequacy

end NoStepIndex
