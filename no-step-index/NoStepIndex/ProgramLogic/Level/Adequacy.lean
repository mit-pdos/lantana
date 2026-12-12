module

public import NoStepIndex.Model.InvTower.Registry
public import NoStepIndex.ProgramLogic.Judgment.Adequacy
public import NoStepIndex.ProgramLogic.Judgment.Total.Adequacy

/-! # Adequacy of the weakest precondition, in the model

The in-logic half of adequacy (`NoStepIndex/ProgramLogic/Judgment/Adequacy.lean`) preserves the weakest
preconditions of a thread pool along its steps under masked updates; the model half
(`NoStepIndex/Model/InvTower/Registry.lean`) extracts a pure fact from a masked update proved from
ownership of a valid base. Composing the two, for any language, any state interpretation
(`ProgramG`), any domain `S` of invariant names and any decoder `d`:

* `pwp_adequacy`: a weakest precondition against the empty interface at the empty hypothesis
  (`pwp S d ∅ ⊥`, `NoStepIndex/ProgramLogic/Judgment/Judgment.lean`) of a pure postcondition `φ`,
  established (under a masked update, next to the state interpretation of the initial state
  `σ`) from a valid base, is *adequate*: every thread of every reachable thread pool is a value
  or reducible, and once the main thread is a value `v`, `φ v` holds;
* `pwp_strong_adequacy`: the general form, for any postcondition `Φ`. At a reachable
  configuration `(es', σ')`, the state interpretation of `σ'` and the postconditions of the
  threads of `es'` that are values may be combined with the resources kept back at the start
  (a wand delivered next to the weakest precondition) to conclude a pure fact `ψ`, through a
  masked update that may end at any mask (so it may open invariants);
* `pwp_invariance` (the state interpretation alone), `pwp_invariance_result` (the main thread's
  postcondition, once it is a value) and `pwp_progress` (progress alone) are the common
  instances of `pwp_strong_adequacy`;
* `twp_total`: a total weakest precondition, established in the same way, terminates (the thread
  pool is strongly normalizing, forked threads included), and `twp_adequacy` adds the adequacy
  of `pwp_adequacy`.

A program verified against an interface is first linked (`pwp_link`, `CallSpec.pwp_link_call`).

Progress ends at the empty mask (`wptp_progress_steps`), so the extraction of a pure fact needs
`fupd_soundness` for an update that ends at an arbitrary mask: `fupd_soundness_mask`
(`NoStepIndex/Model/InvTower/Registry.lean`), from its form for any logic `Pred M` with a registry,
`fupd_soundness_of_holds` (`NoStepIndex/Model/Inv/Plain.lean`).

Termination goes through the total weakest precondition of a thread pool, `twptp`, which is
generic over the logic and is defined, with its laws, in
`NoStepIndex/ProgramLogic/Judgment/Total/Adequacy.lean`; the model half of termination is here. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA Pred BigSepL2
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

universe u v

/-! ## Adequacy of the weakest precondition -/

section Adequacy

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {S : NSet (IName I)} {d : Label I B GF U → IProp I B GF}

/-- The weakest precondition of one thread is the weakest preconditions of the singleton thread
pool. -/
theorem wptp_singleton {e : Expr} {Φ : Val → IProp I B GF} :
    pwp S d ∅ ⊥ S e Φ ⊣⊢ wptp S d [e] [Φ] :=
  (bigSepL2_singleton (Φ := fun _ e Φ => pwp S d ∅ ⊥ S e Φ)).symm

/-- Strong adequacy. Start from ownership of a valid base `b` and, under a masked update over the
domain `S`, establish the state interpretation of the initial state `σ`, the weakest
precondition of `e` with any postcondition `Φ`, and a wand `R` for the reachable configuration
`(es', σ')`. After any number of steps, the wand receives the state interpretation of `σ'` and
the postconditions of the threads of `es'` that are values (the main thread with `Φ`, the `nt`
forked threads with `forkPost`) and concludes the pure fact `ψ` by a masked update from `S` to
any mask `E`. Then `ψ` holds. -/
theorem pwp_strong_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B GF}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownBase b ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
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
theorem pwp_invariance {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B GF}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownBase b ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
      (stateInterp σ' -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ := by
  refine pwp_strong_adequacy (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_right ?_)))) hsteps
  iintro HR %nt HSI -
  iapply HR $$ HSI

/-- Invariance at a result: once the main thread is the value `v` in the state `σ'`, a pure fact
that follows from the state interpretation of `σ'` and the main thread's postcondition at `v`
(and the resources kept back at the start) holds. -/
theorem pwp_invariance_result {b : B} (hb : ✓ b) {e : Expr} {σ : State}
    {Φ : Val → IProp I B GF} {v : Val} {es' : List Expr} {σ' : State} {E : NSet (IName I)}
    {ψ : Prop}
    (h : ownBase b ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
      (stateInterp σ' -∗ Φ v -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (ofVal v :: es', σ')) : ψ := by
  refine pwp_strong_adequacy (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_right ?_)))) hsteps
  iintro HR %nt HSI Hposts
  icases bigSepL2_cons.1 $$ Hposts with ⟨HΦ, -⟩
  rw [toVal_coe, Option.elim_some]
  iapply HR $$ HSI HΦ

/-- Progress: every thread of every reachable thread pool is a value or reducible. -/
theorem pwp_progress {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B GF}
    (h : ownBase b ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ))
    {es' : List Expr} {σ' : State} (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  intro e' he'
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  refine fupd_soundness_mask (E := NSet.empty) hb (h.trans (fupd_elim ?_))
  exact (sep_mono_right wptp_singleton.1).trans (wptp_progress_steps hn he')

/-- Adequacy: a weakest precondition against the empty interface, at the empty hypothesis, with
a pure postcondition `φ`, established under a masked update over the domain `S`, next to the
state interpretation of the initial state `σ`, from ownership of a valid base, is adequate.
Every thread of every thread pool reachable from `([e], σ)` is a value or reducible, and once
the main thread is a value `v`, `φ v` holds. -/
theorem pwp_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : ownBase b ⊢
      fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e (fun v => iprop(⌜φ v⌝)))) :
    ∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  intro es' σ' hsteps
  refine ⟨pwp_progress hb h hsteps, fun v hv => ?_⟩
  obtain ⟨es'', rfl⟩ : ∃ es'', es' = ofVal v :: es'' := by
    cases es' with
    | nil => exact nomatch hv
    | cons e' es'' => exact ⟨es'', by rw [Option.some.inj hv]⟩
  refine pwp_invariance_result (ψ := φ v) (E := S) hb
    (h.trans (fupd_mono ((sep_mono_right sep_emp.2).trans
      (sep_mono_right (sep_mono_right ?_))))) hsteps
  iintro - - %hφ
  ipureintro
  exact hφ

end Adequacy

/-! ## Total correctness: termination

The total weakest precondition (`twp`, a least fixed point) forbids infinite executions. The
argument follows Iris (`iris/program_logic/total_adequacy.v`; Iris-Lean's
`Iris/ProgramLogic/TotalAdequacy.lean`), with Knaster–Tarski induction for the least fixed
points and no later modality: the total weakest precondition of a thread pool `twptp` (a least
fixed point over thread pools, `twptpPre`, in `NoStepIndex/ProgramLogic/Judgment/Total/Adequacy.lean`) is
invariant under permutation (`twptp_perm`) and closed under concatenation (`twptp_app`), it
follows from the total weakest precondition of a thread (`twp_twptp`), and it gives strong
normalization of the thread pool from any state, under a masked update (`twptp_total`). The pure
fact is extracted for all the successors of a configuration at once by `fupd_pure_forall`, a law
of masked updates in any logic with a registry (`NoStepIndex/Model/Inv/Plain.lean`). -/

section Termination

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {S : NSet (IName I)} {d : Label I B GF U → IProp I B GF}

/-- The total weakest precondition of a thread pool makes it strongly normalizing from any state
allowed by the state interpretation, under a masked update. -/
theorem twptp_total (t : List Expr) :
    twptp S d t ⊢ ∀ σ, stateInterp σ -∗
      fupd S d S S iprop(⌜Relation.StronglyNormalizing ErasedStep (t, σ)⌝) := by
  refine twptp_ind (X := fun t => iprop(∀ σ, stateInterp σ -∗
    fupd S d S S iprop(⌜Relation.StronglyNormalizing ErasedStep (t, σ)⌝))) (fun t => ?_) t
  refine forall_intro fun σ => wand_intro ?_
  refine Entails.trans ?_ (fupd_mono (pure_mono
    fun (h : ∀ x : {y // ErasedStep (t, σ) y}, Relation.StronglyNormalizing ErasedStep x.1) =>
      Acc.intro _ fun y hy => h ⟨y, hy⟩))
  refine Entails.trans ?_ fupd_pure_forall
  refine forall_intro fun x => ?_
  obtain ⟨⟨t₂, σ₂⟩, obs, hs⟩ := x
  dsimp only
  iintro H
  imod twptpPre_elim hs $$ H with ⟨HSI, HX⟩
  iapply HX $$ %σ₂ HSI

/-- Total adequacy: a total weakest precondition, established under a masked update over the
domain `S`, next to the state interpretation of the initial state `σ`, from ownership of a valid
base, terminates: the thread pool `[e]` is strongly normalizing from `σ` (every execution,
forked threads included, is finite). -/
theorem twp_total {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B GF}
    (h : ownBase b ⊢ fupd S d S S iprop(stateInterp σ ∗ twp S d S e Φ)) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) := by
  refine fupd_soundness hb (h.trans (fupd_elim ?_))
  iintro ⟨HSI, Htwp⟩
  ihave Ht := twp_twptp $$ Htwp
  ihave H := twptp_total [e] $$ Ht
  iapply H $$ %σ HSI

/-- Adequacy of the total weakest precondition: a total weakest precondition with a pure
postcondition `φ`, established as in `pwp_adequacy`, is adequate and terminates. -/
theorem twp_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : ownBase b ⊢
      fupd S d S S iprop(stateInterp σ ∗ twp S d S e (fun v => iprop(⌜φ v⌝)))) :
    (∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v)) ∧
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  ⟨pwp_adequacy hb (h.trans (fupd_mono (sep_mono_right twp_gwp))), twp_total hb h⟩

end Termination

end NoStepIndex

end
