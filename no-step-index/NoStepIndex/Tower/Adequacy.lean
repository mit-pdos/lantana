import NoStepIndex.Tower.Registry
import NoStepIndex.Program.Adequacy
import NoStepIndex.Program.TotalAdequacy

/-! # Adequacy of the weakest precondition, in the model

The in-logic half of adequacy (`NoStepIndex/Program/Adequacy.lean`) preserves the weakest
preconditions of a thread pool along its steps under masked updates; the model half
(`NoStepIndex/Tower/Registry.lean`) extracts a pure fact from a masked update proved from
ownership of a valid base. Composing the two, for any language, any state interpretation
(`ProgramG`), any domain `S` of invariant names and any decoder `d`:

* `cwp_adequacy`: a weakest precondition of a pure postcondition `φ`, established (under a masked
  update, next to the state interpretation of the initial state `σ`) from a valid base, is
  *adequate*: every thread of every reachable thread pool is a value or reducible, and once the
  main thread is a value `v`, `φ v` holds;
* `cwp_strong_adequacy`: the general form, for any postcondition `Φ`. At a reachable
  configuration `(es', σ')`, the state interpretation of `σ'` and the postconditions of the
  threads of `es'` that are values may be combined with the resources kept back at the start
  (a wand delivered next to the weakest precondition) to conclude a pure fact `ψ`, through a
  masked update that may end at any mask (so it may open invariants);
* `cwp_invariance` (the state interpretation alone) and `cwp_invariance_result` (the main thread's
  postcondition, once it is a value) are the two common instances of `cwp_strong_adequacy`;
* `twp_total`: a total weakest precondition, established in the same way, terminates (the thread
  pool is strongly normalizing, forked threads included), and `twp_adequacy` adds the adequacy
  of `cwp_adequacy`.

The weakest precondition of proofs, `pwp` (`NoStepIndex/Program/WeakestPre.lean`), against the
empty interface and at the empty hypothesis, is the closed one (`pwp_empty`): `pwp_adequacy`,
`pwp_strong_adequacy`, `pwp_invariance`, `pwp_invariance_result` and `pwp_progress` are the
statements above for it.

Progress ends at the empty mask (`wptp_progress_steps`), so the extraction of a pure fact needs
`fupd_soundness` for an update that ends at an arbitrary mask: `fupd_soundness_mask` (and its
form for any logic `Pred M` with a registry, `fupd_soundness_of_holds_mask`), both in
`NoStepIndex/Tower/Registry.lean`.

Termination goes through the total weakest precondition of a thread pool, `twptp`, which is
generic over the logic and is defined, with its laws, in
`NoStepIndex/Program/TotalAdequacy.lean`; the model half of termination is here. -/

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA Pred BigSepL2
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

universe u

/-! ## Adequacy of the weakest precondition -/

section Adequacy

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {S : NSet (IName I)} {d : Label I B U → IProp I B U}

/-- The weakest precondition of one thread is the weakest preconditions of the singleton thread
pool. -/
theorem wptp_singleton {e : Expr} {Φ : Val → IProp I B U} :
    cwp S d S e Φ ⊣⊢ wptp S d [e] [Φ] :=
  (bigSepL2_singleton (Φ := fun _ e Φ => cwp S d S e Φ)).symm

/-- Strong adequacy. Start from ownership of a valid base `b` and, under a masked update over the
domain `S`, establish the state interpretation of the initial state `σ`, the weakest
precondition of `e` with any postcondition `Φ`, and a wand `R` for the reachable configuration
`(es', σ')`. After any number of steps, the wand receives the state interpretation of `σ'` and
the postconditions of the threads of `es'` that are values (the main thread with `Φ`, the `nt`
forked threads with `forkPost`) and concludes the pure fact `ψ` by a masked update from `S` to
any mask `E`. Then `ψ` holds. -/
theorem cwp_strong_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ cwp S d S e Φ ∗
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
theorem cwp_invariance {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ cwp S d S e Φ ∗
      (stateInterp σ' -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ := by
  refine cwp_strong_adequacy (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_right ?_)))) hsteps
  iintro HR %nt HSI -
  iapply HR $$ HSI

/-- Invariance at a result: once the main thread is the value `v` in the state `σ'`, a pure fact
that follows from the state interpretation of `σ'` and the main thread's postcondition at `v`
(and the resources kept back at the start) holds. -/
theorem cwp_invariance_result {b : B} (hb : ✓ b) {e : Expr} {σ : State}
    {Φ : Val → IProp I B U} {v : Val} {es' : List Expr} {σ' : State} {E : NSet (IName I)}
    {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ cwp S d S e Φ ∗
      (stateInterp σ' -∗ Φ v -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (ofVal v :: es', σ')) : ψ := by
  refine cwp_strong_adequacy (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_right ?_)))) hsteps
  iintro HR %nt HSI Hposts
  icases bigSepL2_cons.1 $$ Hposts with ⟨HΦ, -⟩
  rw [toVal_coe, Option.elim_some]
  iapply HR $$ HSI HΦ

/-- Progress: every thread of every reachable thread pool is a value or reducible. -/
theorem cwp_progress {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ cwp S d S e Φ))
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
theorem cwp_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : ownM (World.base b) ⊢
      fupd S d S S iprop(stateInterp σ ∗ cwp S d S e (fun v => iprop(⌜φ v⌝)))) :
    ∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  intro es' σ' hsteps
  refine ⟨cwp_progress hb h hsteps, fun v hv => ?_⟩
  obtain ⟨es'', rfl⟩ : ∃ es'', es' = ofVal v :: es'' := by
    cases es' with
    | nil => exact nomatch hv
    | cons e' es'' => exact ⟨es'', by rw [Option.some.inj hv]⟩
  refine cwp_invariance_result (ψ := φ v) (E := S) hb
    (h.trans (fupd_mono ((sep_mono_right sep_emp.2).trans
      (sep_mono_right (sep_mono_right ?_))))) hsteps
  iintro - - %hφ
  ipureintro
  exact hφ

/-! ### Adequacy of `pwp` against the empty interface

A program verified against the empty interface, at the empty hypothesis, is closed: its weakest
precondition is the closed one (`pwp_empty`), for which the statements above are proved. A
program verified against an interface is first linked (`pwp_link`, `CallSpec.pwp_link_call`). -/

/-- Strong adequacy of `pwp` against the empty interface (see `cwp_strong_adequacy`). -/
theorem pwp_strong_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
      ∀ nt, stateInterp σ' -∗
        ([∗list] e';Ψ ∈ es';Φ :: List.replicate nt forkPost, (toVal e').elim iprop(True) Ψ) -∗
          fupd S d S E iprop(⌜ψ⌝)))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ :=
  cwp_strong_adequacy (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_left pwp_empty.1)))) hsteps

/-- Invariance: a pure fact that follows from the state interpretation of a reachable state `σ'`
(and the resources kept back at the start) holds. -/
theorem pwp_invariance {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    {es' : List Expr} {σ' : State} {E : NSet (IName I)} {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
      (stateInterp σ' -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) : ψ :=
  cwp_invariance (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_left pwp_empty.1)))) hsteps

/-- Invariance at a result: once the main thread is the value `v` in the state `σ'`, a pure fact
that follows from the state interpretation of `σ'` and the main thread's postcondition at `v`
(and the resources kept back at the start) holds. -/
theorem pwp_invariance_result {b : B} (hb : ✓ b) {e : Expr} {σ : State}
    {Φ : Val → IProp I B U} {v : Val} {es' : List Expr} {σ' : State} {E : NSet (IName I)}
    {ψ : Prop}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ ∗
      (stateInterp σ' -∗ Φ v -∗ fupd S d S E iprop(⌜ψ⌝))))
    (hsteps : ([e], σ) -·->ₜₚ* (ofVal v :: es', σ')) : ψ :=
  cwp_invariance_result (E := E) hb
    (h.trans (fupd_mono (sep_mono_right (sep_mono_left pwp_empty.1)))) hsteps

/-- Progress: every thread of every reachable thread pool is a value or reducible. -/
theorem pwp_progress {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e Φ))
    {es' : List Expr} {σ' : State} (hsteps : ([e], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  cwp_progress hb (h.trans (fupd_mono (sep_mono_right pwp_empty.1))) hsteps

/-- Adequacy: a weakest precondition against the empty interface, at the empty hypothesis, with
a pure postcondition `φ`, established under a masked update over the domain `S`, next to the
state interpretation of the initial state `σ`, from ownership of a valid base, is adequate.
Every thread of every thread pool reachable from `([e], σ)` is a value or reducible, and once
the main thread is a value `v`, `φ v` holds. -/
theorem pwp_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : ownM (World.base b) ⊢
      fupd S d S S iprop(stateInterp σ ∗ pwp S d ∅ ⊥ S e (fun v => iprop(⌜φ v⌝)))) :
    ∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  cwp_adequacy hb (h.trans (fupd_mono (sep_mono_right pwp_empty.1)))

end Adequacy

/-! ## Total correctness: termination

The total weakest precondition (`twp`, a least fixed point) forbids infinite executions. The
argument follows Iris (`iris/program_logic/total_adequacy.v`; Iris-Lean's
`Iris/ProgramLogic/TotalAdequacy.lean`), with Knaster–Tarski induction for the least fixed
points and no later modality: the total weakest precondition of a thread pool `twptp` (a least
fixed point over thread pools, `twptpPre`, in `NoStepIndex/Program/TotalAdequacy.lean`) is
invariant under permutation (`twptp_perm`) and closed under concatenation (`twptp_app`), it
follows from the total weakest precondition of a thread (`twp_twptp`), and it gives strong
normalization of the thread pool from any state, under a masked update (`twptp_total`). The pure
fact is extracted for all the successors of a configuration at once by `fupd_forall_pure`, a law
of the model (`NoStepIndex/Tower/Registry.lean`). -/

section Termination

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {S : NSet (IName I)} {d : Label I B U → IProp I B U}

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
  refine Entails.trans ?_ fupd_forall_pure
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
theorem twp_total {b : B} (hb : ✓ b) {e : Expr} {σ : State} {Φ : Val → IProp I B U}
    (h : ownM (World.base b) ⊢ fupd S d S S iprop(stateInterp σ ∗ twp S d S e Φ)) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) := by
  refine fupd_soundness hb (h.trans (fupd_elim ?_))
  iintro ⟨HSI, Htwp⟩
  ihave Ht := twp_twptp $$ Htwp
  ihave H := twptp_total [e] $$ Ht
  iapply H $$ %σ HSI

/-- Adequacy of the total weakest precondition: a total weakest precondition with a pure
postcondition `φ`, established as in `cwp_adequacy`, is adequate and terminates. -/
theorem twp_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : ownM (World.base b) ⊢
      fupd S d S S iprop(stateInterp σ ∗ twp S d S e (fun v => iprop(⌜φ v⌝)))) :
    (∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v)) ∧
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  ⟨cwp_adequacy hb (h.trans (fupd_mono (sep_mono_right twp_cwp))), twp_total hb h⟩

end Termination

end NoStepIndex
