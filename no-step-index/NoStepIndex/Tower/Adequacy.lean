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
  postcondition, once it is a value) are the two common instances of `wp_strong_adequacy`;
* `twp_total`: a total weakest precondition, established in the same way, terminates (the thread
  pool is strongly normalizing, forked threads included), and `twp_adequacy` adds the adequacy
  of `wp_adequacy`.

Progress ends at the empty mask (`wptp_progress_steps`), so the extraction of a pure fact needs
`fupd_soundness` for an update that ends at an arbitrary mask: `fupd_soundness_mask` (and its
form for any logic `Pred M` with a registry, `fupd_soundness_of_holds_mask`).

Termination goes through the total weakest precondition of a thread pool, `twptp`, which is
generic over the logic (like the in-logic half of adequacy, it would belong in
`NoStepIndex/Program/Adequacy.lean`). -/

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

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- Adequacy of masked updates ending at any mask: a pure fact proved under a masked update over
the domain `S`, from the full mask `S` to any mask `E`, from ownership of a valid base resource,
is true. -/
theorem fupd_soundness_mask {S E : NSet (IName I)} {d : Label I B U → IProp I B U} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownM (World.base b) ⊢ fupd S d S E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds_mask ⟨_, initW_holds hb⟩ h

end Soundness

/-! ## Adequacy of the weakest precondition -/

section Adequacy

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}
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

/-! ## Total correctness: termination

The total weakest precondition (`twp`, a least fixed point) forbids infinite executions. The
argument follows Iris (`iris/program_logic/total_adequacy.v`; Iris-Lean's
`Iris/ProgramLogic/TotalAdequacy.lean`), with Knaster–Tarski induction for the least fixed
points and no later modality: the total weakest precondition of a thread pool `twptp` (a least
fixed point over thread pools, `twptpPre`) is invariant under permutation (`twptp_perm`) and
closed under concatenation (`twptp_app`), it follows from the total weakest precondition of a
thread (`twp_twptp`), and it gives strong normalization of the thread pool from any state, under
a masked update (`twptp_total`). The pure fact is extracted for all the successors of a
configuration at once by `fupd_forall_pure`, a law of the model. -/

section ThreadPool

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- A step of the thread pool `r₁ ++ r₂` is, up to permutation of the result, a step of `r₁`
or a step of `r₂`. (Iris-Lean's `twptp.step_append_inv`, which is private there.) -/
theorem step_append_inv (r₁ r₂ : List Expr) {t' : List Expr} {σ₁ σ₂ : State} {obs : List Obs}
    (H : (r₁ ++ r₂, σ₁) -<obs>->ₜₚ (t', σ₂)) :
    (∃ r₁', (r₁, σ₁) -<obs>->ₜₚ (r₁', σ₂) ∧ t'.Perm (r₁' ++ r₂)) ∨
      (∃ r₂', (r₂, σ₁) -<obs>->ₜₚ (r₂', σ₂) ∧ t'.Perm (r₁ ++ r₂')) := by
  generalize hsrc : r₁ ++ r₂ = src at H
  rcases H with @⟨e, _, _, e', _, efs, Hprim, p, q⟩
  rcases List.append_eq_append_iff.mp hsrc.symm with
    (⟨(_ | ⟨a, tail⟩), hr₁, heq⟩ | ⟨bs, hp, hr₂⟩)
  · exact .inr ⟨e' :: q ++ efs, (heq.trans (List.nil_append r₂)) ▸ .atomic Hprim [] q,
      by simp [hr₁]⟩
  · simp_all only [List.cons_append, List.cons.injEq]
    refine .inl ⟨p ++ e' :: tail ++ efs, .atomic Hprim p tail, ?_⟩
    simpa [List.append_assoc] using List.perm_append_comm.append_left (p ++ e' :: tail)
  · exact .inr ⟨bs ++ e' :: q ++ efs, hr₂ ▸ .atomic Hprim bs q, by simp [hp, List.append_assoc]⟩

/-- The empty thread pool does not step. -/
theorem not_step_nil {t₂ : List Expr} {σ₁ σ₂ : State} {obs : List Obs} :
    ¬(([] : List Expr), σ₁) -<obs>->ₜₚ (t₂, σ₂) := fun H => by
  generalize hsrc : ([] : List Expr) = src at H
  rcases H with @⟨e, _, _, e', _, efs, Hprim, p, q⟩
  simp at hsrc

/-- A step of a thread pool with one thread is a step of the thread, followed by its forks. -/
theorem step_singleton_inv {e : Expr} {t₂ : List Expr} {σ₁ σ₂ : State} {obs : List Obs}
    (H : ([e], σ₁) -<obs>->ₜₚ (t₂, σ₂)) :
    ∃ e₂ efs, (e, σ₁) -<obs>-> (e₂, σ₂, efs) ∧ t₂ = e₂ :: efs := by
  generalize hsrc : [e] = src at H
  rcases H with @⟨e₀, _, _, e₂, _, efs, Hprim, p, q⟩
  rcases p with _ | ⟨a, p⟩
  · simp only [List.nil_append, List.cons.injEq] at hsrc
    obtain ⟨rfl, rfl⟩ := hsrc
    exact ⟨e₂, efs, Hprim, rfl⟩
  · simp at hsrc

variable (S d) in
/-- The step functional of the total weakest precondition of a thread pool: after any step of the
thread pool, from any state allowed by the state interpretation, the family holds of the new
thread pool. -/
def twptpPre (X : List Expr → PROP) (t : List Expr) : PROP :=
  iprop(∀ σ₁ obs t₂ σ₂, ⌜(t, σ₁) -<obs>->ₜₚ (t₂, σ₂)⌝ -∗ stateInterp σ₁ -∗
    fupd S d S S iprop(stateInterp σ₂ ∗ X t₂))

omit [BIAffine PROP] in
/-- The step functional of `twptp` is monotone. -/
theorem twptpPre_mono : Mono (twptpPre (Expr := Expr) S d) := fun _ _ h _ =>
  forall_mono fun _ => forall_mono fun _ => forall_mono fun t₂ => forall_mono fun _ =>
    wand_mono_right <| wand_mono_right <| fupd_mono <| sep_mono_right (h t₂)

/-- Introduction of the step functional of `twptp`, one step at a time. -/
theorem twptpPre_intro {P : PROP} {X : List Expr → PROP} {t : List Expr}
    (h : ∀ σ₁ obs t₂ σ₂, (t, σ₁) -<obs>->ₜₚ (t₂, σ₂) →
      P ∗ stateInterp σ₁ ⊢ fupd S d S S iprop(stateInterp σ₂ ∗ X t₂)) :
    P ⊢ twptpPre S d X t := by
  unfold twptpPre
  iintro HP %σ₁ %obs %t₂ %σ₂ %hs HSI
  iapply h σ₁ obs t₂ σ₂ hs
  isplitl [HP]
  · iexact HP
  · iexact HSI

/-- Elimination of the step functional of `twptp` along a step. -/
theorem twptpPre_elim {X : List Expr → PROP} {t t₂ : List Expr} {σ₁ σ₂ : State}
    {obs : List Obs} (h : (t, σ₁) -<obs>->ₜₚ (t₂, σ₂)) :
    twptpPre S d X t ∗ stateInterp σ₁ ⊢ fupd S d S S iprop(stateInterp σ₂ ∗ X t₂) := by
  unfold twptpPre
  iintro ⟨H, HSI⟩
  iapply H $$ %σ₁ %obs %t₂ %σ₂ %h HSI

variable (S d) in
/-- The total weakest precondition of a thread pool: the least fixed point of `twptpPre`. -/
def twptp (t : List Expr) : PROP := lfp (twptpPre S d) t

omit [BIAffine PROP] in
/-- `twptp` is a fixed point of its step functional. -/
theorem twptp_unfold {t : List Expr} : twptp S d t ⊣⊢ twptpPre S d (twptp S d) t :=
  lfp_unfold twptpPre_mono t

omit [BIAffine PROP] in
/-- Induction: `twptp` is below every pre-fixed point of its step functional. -/
theorem twptp_ind {X : List Expr → PROP} (h : ∀ t, twptpPre S d X t ⊢ X t) (t : List Expr) :
    twptp S d t ⊢ X t :=
  lfp_ind h t

omit [BIAffine PROP] in
/-- Strong induction: the induction hypothesis comes together with `twptp` itself. -/
theorem twptp_ind_strong {X : List Expr → PROP}
    (h : ∀ t, twptpPre S d (fun t => iprop(X t ∧ twptp S d t)) t ⊢ X t) (t : List Expr) :
    twptp S d t ⊢ X t :=
  lfp_ind_strong twptpPre_mono h t

/-- `twptp` is invariant under permutation of the thread pool. -/
theorem twptp_perm {t₁ t₁' : List Expr} (hp : t₁.Perm t₁') : twptp S d t₁ ⊢ twptp S d t₁' := by
  refine (twptp_ind (X := fun t => iprop(∀ t', ⌜t.Perm t'⌝ -∗ twptp S d t')) (fun t => ?_) t₁).trans
    ?_
  · refine forall_intro fun t' => wand_intro ?_
    refine Entails.trans ?_ twptp_unfold.2
    refine twptpPre_intro fun σ₁ obs t₂ σ₂ hs => ?_
    iintro ⟨⟨H, %htt'⟩, HSI⟩
    obtain ⟨t₂', h₂, hs'⟩ := perm_of_step htt'.symm hs
    imod twptpPre_elim hs' $$ [H HSI] with ⟨HSI, HX⟩
    · isplitl [H]
      · iexact H
      · iexact HSI
    imodintro
    isplitl [HSI]
    · iexact HSI
    · iapply HX $$ %t₂ %h₂.symm
  · iintro H
    iapply H $$ %t₁' %hp

/-- The empty thread pool terminates. -/
theorem twptp_nil : ⊢ twptp S d ([] : List Expr) := by
  refine Entails.trans ?_ twptp_unfold.2
  exact twptpPre_intro fun _ _ _ _ hs => (not_step_nil hs).elim

/-- The inner induction of `twptp_app`, on the second thread pool. -/
private theorem twptp_app_inner (r₂ : List Expr) :
    twptp S d r₂ ⊢ ∀ r₁, twptpPre S d (fun t => iprop((∀ t₂, twptp S d t₂ -∗
      twptp S d (t ++ t₂)) ∧ twptp S d t)) r₁ -∗ twptp S d (r₁ ++ r₂) := by
  refine twptp_ind_strong (X := fun r₂ => iprop(∀ r₁,
    twptpPre S d (fun t => iprop((∀ t₂, twptp S d t₂ -∗ twptp S d (t ++ t₂)) ∧ twptp S d t)) r₁ -∗
      twptp S d (r₁ ++ r₂))) (fun r₂ => ?_) r₂
  refine forall_intro fun r₁ => wand_intro ?_
  refine Entails.trans ?_ twptp_unfold.2
  refine twptpPre_intro fun σ₁ obs t' σ₂ hs => ?_
  rcases step_append_inv r₁ r₂ hs with ⟨r₁', hs₁, hp⟩ | ⟨r₂', hs₂, hp⟩
  · iintro ⟨⟨Hr₂, Hr₁⟩, HSI⟩
    imod twptpPre_elim hs₁ $$ [Hr₁ HSI] with ⟨HSI, IH₁⟩
    · isplitl [Hr₁]
      · iexact Hr₁
      · iexact HSI
    imodintro
    isplitl [HSI]
    · iexact HSI
    iapply twptp_perm hp.symm
    icases IH₁ with ⟨IH₁, -⟩
    iapply IH₁
    iapply twptp_unfold.2
    iapply twptpPre_mono (fun _ => and_elim_r) r₂
    iexact Hr₂
  · iintro ⟨⟨Hr₂, Hr₁⟩, HSI⟩
    imod twptpPre_elim hs₂ $$ [Hr₂ HSI] with ⟨HSI, IH₂⟩
    · isplitl [Hr₂]
      · iexact Hr₂
      · iexact HSI
    imodintro
    isplitl [HSI]
    · iexact HSI
    iapply twptp_perm hp.symm
    icases IH₂ with ⟨IH₂, -⟩
    iapply IH₂ $$ %r₁ Hr₁

/-- `twptp` is closed under concatenation of thread pools. -/
theorem twptp_app (t₁ t₂ : List Expr) : twptp S d t₁ ∗ twptp S d t₂ ⊢ twptp S d (t₁ ++ t₂) := by
  have key : twptp S d t₁ ⊢ ∀ t₂, twptp S d t₂ -∗ twptp S d (t₁ ++ t₂) := by
    refine twptp_ind_strong
      (X := fun t₁ => iprop(∀ t₂, twptp S d t₂ -∗ twptp S d (t₁ ++ t₂))) (fun u₁ => ?_) t₁
    refine forall_intro fun u₂ => wand_intro ?_
    iintro ⟨Hu₁, Hu₂⟩
    ihave H := twptp_app_inner u₂ $$ Hu₂
    iapply H $$ %u₁ Hu₁
  iintro ⟨H₁, H₂⟩
  ihave H := key $$ H₁
  iapply H $$ %t₂ H₂

/-- The threads of a thread pool terminate together. -/
theorem twptp_of_bigSepL (t : List Expr) :
    ([∗list] e ∈ t, twptp S d [e]) ⊢ twptp S d t := by
  induction t with
  | nil => exact BigSepL.bigSepL_nil.1.trans twptp_nil
  | cons e t ih =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ e => twptp S d [e])).1.trans
      ((sep_mono_right ih).trans (twptp_app [e] t))

/-- The total weakest precondition of a thread, at the full mask `S`, gives the total weakest
precondition of the thread pool of that thread alone. -/
theorem twp_twptp {e : Expr} {Φ : Val → PROP} : twp S d S e Φ ⊢ twptp S d [e] := by
  refine (twp_ind (X := fun a => iprop(⌜a.1 = S⌝ -∗ twptp S d [a.2.1])) (fun a => ?_)).trans ?_
  · obtain ⟨E, e, Φ⟩ := a
    refine wand_intro ?_
    iintro ⟨H, %hE⟩
    have hE' : S = E := hE.symm
    subst hE'
    iapply twptp_unfold.2
    iapply twptpPre_intro (fun σ₁ obs t₂ σ₂ hs => ?_) $$ H
    obtain ⟨e₂, efs, hprim, rfl⟩ := step_singleton_inv hs
    cases he : toVal e with
    | some v =>
      exact absurd (Language.val_stuck hprim) (by rw [he]; exact Option.some_ne_none v)
    | none =>
      rw [wpPre_of_toVal_none he]
      iintro ⟨H, HSI⟩
      imod H $$ %σ₁ HSI with ⟨-, H⟩
      imod H $$ %obs %e₂ %σ₂ %efs %hprim with ⟨HSI, H₂, Hefs⟩
      imodintro
      isplitl [HSI]
      · iexact HSI
      rw [show e₂ :: efs = [e₂] ++ efs from rfl]
      iapply twptp_app [e₂] efs
      isplitl [H₂]
      · iapply H₂
        ipureintro
        rfl
      · iapply twptp_of_bigSepL efs
        iapply BigSepL.bigSepL_mono (Φ := fun _ ef => iprop(⌜S = S⌝ -∗ twptp S d [ef]))
          (fun _ => ?_) $$ Hefs
        iintro H
        iapply H
        ipureintro
        rfl
  · iintro H
    iapply H
    ipureintro
    rfl

end ThreadPool

section Termination

/-- In any logic `Pred M` with a registry, a family of masked updates of pure facts, with an
unchanged mask, is a masked update of the conjunction of the facts: a masked update of a pure fact
that holds at all proves the fact, as the update is supplied a valid world. -/
theorem fupd_forall_pure {M : Type _} [UCMRA M] {Nm K : Type _} [Registry (Pred M) Nm K]
    {S E : NSet Nm} {d : K → Pred M} {α : Sort _} {φ : α → Prop} :
    (iprop(∀ x, fupd S d E E iprop(⌜φ x⌝)) : Pred M) ⊢ fupd S d E E iprop(⌜∀ x, φ x⌝) := by
  intro w hw
  obtain ⟨hwv, hall⟩ := forall_holds.mp hw
  refine wand_holds.mpr ⟨hwv, fun y hwy hy => ?_⟩
  have hφ : ∀ x, φ x := fun x => by
    obtain ⟨hv, hf⟩ := bupd_holds.mp ((wand_holds.mp (hall x)).2 y hwy hy)
    obtain ⟨z, _, hz⟩ := hf unit (by rw [unit_right_id]; exact hv)
    have hel : iprop(wsat S d ∗ Registry.ownE E ∗ ⌜φ x⌝) ⊢ (iprop(⌜φ x⌝) : Pred M) :=
      sep_elim_right.trans sep_elim_right
    exact (hel z hz).1
  have H : iprop(wsat S d ∗ Registry.ownE E) ⊢
      (iprop(|==> (wsat S d ∗ Registry.ownE E ∗ ⌜∀ x, φ x⌝)) : Pred M) := by
    iintro ⟨Hw, HE⟩
    imodintro
    isplitl [Hw]
    · iexact Hw
    isplitl [HE]
    · iexact HE
    · ipureintro
      exact hφ
  exact Pred.mono _ (H y hy) (IncOrd.inc_ord (inc_op_right w y)) hwy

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
postcondition `φ`, established as in `wp_adequacy`, is adequate and terminates. -/
theorem twp_adequacy {b : B} (hb : ✓ b) {e : Expr} {σ : State} {φ : Val → Prop}
    (h : ownM (World.base b) ⊢
      fupd S d S S iprop(stateInterp σ ∗ twp S d S e (fun v => iprop(⌜φ v⌝)))) :
    (∀ es' σ', ([e], σ) -·->ₜₚ* (es', σ') →
      (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v)) ∧
    Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  ⟨wp_adequacy hb (h.trans (fupd_mono (sep_mono_right twp_wp))), twp_total hb h⟩

end Termination

end NoStepIndex
