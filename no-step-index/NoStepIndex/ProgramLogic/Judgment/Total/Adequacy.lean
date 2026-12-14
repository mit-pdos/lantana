import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
import NoStepIndex.Model.Inv.Soundness

/-! # Total adequacy

The total weakest precondition (`twp`, a least fixed point) forbids infinite executions. The
argument follows Iris (`iris/program_logic/total_adequacy.v`; Iris-Lean's
`Iris/ProgramLogic/TotalAdequacy.lean`), with Knaster–Tarski induction for the least fixed
points and no later modality. In the logic, for any `PROP`, registry and decoder:

* the operational facts on thread pools: a step of `r₁ ++ r₂` is a step of one of them
  (`step_append_inv`), the empty thread pool does not step (`not_step_nil`), and a step of a
  thread pool with one thread is a step of the thread (`step_singleton_inv`);
* the total weakest precondition of a thread pool `twptp` (a least fixed point over thread
  pools, of the step functional `twptpPre`), with its unfolding and induction principles
  (`twptp_unfold`, `twptp_ind`, `twptp_ind_strong`); it is invariant under permutation
  (`twptp_perm`), holds of the empty thread pool (`twptp_nil`), is closed under concatenation
  (`twptp_app`, `twptp_of_bigSepL`), and follows from the total weakest precondition of a thread
  (`twp_twptp`);
* `twptp_total`: it gives strong normalization of the thread pool from any state, under a masked
  update. The pure fact is extracted for all the successors of a configuration at once by
  `fupd_pure_forall`, a law of masked updates where a basic update of a pure fact proves the fact
  (`BUpdPure`, `Model/Inv/Soundness.lean`).

In a logic `Pred M` with a registry, from a premise that holds together with the unregistered
cells and the enabled tokens of the whole domain (as in `ProgramLogic/Judgment/Adequacy.lean`),
a total weakest precondition terminates (`twp_total`). -/

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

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
theorem twptpPre_monotone : Lattice.Monotone (twptpPre (Expr := Expr) S d) := fun _ _ h _ =>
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
def twptp (t : List Expr) : PROP := Lattice.lfp (twptpPre S d) t

omit [BIAffine PROP] in
/-- `twptp` is a fixed point of its step functional. -/
theorem twptp_unfold {t : List Expr} : twptp S d t ⊣⊢ twptpPre S d (twptp S d) t :=
  .of_eq (congrFun (Lattice.lfp_unfold twptpPre_monotone) t)

omit [BIAffine PROP] in
/-- Induction: `twptp` is below every pre-fixed point of its step functional. -/
theorem twptp_ind {X : List Expr → PROP} (h : ∀ t, twptpPre S d X t ⊢ X t) (t : List Expr) :
    twptp S d t ⊢ X t :=
  Lattice.pi_le_iff_entails.1 (Lattice.lfp_ind (F := twptpPre S d) h) t

omit [BIAffine PROP] in
/-- Strong induction: the induction hypothesis comes together with `twptp` itself. -/
theorem twptp_ind_strong {X : List Expr → PROP}
    (h : ∀ t, twptpPre S d (fun t => iprop(X t ∧ twptp S d t)) t ⊢ X t) (t : List Expr) :
    twptp S d t ⊢ X t :=
  Lattice.pi_le_iff_entails.1
    (Lattice.lfp_ind_strong (x := X) twptpPre_monotone (by rw [Lattice.pi_inf_eq]; exact h)) t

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
    iapply Lattice.pi_le_iff_entails.1 (twptpPre_monotone fun _ => and_elim_r) r₂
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

/-- The total weakest precondition of a thread pool makes it strongly normalizing from any state
allowed by the state interpretation, under a masked update. -/
theorem twptp_total [BUpdPure PROP] (t : List Expr) :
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

end ThreadPool

/-! ## Termination in a model -/

section Model

variable {Nm K : Type _} {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  {M : Type _} [UCMRA M] [Registry (Pred M) Nm K] [ProgramG (Pred M) State Val]
  {S : NSet Nm} {d : K → Pred M} {P : Pred M}

/-- Total adequacy: a total weakest precondition, established under a masked update over the
domain `S`, next to the state interpretation of the initial state `σ`, from a premise `P` that
holds together with the unregistered cells and the enabled tokens of the whole domain,
terminates: the thread pool `[e]` is strongly normalizing from `σ` (every execution, forked
threads included, is finite). -/
theorem twp_total (hP : ∃ w, (iprop(P ∗ pend S NSet.empty ∗ ownE S) : Pred M).holds w)
    {e : Expr} {σ : State} {Φ : Val → Pred M}
    (h : P ⊢ fupd S d S S iprop(stateInterp σ ∗ twp S d S e Φ)) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) := by
  refine fupd_soundness_of_holds (E := S) hP (h.trans (fupd_elim ?_))
  iintro ⟨HSI, Htwp⟩
  ihave Ht := twp_twptp $$ Htwp
  ihave H := twptp_total [e] $$ Ht
  iapply H $$ %σ HSI

end Model

end NoStepIndex
