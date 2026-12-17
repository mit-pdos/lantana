module

public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
public import NoStepIndex.Model.Inv.Soundness

/-! # Total adequacy

The total weakest precondition forbids infinite executions. The argument follows Iris's
`total_adequacy.v` and Iris-Lean's `Iris/ProgramLogic/TotalAdequacy.lean`, with Knaster–Tarski
induction and no later modality: the total weakest precondition of a thread gives that of its thread
pool (`twptp`, a least fixed point over thread pools), which makes the pool strongly normalizing
under a masked update (`twptp_total`). The pure fact is extracted for all the successors of a
configuration at once (`fupd_pure_forall`). From a premise initial over the whole domain a total
weakest precondition terminates (`twp_total`). -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

section ThreadPool

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- A step of the thread pool `t₁ ++ t₂` is, up to permutation of the result, a step of `t₁` or of
`t₂`. A copy of Iris-Lean's `twptp.step_append_inv`, which is private there. -/
theorem step_append_inv (t₁ t₂ : List Expr) {t' : List Expr} {σ₁ σ₂ : State} {obs : List Obs}
    (h : (t₁ ++ t₂, σ₁) -<obs>->ₜₚ (t', σ₂)) :
    (∃ t₁', (t₁, σ₁) -<obs>->ₜₚ (t₁', σ₂) ∧ t'.Perm (t₁' ++ t₂)) ∨
      (∃ t₂', (t₂, σ₁) -<obs>->ₜₚ (t₂', σ₂) ∧ t'.Perm (t₁ ++ t₂')) := by
  generalize hsrc : t₁ ++ t₂ = src at h
  rcases h with @⟨e, _, _, e', _, efs, hprim, p, q⟩
  rcases List.append_eq_append_iff.mp hsrc.symm with
    (⟨(_ | ⟨a, tail⟩), ht₁, heq⟩ | ⟨bs, hp, ht₂⟩)
  · exact .inr ⟨e' :: q ++ efs, (heq.trans (List.nil_append t₂)) ▸ .atomic hprim [] q,
      by simp [ht₁]⟩
  · simp_all only [List.cons_append, List.cons.injEq]
    refine .inl ⟨p ++ e' :: tail ++ efs, .atomic hprim p tail, ?_⟩
    simpa [List.append_assoc] using List.perm_append_comm.append_left (p ++ e' :: tail)
  · exact .inr ⟨bs ++ e' :: q ++ efs, ht₂ ▸ .atomic hprim bs q, by simp [hp, List.append_assoc]⟩

theorem not_step_nil {t₂ : List Expr} {σ₁ σ₂ : State} {obs : List Obs} :
    ¬(([] : List Expr), σ₁) -<obs>->ₜₚ (t₂, σ₂) := fun h => by
  generalize hsrc : ([] : List Expr) = src at h
  rcases h with @⟨e, _, _, e', _, efs, hprim, p, q⟩
  simp at hsrc

theorem step_singleton_inv {e : Expr} {t₂ : List Expr} {σ₁ σ₂ : State} {obs : List Obs}
    (h : ([e], σ₁) -<obs>->ₜₚ (t₂, σ₂)) :
    ∃ e₂ efs, (e, σ₁) -<obs>-> (e₂, σ₂, efs) ∧ t₂ = e₂ :: efs := by
  generalize hsrc : [e] = src at h
  rcases h with @⟨e₀, _, _, e₂, _, efs, hprim, p, q⟩
  rcases p with _ | ⟨a, p⟩
  · simp only [List.nil_append, List.cons.injEq] at hsrc
    obtain ⟨rfl, rfl⟩ := hsrc
    exact ⟨e₂, efs, hprim, rfl⟩
  · simp at hsrc

variable (S d) in
/-- The step functional of the total weakest precondition of a thread pool: after any step from a
state of the state interpretation, the family holds of the new thread pool. -/
def twptpPre (X : List Expr → PROP) (t : List Expr) : PROP :=
  iprop(∀ σ₁ obs t₂ σ₂, ⌜(t, σ₁) -<obs>->ₜₚ (t₂, σ₂)⌝ -∗ stateInterp σ₁ -∗
    fupd S d S S iprop(stateInterp σ₂ ∗ X t₂))

omit [BIAffine PROP] in
theorem twptpPre_monotone : Lattice.Monotone (twptpPre (Expr := Expr) S d) := fun _ _ h _ =>
  forall_mono fun _ => forall_mono fun _ => forall_mono fun t₂ => forall_mono fun _ =>
    wand_mono_right <| wand_mono_right <| fupd_mono <| sep_mono_right (h t₂)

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
theorem twptp_unfold {t : List Expr} : twptp S d t ⊣⊢ twptpPre S d (twptp S d) t :=
  .of_eq (congrFun (Lattice.lfp_unfold twptpPre_monotone) t)

omit [BIAffine PROP] in
/-- Induction: `twptp` is below every pre-fixed point of its step functional. -/
theorem twptp_ind {X : List Expr → PROP} (h : ∀ t, twptpPre S d X t ⊢ X t) (t : List Expr) :
    twptp S d t ⊢ X t :=
  Lattice.lfp_ind (F := twptpPre S d) h t

omit [BIAffine PROP] in
/-- Strong induction: the induction hypothesis comes with `twptp` itself. -/
theorem twptp_ind_strong {X : List Expr → PROP}
    (h : ∀ t, twptpPre S d (fun t => iprop(X t ∧ twptp S d t)) t ⊢ X t) (t : List Expr) :
    twptp S d t ⊢ X t :=
  Lattice.lfp_ind_strong (x := X) twptpPre_monotone (by rw [Lattice.pi_inf_eq]; exact h) t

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

theorem twptp_nil : ⊢ twptp S d ([] : List Expr) := by
  refine Entails.trans ?_ twptp_unfold.2
  exact twptpPre_intro fun _ _ _ _ hs => (not_step_nil hs).elim

private theorem twptp_app_inner (t₂ : List Expr) :
    twptp S d t₂ ⊢ ∀ t₁, twptpPre S d (fun t => iprop((∀ t₂, twptp S d t₂ -∗
      twptp S d (t ++ t₂)) ∧ twptp S d t)) t₁ -∗ twptp S d (t₁ ++ t₂) := by
  refine twptp_ind_strong (X := fun t₂ => iprop(∀ t₁,
    twptpPre S d (fun t => iprop((∀ t₂, twptp S d t₂ -∗ twptp S d (t ++ t₂)) ∧ twptp S d t)) t₁ -∗
      twptp S d (t₁ ++ t₂))) (fun t₂ => ?_) t₂
  refine forall_intro fun t₁ => wand_intro ?_
  refine Entails.trans ?_ twptp_unfold.2
  refine twptpPre_intro fun σ₁ obs t' σ₂ hs => ?_
  rcases step_append_inv t₁ t₂ hs with ⟨t₁', hs₁, hp⟩ | ⟨t₂', hs₂, hp⟩
  · iintro ⟨⟨Ht₂, Ht₁⟩, HSI⟩
    imod twptpPre_elim hs₁ $$ [Ht₁ HSI] with ⟨HSI, IH₁⟩
    · isplitl [Ht₁]
      · iexact Ht₁
      · iexact HSI
    imodintro
    isplitl [HSI]
    · iexact HSI
    iapply twptp_perm hp.symm
    icases IH₁ with ⟨IH₁, -⟩
    iapply IH₁
    iapply twptp_unfold.2
    iapply twptpPre_monotone (fun _ => and_elim_r) t₂
    iexact Ht₂
  · iintro ⟨⟨Ht₂, Ht₁⟩, HSI⟩
    imod twptpPre_elim hs₂ $$ [Ht₂ HSI] with ⟨HSI, IH₂⟩
    · isplitl [Ht₂]
      · iexact Ht₂
      · iexact HSI
    imodintro
    isplitl [HSI]
    · iexact HSI
    iapply twptp_perm hp.symm
    icases IH₂ with ⟨IH₂, -⟩
    iapply IH₂ $$ %t₁ Ht₁

theorem twptp_app (t₁ t₂ : List Expr) : twptp S d t₁ ∗ twptp S d t₂ ⊢ twptp S d (t₁ ++ t₂) := by
  have key : twptp S d t₁ ⊢ ∀ t₂, twptp S d t₂ -∗ twptp S d (t₁ ++ t₂) := by
    refine twptp_ind_strong
      (X := fun t₁ => iprop(∀ t₂, twptp S d t₂ -∗ twptp S d (t₁ ++ t₂))) (fun t₁ => ?_) t₁
    refine forall_intro fun t₂ => wand_intro ?_
    iintro ⟨Ht₁, Ht₂⟩
    ihave H := twptp_app_inner t₂ $$ Ht₂
    iapply H $$ %t₁ Ht₁
  iintro ⟨H₁, H₂⟩
  ihave H := key $$ H₁
  iapply H $$ %t₂ H₂

theorem twptp_of_bigSepL (t : List Expr) :
    ([∗list] e ∈ t, twptp S d [e]) ⊢ twptp S d t := by
  induction t with
  | nil => exact BigSepL.bigSepL_nil.1.trans twptp_nil
  | cons e t ih =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ e => twptp S d [e])).1.trans
      ((sep_mono_right ih).trans (twptp_app [e] t))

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

/-- The total weakest precondition of a thread pool makes it strongly normalizing from any state of
the state interpretation, under a masked update. -/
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

end ThreadPool

/-! ## Termination in a model -/

section Model

variable {Nm K : Type _} {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  {M : Type _} [UCMRA M] [Registry (Pred M) Nm K] [ProgramG (Pred M) State Val]
  {S : NSet Nm} {P : Pred M}

/-- Total adequacy: a total weakest precondition, established under a masked update next to the
state interpretation of `σ`, at a decoder chosen after a basic update, from a premise initial over
the domain, terminates: every execution of `[e]` from `σ`, forked threads included, is finite. -/
theorem twp_total (hP : Initial S P) {e : Expr} {σ : State} {Φ : Val → Pred M}
    (h : P ⊢ |==> ∃ d : K → Pred M, fupd S d S S iprop(stateInterp σ ∗ twp S d S e Φ)) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) := by
  refine fupd_soundness_of_holds (E := S) hP
    (h.trans (bupd_mono (exists_mono fun _ => fupd_elim ?_)))
  iintro ⟨HSI, Htwp⟩
  ihave Ht := twp_twptp $$ Htwp
  ihave H := twptp_total [e] $$ Ht
  iapply H $$ %σ HSI

end Model

end NoStepIndex

end
