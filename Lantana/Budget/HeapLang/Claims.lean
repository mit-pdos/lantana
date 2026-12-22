/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Claims
public import Lantana.Budget.HeapLang.Tactics

/-! # Claims paid by units

A triple claim whose precondition holds a unit of a depth for the bill of the thread, in place of
fuel of a measure, is known as a claim is (`Sig.known_intro_pure_step_triple`), from the proof of
its pure first step and of the reduct, where the proof has the cost that the unit pays in place
of the unit (`Budget.known_intro_pure_step_triple`). The introduction of a claim pays its first
step with no update before it, and a unit gives fuel only through one (`Budget.pay`): the claim
is known at the cost, then at the unit by consequence.

A family of claims paid by units is known together by coinduction
(`Budget.known_cofix_map_pure_step_triple`), where the proof of each may use the claims of the
family at their units: the consequence is taken at the validity of each claim at a generated
knowledge, where the update that pays is allowed, not at what is known.

## Main statements
`Budget.known_intro_pure_step_triple`, `Budget.known_cofix_map_pure_step_triple` -/

@[expose] public noncomputable section

namespace Lantana.Budget
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana.Formula Lantana.Model Lantana.HeapLang
open Iris.ProgramLogic.ToVal (ofVal)
open Iris.ProgramLogic.Language.Notation

section Claims
variable {S : Sig}

/-- `Sig.known_intro_pure_step_triple` at a claim paid by a unit: the triple claim whose
precondition is the bill `D` of the thread, a unit of the depth `d` for it and `p` is known from
the proof of its pure first step with the cost `κ`, below `d`, in place of the unit. The
introduction pays the step with no update before it, and a unit gives fuel only through one
(`Budget.pay`): the claim is known at the cost, then at the unit. -/
theorem known_intro_pure_step_triple {E : NSet Name} {e e' : Exp} {D : OblIds} {L : Layer}
    {d : Depth} (κ : Cost) (hκ : κ.Below d) {p : ThreadId → S.Code}
    {q : ThreadId → Val → S.Code} {P : ThreadId → S.Know → S.iProp}
    {Q : ThreadId → Val → S.Know → S.iProp} [∀ i, (p i).Means (P i)]
    [∀ i v, (q i v).Means (Q i v)] {R : S.iProp}
    (hR : ∀ G [S.Generated G] (C : List ECtxItem) (i : ThreadId)
      {r g : LConf S.Base S.GF Exp Val → S.iProp},
      ⊢ ∀ Φ, R ∗ (thCarriers i D ∗ paid D L κ ∗ P i G) -∗
        (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗
        ∃ D' W, stepPre i D' W ∗
          (threadExpr i C e' ∗ stepPost i D' W -∗ S.glwpAt G r g i E e' Φ))
    (hstep : e -ᵖ-> e' := by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ S.knownTriple S.known E e (fun i => code(thCarriers i D ∗ unit D L d ∗ p i)) q := by
  refine (Sig.known_intro_pure_step_triple (p := fun i => code(thCarriers i D ∗ paid D L κ ∗ p i))
    (q := q) hR hstep).trans (emp_sep.2.trans (wand_elim
      (Sig.known_consequence_triple fun G _ i => ?_)))
  iintro ⟨-, HD, HB, HP⟩
  imod pay κ hκ $$ HB with HB
  imodintro
  iframe HD HB HP
  iintro %v HQ
  imodintro
  iexact HQ

end Claims

/-! ## Validity at a knowledge -/

section Validity
variable {S : Sig} {G : S.Know} {C : List ECtxItem} {E : NSet Name} {e : Exp}
  {p : ThreadId → S.Code} {q : ThreadId → Val → S.Code} {P : ThreadId → S.Know → S.iProp}
  {Q : ThreadId → Val → S.Know → S.iProp}

/-- The precondition of the triple claim at the context `C` means the token and `P i`. -/
private theorem pred_pre [∀ i, (p i).Means (P i)] (G : S.Know) (i : ThreadId) :
    (code(threadExpr i C e ∗ p i) : S.Code).pred G = iprop(threadExpr i C e ∗ P i G) :=
  congrFun (Code.Means.pred_eq (p := code(threadExpr i C e ∗ p i))) G

/-- The postcondition of the triple claim at the context `C` means the token and `Q i v`. -/
private theorem pred_post [∀ i v, (q i v).Means (Q i v)] (G : S.Know) (i : ThreadId) (v : Val) :
    (code(threadExpr i C (ofVal v) ∗ q i v) : S.Code).pred G =
      iprop(threadExpr i C (ofVal v) ∗ Q i v G) :=
  congrFun (Code.Means.pred_eq (p := code(threadExpr i C (ofVal v) ∗ q i v))) G

/-- The triple claim at the context `C` is valid at `G` from a pure step of its program to `e'`,
from the premise of `Sig.known_intro_pure_step_triple` at `G`. -/
private theorem valid_of_pure_step_triple [∀ i, (p i).Means (P i)]
    [∀ i v, (q i v).Means (Q i v)] {R : S.iProp} {e' : Exp} (hstep : e -ᵖ-> e')
    (hR : ∀ (i : ThreadId) {r g : LConf S.Base S.GF Exp Val → S.iProp},
      ⊢ ∀ Φ, R ∗ P i G -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗
        ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗ S.glwpAt G r g i E e' Φ)) :
    R ⊢ S.theory.valid G (S.tripleClaim C E e p q) := by
  refine Entails.trans ?_ (Theory.valid_of_pure_step_triple S.theory
    (ς := fun i e => threadExpr i C e) hstep (fun i => keepsCrashed i e)
    (fun _ => neverGranted_of_purePrimStep hstep))
  iintro HR %i Hpre
  ihave ⟨HT, HP⟩ := (BiEntails.of_eq (pred_pre (p := p) (P := P) G i)).1 $$ Hpre
  iframe HT
  ihave ⟨%D, %W, ⟨HD, HF, HW⟩, Hk⟩ := hR i (r := ⊥) (g := ⊥) $$
    %(fun v => (code(threadExpr i C (ofVal v) ∗ q i v) : S.Code).pred G) [$HR $HP] []
  · iintro %v Hv
    iapply (BiEntails.of_eq (pred_post (q := q) (Q := Q) G i v)).2 $$ Hv
  iexists D
  iframe HD HF
  iexists W
  iframe HW
  iintro HT HD HW
  iapply Hk
  simp only [stepPost]
  iframe HT HD HW

/-- The consequence of a valid triple claim at `G`: the claim with a precondition that gives the
first's through a basic update is valid at `G`. -/
private theorem valid_consequence_triple {p' : ThreadId → S.Code}
    {P' : ThreadId → S.Know → S.iProp} [∀ i, (p i).Means (P i)] [∀ i, (p' i).Means (P' i)]
    (h : ∀ i, P' i G ⊢ |==> P i G) :
    S.theory.valid G (S.tripleClaim C E e p q) ⊢ S.theory.valid G (S.tripleClaim C E e p' q) := by
  rw [Theory.valid_call, Theory.valid_call]
  refine emp_sep.2.trans (LClaims.valid_consequence (A := callsClaims S.level G) rfl
    Iris.Std.LawfulSet.subset_refl fun i => ?_)
  simp only [Code.eval_callPre_tripleClaim, Code.eval_callPost_tripleClaim]
  iintro ⟨-, Hpre⟩
  ihave ⟨HT, HP⟩ := (BiEntails.of_eq (pred_pre (p := p') (P := P') G i)).1 $$ Hpre
  imod h i $$ HP with HP
  imodintro
  isplitl [HT HP]
  · iapply (BiEntails.of_eq (pred_pre (p := p) (P := P) G i)).2
    iframe HT HP
  iintro %v Hv
  imodintro
  iexact Hv

end Validity

/-! ## A family of claims paid by units, by coinduction -/

section Family
variable {S : Sig}

/-- `Budget.known_intro_pure_step_triple` for a family of claims, known at every context together
by coinduction: the precondition `P j i` of each claim, which holds a unit, gives by a basic
update (`Budget.pay`) the precondition `P' j i` of the proof of its pure first step, which holds
the cost paid in its place (`hpay`); the premise of each is at a `G` at which every `R j` gives
the claims of the family themselves, at their preconditions with units. A claim at a unit is
valid at `G` as the consequence of the claim at the cost, whose validity is the premise's. -/
theorem known_cofix_map_pure_step_triple {α : Type _} {E : α → NSet Name} {e e' : α → Exp}
    {p p' : α → ThreadId → S.Code} {q : α → ThreadId → Val → S.Code}
    {P P' : α → ThreadId → S.Know → S.iProp} {Q : α → ThreadId → Val → S.Know → S.iProp}
    [∀ j i, (p j i).Means (P j i)] [∀ j i, (p' j i).Means (P' j i)]
    [∀ j i v, (q j i v).Means (Q j i v)] {R : α → S.iProp}
    (hpay : ∀ (G : S.Know) [S.Generated G] (j : α) (i : ThreadId), P j i G ⊢ |==> P' j i G)
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ S.knownTriple G (E j) (e j) (p j) (q j)) →
      ∀ j (C : List ECtxItem) (i : ThreadId) {r g : LConf S.Base S.GF Exp Val → S.iProp},
        ⊢ ∀ Φ, R j ∗ P' j i G -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q j i v G -∗ Φ v) -∗
          ∃ D W, stepPre i D W ∗
            (threadExpr i C (e' j) ∗ stepPost i D W -∗ S.glwpAt G r g i (E j) (e' j) Φ))
    (hstep : ∀ j, e j -ᵖ-> e' j) (j : α) :
    R j ⊢ S.knownTriple S.known (E j) (e j) (p j) (q j) := by
  refine forall_intro fun C => S.theory.known_cofix_map (P := fun x : α × List ECtxItem => R x.1)
    (fun x => S.tripleClaim x.2 (E x.1) (e x.1) (p x.1) (q x.1)) (fun G hG hself x => ?_) (j, C)
  have : S.Generated G := ⟨hG⟩
  exact (valid_of_pure_step_triple (p := p' x.1) (hstep x.1)
    (hR G (fun j => forall_intro fun C => hself (j, C)) x.1 x.2)).trans
    (valid_consequence_triple (hpay G x.1))

end Family

end Lantana.Budget

end
