/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.WeakestPre.Lang
public import Lantana.Model.Rounds

/-! # Tests of the custody of the state interpretation

`glwp_stateInterp_mupd`, `glwp_stateInterp_mupd_mask` and `mupd_of_stateInterp`, at the language
of workers and its closed base, whose state interpretation is a ledger of the threads' bills
(`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`): the bill of a thread comes out of the ledger,
a model update of the forest reads it with the thread's children, and it goes back, before a step
of the thread or a call of a call specification.
See `Lantana/ProgramLogic/WeakestPre/WeakestPre.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.Rules

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.WeakestPre.Lang
open Iris.ProgramLogic (toVal)
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Unit} {r g : LConf Base GF Exp Unit → iProp Base GF} {i : ThreadId}
  {E E' : NSet Name} {Φ : Unit → iProp Base GF}

/-- The children of a thread are on its bill, by a model update of the forest that gives both
back. -/
theorem kids_subset_mupdBase (n : Nat) (i : ThreadId) (D K : OblIds) :
    thCarriers i D ⊢@{iProp Base GF} thKids i K -∗
      mupdBase β d n iprop(⌜K ⊆ D⌝ ∗ thCarriers i D ∗ thKids i K) := by
  rw [Th.carriers_unfold, Par.kids_unfold]
  exact OPreds.bill_kids_subset_mupdBase n i D K

/-- A thread reads its bill in custody (`glwp_stateInterp_mupd`): the bill comes out of the
ledger, the model update finds the thread's children on it, and the bill goes back. -/
theorem kids_on_bill (m : Nat) (K : OblIds) :
    thKids i K ∗ (∀ D, ⌜K ⊆ D⌝ -∗ thKids i K -∗ glwp β d J r g i E (.work m) Φ) ⊢
      glwp β d J r g i E (.work m) Φ := by
  iintro ⟨Hk, Hcont⟩
  iapply glwp_stateInterp_mupd rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc_self hi $$ Hs with ⟨⟨%D, HD, HF⟩, Hs⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  imod kids_subset_mupdBase n i D K $$ HD Hk with ⟨%hK, HD, Hk⟩
  imodintro
  imod Hclose
  imodintro
  isplitl [Hs HD HF]
  · iapply Hs
    iexists D
    iframe HD HF
  · iapply Hcont $$ %D %hK Hk

/-- The same in custody returned at a smaller mask `E'` (`glwp_stateInterp_mupd_mask`), from
which a masked model update goes back to `E`. -/
example (hE : E' ⊆ E) (m : Nat) (K : OblIds) :
    thKids i K ∗ (∀ D, ⌜K ⊆ D⌝ -∗ thKids i K -∗ glwp β d J r g i E (.work m) Φ) ⊢
      glwp β d J r g i E (.work m) Φ := by
  iintro ⟨Hk, Hcont⟩
  iapply glwp_stateInterp_mupd_mask (E' := E') rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc_self hi $$ Hs with ⟨⟨%D, HD, HF⟩, Hs⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  imod kids_subset_mupdBase n i D K $$ HD Hk with ⟨%hK, HD, Hk⟩
  imodintro
  imod Hclose
  imod fupd_mask_subset (β := β) (d := d) hE with Hback
  imodintro
  isplitl [Hs HD HF]
  · iapply Hs
    iexists D
    iframe HD HF
  · iapply fupd_mupd
    imod Hback
    imodintro
    iapply Hcont $$ %D %hK Hk

/-- Custody in front of a call of `J` (`glwp_stateInterp_mupd`, then `call_glwp`): the thread
reads its bill, then calls `J`, whose continuation is plain code against `J`. -/
example (m : Nat) (K : OblIds) :
    thKids i K ∗ (∀ D, ⌜K ⊆ D⌝ -∗ thKids i K -∗ J.call (plwpConf β d J ⊥) (i, E, .work m, Φ)) ⊢
      plwp β d J ⊥ i E (.work m) Φ := by
  iintro ⟨Hk, Hcont⟩
  iapply kids_on_bill m K
  iframe Hk
  iintro %D %hK Hk
  iapply call_glwp
  iapply Hcont $$ %D %hK Hk

/-- Custody without the thread's fact, for any expression, from `mupd_of_stateInterp` and
`mupd_glwp`. -/
example (e : Exp) :
    (∀ (n : Nat) (σ : St) (es : List Unit) (tp : ThreadPool Exp),
      stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E
        iprop(stateInterp σ es tp ∗ glwp β d J r g i E e Φ)))) ⊢
      glwp β d J r g i E e Φ :=
  mupd_of_stateInterp.trans mupd_glwp

/-- The state interpretation is opened in front of a call of `J`: a resource `P` that it gives
pays for the call (`glwp_stateInterp_mupd` and `call_glwp`). -/
example {e : Exp} (he : toVal e = none) {P : iProp Base GF}
    (hsi : ∀ (σ : St) (es : List Unit) (tp : ThreadPool Exp),
      stateInterp σ es tp ⊢ iprop(|==> (stateInterp σ es tp ∗ P))) :
    (P -∗ J.call (plwpConf β d J ⊥) (i, E, e, Φ)) ⊢ plwp β d J ⊥ i E e Φ := by
  iintro Hcall
  iapply glwp_stateInterp_mupd he
  iintro %K %n %σ %es %tp %_ %_ Hs
  imod hsi $$ Hs with ⟨Hs, HP⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  imodintro
  imod Hclose
  imodintro
  iframe Hs
  iapply call_glwp
  iapply Hcall $$ HP

end LantanaTest.ProgramLogic.WeakestPre.Rules
