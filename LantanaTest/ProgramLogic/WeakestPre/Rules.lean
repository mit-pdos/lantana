/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.WeakestPre.Lang
public import Lantana.ProgramLogic.Obligations.Forest
public import Lantana.ProgramLogic.Obligations.Predicates

/-! # Tests of the custody of the state interpretation

`glwp_stateInterp_mupd`, `glwp_stateInterp_mupd_mask` and `mupd_of_stateInterp`, at the language
of workers and its closed base, whose state interpretation is a ledger of the threads' bills
(`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`): the bill of a thread comes out of the ledger,
a model update of the forest creates an obligation below the thread and puts it on the bill, and
the bill goes back with the fuel of the obligation, before a step of the thread or a call of a call
specification.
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

/-- A thread running `work m` creates an obligation below itself by `glwp_stateInterp_mupd`: its
bill comes out of the ledger, `Obl.new_mupdBase` adds the obligation, and the bill goes back. -/
theorem create (m : Nat) (K : OblIds) (ℓ : Layer) :
    thKids i K ⊢ (∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ glwp β d J r g i E (.work m) Φ) -∗
      glwp β d J r g i E (.work m) Φ := by
  iintro Hk Hcont
  iapply glwp_stateInterp_mupd rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc_self hi $$ Hs with ⟨⟨%D, HD, HF⟩, Hs⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  imod Obl.new_mupdBase n (.thread i) K D ℓ (cost (Exp.work m) : Measure) $$ [] Hk HD
    with ⟨%k, %hk, Hk, HD, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  imodintro
  imod Hclose
  imodintro
  isplitl [Hs HD HF Hf]
  · iapply Hs
    iexists D.insert k
    iframe HD
    iapply Obl.fuels_insert D k ℓ $$ Hf HF
  · iapply Hcont $$ %k %hk Hk Hkk Ha Hw

/-- The same with the custody returned at a smaller mask `E'` (`glwp_stateInterp_mupd_mask`),
from which a masked model update goes back to `E`. -/
example (hE : E' ⊆ E) (m : Nat) (K : OblIds) (ℓ : Layer) :
    thKids i K ⊢ (∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ glwp β d J r g i E (.work m) Φ) -∗
      glwp β d J r g i E (.work m) Φ := by
  iintro Hk Hcont
  iapply glwp_stateInterp_mupd_mask (E' := E') rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc_self hi $$ Hs with ⟨⟨%D, HD, HF⟩, Hs⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  imod Obl.new_mupdBase n (.thread i) K D ℓ (cost (Exp.work m) : Measure) $$ [] Hk HD
    with ⟨%k, %hk, Hk, HD, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  imodintro
  imod Hclose
  imod fupd_mask_subset (β := β) (d := d) hE with Hback
  imodintro
  isplitl [Hs HD HF Hf]
  · iapply Hs
    iexists D.insert k
    iframe HD
    iapply Obl.fuels_insert D k ℓ $$ Hf HF
  · iapply fupd_mupd
    imod Hback
    imodintro
    iapply Hcont $$ %k %hk Hk Hkk Ha Hw

/-- Custody at a call specification: the thread creates the obligation in the same way (`create`
at `plwp β d J ⊥`), then calls `J` (`call_glwp`), whose continuation is plain code against `J`. -/
theorem create_call (m : Nat) (K : OblIds) (ℓ : Layer) :
    thKids i K ⊢ (∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ J.call (plwpConf β d J ⊥) (i, E, Exp.work m, Φ)) -∗
      plwp β d J ⊥ i E (.work m) Φ := by
  iintro Hk Hcont
  iapply create m K ℓ $$ Hk
  iintro %k %hk Hk Hkk Ha Hw
  iapply call_glwp
  iapply Hcont $$ %k %hk Hk Hkk Ha Hw

/-- Custody without the thread's fact, for any expression, from `mupd_of_stateInterp` and
`mupd_glwp`. -/
example (e : Exp) :
    (∀ (n : Nat) (σ : St) (es : List Unit) (tp : ThreadPool Exp),
      stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E
        iprop(stateInterp σ es tp ∗ glwp β d J r g i E e Φ)))) ⊢
      glwp β d J r g i E e Φ :=
  mupd_of_stateInterp.trans mupd_glwp

/-- The state interpretation is opened in front of a call of `J`: a resource `P` that it gives
pays for the call (`glwp_stateInterp_mupd` and `call_glwp` at `plwp β d J ⊥`). -/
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
