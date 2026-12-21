/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.WeakestPre.Rules
public import Lantana.ProgramLogic.WeakestPre.Lifting

/-! # Tests of the steps of the workers

The steps of the language of workers by `glwp_lift_step_nodes_si_late`, at its closed base
(`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`): the bill and the fuel of one step of each of
its obligations come out of the ledger, and the bill goes back with the fuel the reduct needs. A
thread creates an obligation below itself (`Rules.create`), then steps.
See `Lantana/ProgramLogic/WeakestPre/Lifting.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.Steps

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.WeakestPre.Lang
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Unit} {r g : LConf Base GF Exp Unit → iProp Base GF} {i : ThreadId}
  {E : NSet Name} {Φ : Unit → iProp Base GF}

/-- A step by `glwp_lift_step_nodes_si_late`: the bill and the fuel of one step of each of its
obligations come out of the ledger, and the bill goes back with the fuel that `work m` needs. -/
theorem step (m : Nat) :
    glwp β d J g g i E (.work m) Φ ⊢ glwp β d J r g i E (.work (m + 1)) Φ := by
  iintro Hwp
  iapply glwp_lift_step_nodes_si_late rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc hi $$ Hs with ⟨⟨%D, HD, HF⟩, Hs⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], .work m, (), [], .work m⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _
  simp only [cost]
  icases Obl.fuels_add (m + 1) 1 D $$ HF with ⟨HF, HF1⟩
  ihave Hc := Fair.counts_none (B := Base) (GF := GF) (Idx := Empty)
  imodintro
  iexists D, D
  iframe HD
  isplitl [HF1]
  · ileft
    iframe HF1
    ipureintro
    rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD - - - -
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hs HD HF]
  · iapply Hs
    iexists D
    simp only [cost]
    iframe HD HF
  iapply mupd_intro
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed _ _ j h.2
  iintro -
  iapply mupd_fupd_left
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iexact Hwp
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- The last step, to the value, as in `step`; the bill goes back with no fuel. -/
theorem finish : Φ () ⊢ glwp β d J r g i E (.work 0) Φ := by
  iintro HΦ
  iapply glwp_lift_step_nodes_si_late rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc hi $$ Hs with ⟨⟨%D, HD, HF⟩, Hs⟩
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], .ret, (), [], .finish⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _
  simp only [cost]
  icases Obl.fuels_add 0 1 D $$ HF with ⟨HF, HF1⟩
  ihave Hc := Fair.counts_none (B := Base) (GF := GF) (Idx := Empty)
  imodintro
  iexists D, D
  iframe HD
  isplitl [HF1]
  · ileft
    iframe HF1
    ipureintro
    rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD - - - -
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hs HD HF]
  · iapply Hs
    iexists D
    simp only [cost]
    iframe HD HF
  iapply mupd_intro
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed _ _ j h.2
  iintro -
  iapply mupd_fupd_left
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply glwp_value (v := ())
    iexact HΦ
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- A thread creates an obligation below itself, then steps, paying one unit of fuel of each
obligation of its bill, the new one among them. -/
example (m : Nat) (K : OblIds) (ℓ : Layer) :
    thKids i K ⊢ (∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ glwp β d J g g i E (.work m) Φ) -∗
      glwp β d J r g i E (.work (m + 1)) Φ := by
  iintro Hk Hcont
  iapply Rules.create (m + 1) K ℓ $$ Hk
  iintro %k %hk Hk Hkk Ha Hw
  iapply step m
  iapply Hcont $$ %k %hk Hk Hkk Ha Hw

end LantanaTest.ProgramLogic.WeakestPre.Steps
