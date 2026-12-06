/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Crash.Kill

/-! # A language whose threads crash: the reviver

`reviver_spec`: reviving a crashed worker receives its node from the physical round and puts it
back in the shared invariant. See `docs/adequacy.md`, §6.
-/

@[expose] public noncomputable section

namespace LantanaTest.Crash

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

section Reviver
variable {GF : BundledGFunctors} [ModelGS Empty GF] [CrashGS GF]

/-- The reviver revives, from any state of the protocol. -/
theorem reviver_spec (k : OblId) (S : OblIds) (kids : OblId → OblIds) :
    inv invN (crashInv (GF := GF) k S kids) ⊢ £ₙ 1 -∗ thActive 2 -∗ thKids 2 ∅ -∗ thCarriers 2 ∅ -∗
      lWP Exp.revive @ 2; ⊤ {{ fun _ => Th.done 2 }} := by
  iintro #HI Hc Ha2 Hk2 HG
  iapply lwp_step (rfl : toVal Exp.revive = none)
  simp only [stateInterp_eq]
  iintro %σ₁ %es %tp %hi ⟨%hS, Hs⟩
  imod inv_acc invN_subset $$ HI with ⟨HC, Hclose⟩
  imod lc_fupd_elim_later $$ Hc HC with HC
  iunfold crashInv at HC
  icases HC with ⟨%b, %f, Hv, HC⟩
  icombine Hs Hv gives %⟨-, hbf⟩
  obtain ⟨hb, hf⟩ : σ₁ = b ∧ fin tp = f := Prod.mk.inj hbf
  subst hb
  have hred : Stuckness.MaybeReducible .NotStuck (Exp.revive, σ₁) :=
    ⟨[], .ret, true, [], .revive σ₁, rfl⟩
  have hfin : fin (tp.set 2 .ret) = fin tp := fin_set_ne (by decide) _
  have hS' : Shape (tp.set 2 .ret) := hS.set_ne (by decide) fun _ h => Exp.noConfusion h
  have hkeep : ∀ σ, Cfg.Crashed (tp.set 2 .ret, σ) = Cfg.Crashed (tp, σ) := fun _ =>
    crashed_set_eq hi (fun _ h => Exp.noConfusion h) (fun _ h => Exp.noConfusion h)
  have hlen : 0 < tp.length := by
    rcases hS.2 with ⟨n, h⟩ | h <;> exact (List.getElem?_eq_some_iff.mp h).1
  rw [hf] at hfin
  rw [hf]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isplitr
  · ipureintro
    exact hred
  iexists ∅, ∅
  iframe HG
  isplitr
  · iapply bill_empty
  iintro %e₂ %σ₂ %hst
  cases hst with
  | revive =>
    imod ghost_var_update_halves (true, f) _ _ _ $$ Hs Hv with ⟨Hs, Hv⟩
    imodintro
    isplitl [Hs]
    · rw [hfin]
      iframe Hs
      ipureintro
      exact hS'
    iintro HG
    iapply alc_intro
    imodintro
    cases f <;> cases σ₁
    · -- crashed: the step recovers the worker
      obtain ⟨n, hn⟩ := hS.work_of_fin_eq_false hf
      isplitl []
      · iapply Th.nodes_none _ fun j _ h => not_crashed_true _ j h.2
      iintro Hout
      icases Th.nodes_elim hlen
        ⟨crashed_cfg_iff.mpr ⟨⟨n, hn⟩, rfl⟩, not_crashed_true _ 0⟩ $$ Hout with ⟨Ha0, Hk0⟩
      imod Hcl with -
      imod Hclose $$ [Hv Ha0 Hk0 HC] with -
      · inext
        iunfold crashInv
        iexists true, false
        iframe Hv
        simp only [crashProto]
        iright
        iframe Ha0 Hk0 HC
      iapply ret_done ⊤ 2 $$ Ha2 Hk2
    · -- alive and unfinished: nothing changes
      iapply Th.nodes_unchanged _ (hkeep true)
      imod Hcl with -
      imod Hclose $$ [Hv HC] with -
      · inext
        iunfold crashInv
        iexists true, false
        iframe Hv HC
      iapply ret_done ⊤ 2 $$ Ha2 Hk2
    all_goals
      -- finished
      iapply Th.nodes_unchanged _ (Cfg.crashed_eq_of_iff fun j =>
        ⟨fun h => (not_crashed_of_fin hS' hfin _ j h).elim,
          fun h => (not_crashed_of_fin hS hf _ j h).elim⟩)
      imod Hcl with -
      imod Hclose $$ [Hv] with -
      · inext
        iunfold crashInv
        iexists true, true
        iframe Hv
        simp only [crashProto]
        itrivial
      iapply ret_done ⊤ 2 $$ Ha2 Hk2

end Reviver

end LantanaTest.Crash
