/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashWorker.Kill

/-! # A language whose threads crash: the reviver

`reviver_spec`: reviving a crashed worker receives its node from the physical round and puts it
back in the shared invariant. See `docs/adequacy.md`, §6.

## Main statements
`reviver_spec` -/

@[expose] public noncomputable section

namespace Lantana.CrashWorker

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (Reducible)
open Ordinals (Ordinal)

section Reviver
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [StVarIn B] {s : Ordinal.{0}} {G : L.Know}
  {J : LCallSpec B GF Exp Unit} {rh gh : LConf B GF Exp Unit → iProp B GF}

/-- The reviver revives, from any state of the protocol. -/
theorem reviver_spec (k : OblId) (T : OblIds) (kids : OblId → OblIds) :
    crashHandle L s k T kids ⊢ thActive 2 -∗ thKids 2 ∅ -∗ thCarriers 2 ∅ -∗
      glwp L.bound (L.dec G) J rh gh 2 ⊤ Exp.revive fun _ => Th.done 2 := by
  iintro #HI Ha2 Hk2 HG
  iapply glwp_step (rfl : toVal Exp.revive = none)
  simp only [stateInterp_eq]
  iintro %σ₁ %es %tp %hi ⟨%hS, Hs⟩
  iinv HI with HC Hclose
  iunfold crashInv at HC
  icases HC with ⟨%b, %f, Hv, HC⟩
  ihave %hbf := ghostVarAt_agree $$ [$Hs $Hv]
  obtain ⟨hb, hf⟩ : σ₁ = b ∧ fin tp = f := Prod.mk.inj hbf
  subst hb
  have hred : Reducible (Exp.revive, σ₁) :=
    ⟨[], .ret, true, [], .revive σ₁, rfl⟩
  have hfin : fin (tp.set 2 .ret) = fin tp := fin_set_ne (by decide) _
  have hS' : Shape (tp.set 2 .ret) := hS.set_ne (by decide) fun _ h => Exp.noConfusion h
  have hkeep : ∀ σ, Cfg.Crashed (tp.set 2 .ret, σ) = Cfg.Crashed (tp, σ) := fun _ =>
    crashed_set_eq hi (fun _ h => Exp.noConfusion h) (fun _ h => Exp.noConfusion h)
  have hlen : 0 < tp.length := by
    rcases hS.2 with ⟨n, h⟩ | h <;> exact (List.getElem?_eq_some_iff.mp h).1
  rw [hf] at hfin
  rw [hf]
  iapply NoStepIndex.fupd_mask_intro empty_subset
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
    imod ghostVarAt_update_halves (true, f) $$ [$Hs $Hv] with ⟨Hs, Hv⟩
    imodintro
    isplitl [Hs]
    · rw [hfin]
      iframe Hs
      ipureintro
      exact hS'
    iintro HG
    imodintro
    cases f <;> cases σ₁
    · obtain ⟨n, hn⟩ := hS.work_of_fin_eq_false hf
      isplitl []
      · iapply Th.nodes_none _ fun j _ h => not_crashed_true _ j h.2
      iintro Hout
      icases Th.nodes_elim hlen
        ⟨crashed_cfg_iff.mpr ⟨⟨n, hn⟩, rfl⟩, not_crashed_true _ 0⟩ $$ Hout with ⟨Ha0, Hk0⟩
      imod Hcl with -
      imod Hclose $$ [Hv Ha0 Hk0 HC] with -
      · iunfold crashInv
        iexists true, false
        iframe Hv
        simp only [crashProto]
        iright
        iframe Ha0 Hk0 HC
      iapply ret_done ⊤ 2 $$ Ha2 Hk2
    · iapply Th.nodes_unchanged _ (hkeep true)
      imod Hcl with -
      imod Hclose $$ [Hv HC] with -
      · iunfold crashInv
        iexists true, false
        iframe Hv HC
      iapply ret_done ⊤ 2 $$ Ha2 Hk2
    all_goals
      iapply Th.nodes_unchanged _ (Cfg.crashed_eq_of_iff fun j =>
        ⟨fun h => (not_crashed_of_fin hS' hfin _ j h).elim,
          fun h => (not_crashed_of_fin hS hf _ j h).elim⟩)
      imod Hcl with -
      imod Hclose $$ [Hv] with -
      · iunfold crashInv
        iexists true, true
        iframe Hv
        simp only [crashProto]
        itrivial
      iapply ret_done ⊤ 2 $$ Ha2 Hk2

end Reviver

end Lantana.CrashWorker
