/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashWorker.Kill
public import Lantana.ProofMode.Cofix

/-! # A language whose threads crash: the worker

`worker_spec`: the worker pays its bill while alive, discharges its obligations and ends its
thread when it finishes, and steps for free while crashed, by coinduction (`lwp_cofix`).
See `docs/adequacy.md`, §6.

## Main statements
`worker_pay`, `worker_spec` -/

@[expose] public noncomputable section

namespace Lantana.CrashWorker

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Ordinals (Ordinal)

/-! ## The worker's entry of the pool -/

theorem fin_eq_false_of_work {tp : ThreadPool Exp} {n : Nat} (hi : tp[0]? = some (.work n)) :
    fin tp = false := by
  unfold fin
  rw [hi]
  simp

theorem fin_set_zero {tp : ThreadPool Exp} {e₁ : Exp} (hi : tp[0]? = some e₁) (e : Exp) :
    fin (tp.set 0 e) = decide (e = .ret) := by
  unfold fin
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1]
  simp

theorem fin_set_work {tp : ThreadPool Exp} {e₁ : Exp} (hi : tp[0]? = some e₁) (n : Nat) :
    fin (tp.set 0 (.work n)) = false := by
  rw [fin_set_zero hi]
  simp

theorem fin_set_ret {tp : ThreadPool Exp} {e₁ : Exp} (hi : tp[0]? = some e₁) :
    fin (tp.set 0 .ret) = true := by
  rw [fin_set_zero hi]
  simp

/-! ## The worker -/

section Pay
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ModelIn Empty B]

/-- The worker pays its bill `D` (`∅` or `{k}`) out of the fuel of `k`. -/
theorem worker_pay (k : OblId) (D : OblIds) (hD : D = ∅ ∨ D = {k}) (tp : ThreadPool Exp)
    (σ : St) (m : Nat) :
    Obl.fuels {k} ((m + 1 : Nat) : Measure) ⊢@{iProp B GF}
      Obl.fuels {k} (m : Measure) ∗
        (Obl.fuels D 1 ∗ ⌜D = D⌝ ∨ ⌜Cfg.Crashed (tp, σ) 0 ∧ D = ∅⌝) := by
  iintro HF
  icases Obl.fuels_add m 1 {k} $$ HF with ⟨HF, HF1⟩
  iframe HF
  ileft
  rcases hD with rfl | rfl
  · isplitl
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  · iframe HF1
    ipureintro
    rfl

end Pay

section Worker
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [StVarIn B] {s : Ordinal.{0}} {G : L.Know}
  {J : LCallSpec B GF Exp Unit} {rh gh : LConf B GF Exp Unit → iProp B GF}

/-- The worker: from `work m`, with its bill `D` and the fuel of `k` for `m + 1` steps, it works
until it finishes, or loops for ever while crashed. -/
theorem worker_spec (k : OblId) (T : OblIds) (kids : OblId → OblIds)
    (hF : HangsBelow {k} T kids) :
    crashHandle L s k T kids ⊢ ∀ (m : Nat) (D : OblIds), thCarriers 0 D -∗
      ⌜D = ∅ ∨ D = {k}⌝ -∗ Obl.fuels {k} ((m + 1 : Nat) : Measure) -∗
      glwp L.bound (L.dec G) J rh gh 0 ⊤ (Exp.work m) fun _ => Th.done 0 := by
  iintro #HI %m %D HG HB HF
  lwp_cofix as IH generalizing %m %D
  icases HB with %hB
  iapply glwp_step (rfl : toVal (Exp.work m) = none)
  simp only [stateInterp_eq]
  iintro %σ₁ %es %tp %hi ⟨%hS, Hs⟩
  have hS' : ∀ e, ((∃ n, e = .work n) ∨ e = .ret) → Shape (tp.set 0 e) :=
    fun _ h => hS.set_zero h
  have hkeep : ∀ e₂ σ₂, Step (.work m) σ₁ e₂ σ₂ →
      Cfg.Crashed (tp.set 0 e₂, σ₂) = Cfg.Crashed (tp, σ₁) :=
    fun _ _ h => crashed_set_eq_worker hi h
  rw [fin_eq_false_of_work hi]
  cases σ₁
  · iapply NoStepIndex.fupd_mask_intro empty_subset
    iintro Hcl
    isplitr
    · ipureintro
      exact ⟨[], .work m, false, [], .idle m, rfl⟩
    iexists D, ∅
    iframe HG
    isplitr
    · iright
      ipureintro
      exact ⟨crashed_cfg_iff.mpr ⟨⟨m, hi⟩, rfl⟩, rfl⟩
    iintro %e₂ %σ₂ %hst
    cases hst with
    | idle =>
      imodintro
      isplitl [Hs]
      · rw [List.set_eq_of_getElem? hi, fin_eq_false_of_work hi]
        iframe Hs
        ipureintro
        exact hS
      iintro HG
      imodintro
      iapply Th.nodes_unchanged _ (hkeep _ _ (.idle m))
      imod Hcl with -
      imodintro
      imodintro
      iapply IH $$ %m %∅ HG %(.inl rfl) HF
  · cases m with
    | succ m =>
      iapply NoStepIndex.fupd_mask_intro empty_subset
      iintro Hcl
      isplitr
      · ipureintro
        exact ⟨[], .work m, true, [], .work m, rfl⟩
      icases worker_pay k D hB tp true (m + 1) $$ HF with ⟨HF, HP⟩
      iexists D, D
      iframe HG HP
      iintro %e₂ %σ₂ %hst
      cases hst with
      | work =>
        imodintro
        isplitl [Hs]
        · rw [fin_set_work hi]
          iframe Hs
          ipureintro
          exact hS' _ (.inl ⟨m, rfl⟩)
        iintro HG
        imodintro
        iapply Th.nodes_unchanged _ (hkeep _ _ (.work m))
        imod Hcl with -
        imodintro
        imodintro
        iapply IH $$ %m %D HG %hB HF
    | zero =>
      iinv HI with HC Hclose
      iunfold crashInv at HC
      icases HC with ⟨%b, %f, Hv, HC⟩
      ihave %hbf := ghostVarAt_agree $$ [$Hs $Hv]
      obtain ⟨rfl, rfl⟩ : true = b ∧ false = f := Prod.mk.inj hbf
      simp only [crashProto]
      icases HC with (HW | ⟨Ha0, Hk0, -⟩)
      · iunfold workerObligations at HW
        icases HW with ⟨Ha0, Hk0, HW⟩
        icases BigSepS.bigSepS_sep.1 $$ HW with ⟨HU, Hkk⟩
        imod Level.untilI_acc_assigned_set_ndot (G := G) (ps := fun _ => Code.pure True)
          (ps' := fun _ => Code.ofProp doneOrCrashed) (N₀ := oblN) (by solve_ndisj) $$ HU
          with ⟨Oa, Hcl⟩
        ihave Oa := BigSepS.bigSepS_mono_of_forall (fun _ => sep_elim_left) $$ Oa
        iapply NoStepIndex.fupd_mask_intro empty_subset
        iintro Hcl₀
        isplitr
        · ipureintro
          exact ⟨[], .ret, true, [], .finish, rfl⟩
        icases worker_pay k D hB tp true 0 $$ HF with ⟨-, HP⟩
        iexists D, D
        iframe HG HP
        iintro %e₂ %σ₂ %hst
        cases hst with
        | finish =>
          imod ghostVarAt_update_halves (true, true) $$ [$Hs $Hv] with ⟨Hs, Hv⟩
          imodintro
          isplitl [Hs]
          · rw [fin_set_ret hi]
            iframe Hs
            ipureintro
            exact hS' _ (.inr rfl)
          iintro HG
          imod Level.untilI_discharge_opened_forest_threads (G := G) (s := s)
            (ps' := fun _ => Code.ofProp doneOrCrashed) (Ps₁ := fun _ => iprop(True)) ∅ [0]
            (fun _ => {k}) kids hF.roots hF.2.1 hF.covered $$ [Hk0] [Oa Hkk] Hv
            with ⟨Hv, Hk0, HD⟩
          · iapply BigSepL.bigSepL_singleton.2
            iexact Hk0
          · iapply BigSepS.bigSepS_sep.2
            iframe Oa
            iapply BigSepS.bigSepS_sep.2
            iframe Hkk
            iapply OblIds.bigSepS_wand_intro fun _ _ => stVar_doneOrCrashed_fin (Qp.half 1) true
          icases BigSepL.bigSepL_singleton.1 $$ Hk0 with Hk0
          icases BigSepS.bigSepS_sep.1 $$ HD with ⟨-, HV⟩
          imod Th.terminate ∅ 0 $$ Ha0 Hk0 with #Hd
          imodintro
          iapply Th.nodes_unchanged _ (hkeep _ _ .finish)
          imod Hcl₀ with -
          imod Hcl $$ HV with -
          imod Hclose $$ [Hv] with -
          · iunfold crashInv
            iexists true, true
            iframe Hv
            simp only [crashProto]
            itrivial
          imodintro
          imodintro
          iapply glwp_value (v := ())
          iexact Hd
      · iapply NoStepIndex.fupd_mask_intro empty_subset
        iintro Hcl
        isplitr
        · ipureintro
          exact ⟨[], .ret, true, [], .finish, rfl⟩
        icases worker_pay k D hB tp true 0 $$ HF with ⟨-, HP⟩
        iexists D, D
        iframe HG HP
        iintro %e₂ %σ₂ %hst
        cases hst with
        | finish =>
          imod ghostVarAt_update_halves (true, true) $$ [$Hs $Hv] with ⟨Hs, Hv⟩
          imodintro
          isplitl [Hs]
          · rw [fin_set_ret hi]
            iframe Hs
            ipureintro
            exact hS' _ (.inr rfl)
          iintro HG
          imod Th.terminate ∅ 0 $$ Ha0 Hk0 with #Hd
          imodintro
          iapply Th.nodes_unchanged _ (hkeep _ _ .finish)
          imod Hcl with -
          imod Hclose $$ [Hv] with -
          · iunfold crashInv
            iexists true, true
            iframe Hv
            simp only [crashProto]
            itrivial
          imodintro
          imodintro
          iapply glwp_value (v := ())
          iexact Hd

end Worker

end Lantana.CrashWorker
