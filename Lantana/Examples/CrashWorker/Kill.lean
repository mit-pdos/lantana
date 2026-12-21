/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashWorker.Step
public import Lantana.ProofMode.Temporal

/-! # A language whose threads crash: the shared invariant and the killer

The worker's forest of obligations (`HangsBelow`), the shared invariant `crashInv` at a level,
whose finallies hold `doneOrCrashed`, and `killer_spec`: the killer's step that crashes the
worker discharges the whole forest inside the physical round and hands the worker's node in.
See `docs/adequacy.md`, §6.

## Main statements
`HangsBelow`, `workerObligations`, `crashProto`, `crashInv`, `crashHandle`, `crashHandle_alloc`,
`ret_done`, `killer_spec` -/

@[expose] public noncomputable section

/-! ## The code of a big separating conjunction over a set -/

namespace NoStepIndex.Formula.HasCode

/-- A big separating conjunction over a finite set has the code of the big separating
conjunction over the list of its elements. -/
noncomputable instance bigSepS {S A : Signature.{3}} {B : Type 2} [Iris.UCMRA B]
    {GF : Type 3 → Type 3} [∀ X, Iris.UCMRA (GF X)] {r : Ordinals.Ordinal.{2}}
    {L : Level S A B GF r} {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]
    {α : Type _} {X : Type _} [Iris.Std.FiniteSet X α] {P : α → Lantana.iProp B GF}
    [∀ x, HasCode L (P x)] (s : X) : HasCode L iprop([∗set] x ∈ s, P x) :=
  ⟨Code.bigSepL (fun x => Code.ofHasCode (P x)) (Iris.Std.toList s), rfl⟩

end NoStepIndex.Formula.HasCode

namespace Lantana.CrashWorker

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (Reducible)
open Ordinals (Ordinal)

/-! ## Namespaces -/

/-- The namespace of the example. -/
abbrev crashN : Namespace := nroot.@"crash"

/-- The namespace of the shared invariant. -/
abbrev invN : Namespace := crashN.@"inv"

/-- The namespace of the finallies: the finally on `j` is in `oblN.@j`. -/
abbrev oblN : Namespace := crashN.@"obl"

/-! ## The forest of the worker -/

/-- The obligations `T`, with their children `kids`, hang below the children `c` of a parent. -/
def HangsBelow (c T : OblIds) (kids : OblId → OblIds) : Prop :=
  c ⊆ T ∧ (∀ j, j ∈ T → kids j ⊆ T) ∧ ∀ x, x ∈ T → x ∈ c ∨ ∃ j, j ∈ T ∧ x ∈ kids j

theorem HangsBelow.insert {k : OblId} {c T : OblIds} {kids : OblId → OblIds}
    (h : HangsBelow c T kids) (hk : k ∉ T) :
    HangsBelow {k} ({k} ∪ T) (fun j => if j = k then c else kids j) := by
  obtain ⟨hc, hcl, hcov⟩ := h
  have hin : ∀ {x}, x ∈ T → x ∈ ({k} ∪ T : OblIds) := fun hx => mem_union.2 (.inr hx)
  refine ⟨fun x hx => mem_union.2 (.inl hx), fun j hj x hx => ?_, fun x hx => ?_⟩
  · by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte] at hx
      exact hin (hc x hx)
    · simp only [hjk, ↓reduceIte] at hx
      rcases mem_union.1 hj with hj | hj
      · exact (hjk (mem_singleton.1 hj)).elim
      · exact hin (hcl j hj x hx)
  · rcases mem_union.1 hx with hx | hx
    · exact .inl hx
    · refine .inr ?_
      rcases hcov x hx with hxc | ⟨j, hj, hxj⟩
      · exact ⟨k, mem_union.2 (.inl (mem_singleton.2 rfl)), by simpa using hxc⟩
      · have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact ⟨j, hin hj, by simpa [hjk] using hxj⟩

theorem HangsBelow.roots {k : OblId} {T : OblIds} {kids : OblId → OblIds}
    (h : HangsBelow {k} T kids) :
    ∀ j, j ∈ ([0] : List ThreadId) → ({k} : OblIds) ⊆ T :=
  fun _ _ => h.1

theorem HangsBelow.covered {k : OblId} {T : OblIds} {kids : OblId → OblIds}
    (h : HangsBelow {k} T kids) :
    ∀ x, x ∈ T → (∃ j, j ∈ ([0] : List ThreadId) ∧ x ∈ ({k} : OblIds)) ∨
      ∃ j, j ∈ T ∧ x ∈ kids j :=
  fun x hx => (h.2.2 x hx).imp_left fun hxk => ⟨_, List.mem_singleton_self _, hxk⟩

/-! ## The shared invariant -/

section Inv
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} (L : Level S A B GF r)
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [StVarIn B] (s : Ordinal.{0})

/-- The worker's obligations while it runs: its node holding `k`, and for each obligation of `T`
its finally of `doneOrCrashed` at the level `s` and its children. -/
def workerObligations (k : OblId) (T : OblIds) (kids : OblId → OblIds) : iProp B GF :=
  iprop(thActive 0 ∗ thKids 0 {k} ∗
    [∗set] j ∈ T, L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed) ∗ oblKids j (kids j))

/-- The worker's obligations have a code: their parts live in the base, beside finallies. -/
instance workerObligations_hasCode (k : OblId) (T : OblIds) (kids : OblId → OblIds) :
    HasCode L (workerObligations L s k T kids) := by
  unfold workerObligations; infer_instance

/-- The protocol, by the state `b` and "the worker has finished" `f`. -/
def crashProto (k : OblId) (T : OblIds) (kids : OblId → OblIds) : Bool → Bool → iProp B GF
  | _, true => iprop(True)
  | false, false => iprop([∗set] j ∈ T, Obl.discharged j)
  | true, false => iprop(workerObligations L s k T kids ∨
      (thActive 0 ∗ thKids 0 ∅ ∗ [∗set] j ∈ T, Obl.discharged j))

/-- Each case of the protocol has a code. -/
instance crashProto_hasCode (k : OblId) (T : OblIds) (kids : OblId → OblIds) (b f : Bool) :
    HasCode L (crashProto L s k T kids b f) := by
  cases b <;> cases f <;> unfold crashProto <;> infer_instance

/-- The shared invariant: half of the ghost variable of the state, and the protocol. -/
def crashInv (k : OblId) (T : OblIds) (kids : OblId → OblIds) : iProp B GF :=
  iprop(∃ b f : Bool, stVar (Qp.half 1) b f ∗ crashProto L s k T kids b f)

/-- The shared invariant has a code, the content of its handle. -/
instance crashInv_hasCode (k : OblId) (T : OblIds) (kids : OblId → OblIds) :
    HasCode L (crashInv L s k T kids) := by
  unfold crashInv; infer_instance

/-- The handle of the shared invariant, in the namespace `invN`. -/
abbrev crashHandle (k : OblId) (T : OblIds) (kids : OblId → OblIds) : iProp B GF :=
  (Code.ofHasCode (L := L) (crashInv L s k T kids)).handle ↑invN

/-- Allocating the shared invariant from its content. -/
theorem crashHandle_alloc (G : L.Know) (E : NSet Name) (k : OblId) (T : OblIds)
    (kids : OblId → OblIds) : crashInv L s k T kids ⊢ L.fupdAt G E E (crashHandle L s k T kids) :=
  Code.handle_alloc (Code.ofHasCode (crashInv L s k T kids)) G ↑invN

end Inv

section DoneOrCrashed
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [StVarIn B]

theorem stVar_doneOrCrashed (q : Qp) (f : Bool) :
    stVar q false f ⊢@{iProp B GF} doneOrCrashed := by
  unfold doneOrCrashed
  iintro H
  iexists q, false, f
  iframe H
  ipureintro
  exact .inl rfl

theorem stVar_doneOrCrashed_fin (q : Qp) (b : Bool) :
    stVar q b true ⊢@{iProp B GF} doneOrCrashed := by
  unfold doneOrCrashed
  iintro H
  iexists q, b, true
  iframe H
  ipureintro
  exact .inr rfl

end DoneOrCrashed

/-! ## The killer -/

section Steps
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ModelIn Empty B]

theorem variant_half (j : OblId) (R : iProp B GF) :
    Obl.assigned j (Qp.half 1) ⊢ Obl.variant j iprop(True) R := by
  iintro Oa
  iapply (Obl.variant_unfold j _ _).2
  ileft
  iframe Oa

theorem bill_empty (i : ThreadId) (tp : ThreadPool Exp) (σ : St) :
    ⊢@{iProp B GF} Obl.fuels ∅ 1 ∗ ⌜(∅ : OblIds) = ∅⌝ ∨
      ⌜Cfg.Crashed (tp, σ) i ∧ (∅ : OblIds) = ∅⌝ := by
  ileft
  isplitl
  · iapply Obl.fuels_empty
  · ipureintro
    rfl

variable {U : Type 3 → Type 3} [InvIn GF U] [TraceIn Exp St Empty B] [StVarIn B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Unit} {r g : LConf B GF Exp Unit → iProp B GF}

/-- A thread without children at the value ends: it trades its running handle for its end. -/
theorem ret_done (E : NSet Name) (i : ThreadId) :
    thActive i ⊢ thKids i ∅ -∗ mupd β d E E (glwp β d J r g i E Exp.ret fun _ => Th.done i) := by
  iintro Ha Hk
  imod Th.terminate (β := β) (d := d) E i $$ Ha Hk with Hd
  iapply mupd_intro
  iapply glwp_value (v := ())
  iexact Hd

end Steps

section Killer
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [StVarIn B] {s : Ordinal.{0}} {G : L.Know}
  {J : LCallSpec B GF Exp Unit} {rh gh : LConf B GF Exp Unit → iProp B GF}

/-- The killer kills or gives up, from any state of the protocol. -/
theorem killer_spec (k : OblId) (T : OblIds) (kids : OblId → OblIds) (hF : HangsBelow {k} T kids) :
    crashHandle L s k T kids ⊢ thActive 1 -∗ thKids 1 ∅ -∗ thCarriers 1 ∅ -∗
      glwp L.bound (L.dec G) J rh gh 1 ⊤ Exp.kill fun _ => Th.done 1 := by
  iintro #HI Ha1 Hk1 HG
  iapply glwp_step (rfl : toVal Exp.kill = none)
  simp only [stateInterp_eq]
  iintro %σ₁ %es %tp %hi ⟨%hS, Hs⟩
  iinv HI with HC Hclose
  iunfold crashInv at HC
  icases HC with ⟨%b, %f, Hv, HC⟩
  ihave %hbf := ghostVarAt_agree $$ [$Hs $Hv]
  obtain ⟨hb, hf⟩ : σ₁ = b ∧ fin tp = f := Prod.mk.inj hbf
  subst hb
  have hred : Reducible (Exp.kill, σ₁) :=
    ⟨[], .ret, σ₁, [], .giveUp σ₁, rfl⟩
  have hfin : fin (tp.set 1 .ret) = fin tp := fin_set_ne (by decide) _
  have hS' : Shape (tp.set 1 .ret) := hS.set_ne (by decide) fun _ h => Exp.noConfusion h
  have hkeep : ∀ σ, Cfg.Crashed (tp.set 1 .ret, σ) = Cfg.Crashed (tp, σ) := fun _ =>
    crashed_set_eq hi (fun _ h => Exp.noConfusion h) (fun _ h => Exp.noConfusion h)
  have hφ : ∀ j, ¬Cfg.Crashed (tp, true) j ∧ Cfg.Crashed (tp.set 1 .ret, false) j → j = 0 :=
    fun j ⟨_, h⟩ => by
      obtain ⟨⟨n, hn⟩, -⟩ := crashed_cfg_iff.mp h
      exact hS'.1 j n hn
  rw [hf] at hfin
  rw [hf]
  cases f <;> cases σ₁
  · iapply NoStepIndex.fupd_mask_intro empty_subset
    iintro Hcl
    isplitr
    · ipureintro
      exact hred
    iexists ∅, ∅
    iframe HG
    isplitr
    · iapply bill_empty
    iintro %e₂ %σ₂ %hst
    obtain ⟨rfl, rfl⟩ : e₂ = .ret ∧ σ₂ = false := by
      cases hst <;> exact ⟨rfl, rfl⟩
    imodintro
    isplitl [Hs]
    · rw [hfin]
      iframe Hs
      ipureintro
      exact hS'
    iintro HG
    imodintro
    iapply Th.nodes_unchanged _ (hkeep false)
    imod Hcl with -
    imod Hclose $$ [Hv HC] with -
    · iunfold crashInv
      iexists false, false
      iframe Hv HC
    iapply ret_done ⊤ 1 $$ Ha1 Hk1
  · simp only [crashProto]
    icases HC with (HW | ⟨Ha0, Hk0, #HD⟩)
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
        exact hred
      iexists ∅, ∅
      iframe HG
      isplitr
      · iapply bill_empty
      iintro %e₂ %σ₂ %hst
      cases hst with
      | kill =>
        imod ghostVarAt_update_halves (false, false) $$ [$Hs $Hv] with ⟨Hs, Hv⟩
        imodintro
        isplitl [Hs]
        · rw [hfin]
          iframe Hs
          ipureintro
          exact hS'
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
          iapply OblIds.bigSepS_wand_intro fun _ _ => stVar_doneOrCrashed (Qp.half 1) false
        icases BigSepL.bigSepL_singleton.1 $$ Hk0 with Hk0
        icases BigSepS.bigSepS_sep.1 $$ HD with ⟨#HD, HV⟩
        imodintro
        isplitl [Ha0 Hk0]
        · iapply Th.nodes_single _ fun j _ => hφ j
          iframe Ha0 Hk0
        iintro -
        imod Hcl₀ with -
        imod Hcl $$ HV with -
        imod Hclose $$ [Hv] with -
        · iunfold crashInv
          iexists false, false
          iframe Hv
          simp only [crashProto]
          iexact HD
        iapply ret_done ⊤ 1 $$ Ha1 Hk1
      | giveUp =>
        imodintro
        isplitl [Hs]
        · rw [hfin]
          iframe Hs
          ipureintro
          exact hS'
        iintro HG
        imodintro
        iapply Th.nodes_unchanged _ (hkeep true)
        icases BigSepS.bigSepS_sep.1 $$ [Oa] with ⟨Oa, Ob⟩
        · iapply BigSepS.bigSepS_mono_of_forall (fun j => (Obl.assigned_halves j).1) $$ Oa
        imod Hcl₀ with -
        imod Hcl $$ [Oa] with HU
        · iapply BigSepS.bigSepS_mono_of_forall (fun j => variant_half j _) $$ Oa
        ihave HU := BigSepS.bigSepS_wand $$ Ob HU
        imod Hclose $$ [Hv Ha0 Hk0 HU Hkk] with -
        · iunfold crashInv
          iexists true, false
          iframe Hv
          simp only [crashProto]
          ileft
          iunfold workerObligations
          iframe Ha0 Hk0
          iapply BigSepS.bigSepS_sep.2
          iframe HU Hkk
        iapply ret_done ⊤ 1 $$ Ha1 Hk1
    · iapply NoStepIndex.fupd_mask_intro empty_subset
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
      | kill =>
        imod ghostVarAt_update_halves (false, false) $$ [$Hs $Hv] with ⟨Hs, Hv⟩
        imodintro
        isplitl [Hs]
        · rw [hfin]
          iframe Hs
          ipureintro
          exact hS'
        iintro HG
        imodintro
        isplitl [Ha0 Hk0]
        · iapply Th.nodes_single _ fun j _ => hφ j
          iframe Ha0 Hk0
        iintro -
        imod Hcl with -
        imod Hclose $$ [Hv] with -
        · iunfold crashInv
          iexists false, false
          iframe Hv
          simp only [crashProto]
          iexact HD
        iapply ret_done ⊤ 1 $$ Ha1 Hk1
      | giveUp =>
        imodintro
        isplitl [Hs]
        · rw [hfin]
          iframe Hs
          ipureintro
          exact hS'
        iintro HG
        imodintro
        iapply Th.nodes_unchanged _ (hkeep true)
        imod Hcl with -
        imod Hclose $$ [Hv Ha0 Hk0] with -
        · iunfold crashInv
          iexists true, false
          iframe Hv
          simp only [crashProto]
          iright
          iframe Ha0 Hk0 HD
        iapply ret_done ⊤ 1 $$ Ha1 Hk1
  all_goals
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
    have he₂ : e₂ = .ret := by cases hst <;> rfl
    subst he₂
    imod ghostVarAt_update_halves (σ₂, true) $$ [$Hs $Hv] with ⟨Hs, Hv⟩
    imodintro
    isplitl [Hs]
    · rw [hfin]
      iframe Hs
      ipureintro
      exact hS'
    iintro HG
    imodintro
    iapply Th.nodes_unchanged _ (Cfg.crashed_eq_of_iff fun j =>
      ⟨fun h => (not_crashed_of_fin hS' hfin _ j h).elim,
        fun h => (not_crashed_of_fin hS hf _ j h).elim⟩)
    imod Hcl with -
    imod Hclose $$ [Hv] with -
    · iunfold crashInv
      iexists σ₂, true
      iframe Hv
      cases σ₂ <;> simp only [crashProto] <;> itrivial
    iapply ret_done ⊤ 1 $$ Ha1 Hk1

end Killer

end Lantana.CrashWorker
