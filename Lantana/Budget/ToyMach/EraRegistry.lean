/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.Rules
public import Lantana.ToyMach.EraRegistry

/-! # ToyMach with units: a thread's promise

`eraPromise γr g j k t d` is what a thread holds of its promise, with a unit of the depth `d` at
the promise's layer in place of a reserve.  `eraPromise_create` makes one, `eraRegistry_start`
starts an era's registry with one under each thread, and `wpPower_on_era` is the power-on, each
with depths in place of measures.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure

variable {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] [EraLabels_gen PROP] {rh gh : lwp.Hyp_gen Expr Val PROP}

/-- What a thread of era `g` at thread id `j` holds of its promise `k` with tag `t` in the era's
registry `γr`: the registry's records of the promise, its layer, and a unit of the depth `d` at
that layer. -/
def eraPromise (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (t : Promise)
    (d : Depth) : PROP :=
  iprop(CrashRegistry.kids γr (.thread j) {k} ∗ CrashRegistry.own γr k t (.thread j) ∗
    CrashRegistry.kids γr (.obl k) ∅ ∗
    (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) ∗
    Wit.layer k ((eraSpec (PROP := PROP) g).layer t) ∗
    Budget.unit {k} ((eraSpec (PROP := PROP) g).layer t) d)

/-- The promise with a unit of the depth `d` is the promise whose reserve is that unit. -/
theorem eraPromise_iff (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId)
    (t : Promise) (d : Depth) :
    eraPromise (PROP := PROP) γr g j k t d ⊣⊢ ToyMach.eraPromise γr g j k t d.unit := by
  unfold eraPromise ToyMach.eraPromise
  exact sep_congr_right (sep_congr_right (sep_congr_right (sep_congr_right
    (sep_congr_right (Budget.unit_singleton k d)))))

/-- A promise with tag `t` made under thread `j`, a member of the live registry with no
children: the obligation, not registered before, joins the thread's bill, with a unit of the
depth `d`. -/
theorem eraPromise_create {γr : CrashRegistry.Names} {tags : OblMap Promise} {g : Nat}
    {j : ThreadId} {E : CoPset} (t : Promise) (d : Depth) :
    CrashRegistry.live (eraSpec g) γr tags ⊢@{PROP}
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      |={E}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.live (eraSpec g) γr (insert tags k t) ∗ eraPromise γr g j k t d ∗
        billIs j {k} := by
  iintro Ho Hk Hb
  haveI : ∀ k, Stored (Obl.content k (iprop(True) : PROP)
      (untilDischarged (Level.zero : Lv) k ((eraSpec (PROP := PROP) g).goal t)))
      (EraLabels_gen.label (PROP := PROP) g t k) := EraLabels_gen.stored g t
  icases CrashRegistry.promise_create_true_at (E := E) t (eraOver g)
    (c := EraLabels_gen.label (PROP := PROP) g t) (EraLabels_gen.label_mem g t)
    (guarAt_eraSpec_left g t _) $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new_paid (E := E) ((eraSpec g).layer t) (.call d) $$ Hb Kp
    with ⟨%k, -, Hb, Kp, Kk, Oa, #W, -, HU⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · iapply guarAt_eraOver_goal
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb
  isplitr
  · ipureintro
    exact hk
  unfold eraPromise
  iframe Hk Hown Hkk W
  isplitr [HU]
  · iexists _, _
    iexact U
  · iapply (Budget.paid_call d).1 $$ HU

/-- **The start of an era's registry**, in a model update: as `ToyMach.eraRegistry_start`, with a
unit of the depths `d₁`, `d₂`, `d₃` in the promises of the primary, the secondary and the
device; the content of the registry is stored under the label `ce γr`. -/
theorem eraRegistry_start (g : Nat) (γs : EraNames) (d₁ d₂ d₃ : Depth) {E : CoPset}
    {ce : CrashRegistry.Names → K}
    [∀ γr, Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) (ce γr)] :
    ([∗list] j ∈ [3 * g + 1, 3 * g + 2, 3 * g + 3], thActive j ∗ thKids j ∅) ⊢@{PROP}
      billIs (3 * g + 1) ∅ -∗ billIs (3 * g + 2) ∅ -∗ billIs (3 * g + 3) ∅ -∗ eraName g γs -∗
      outShare γs (1 : Qp).half.half [] -∗
      |={E}=>m ∃ γr k₁ k₂ k₃, CrashRegistry.registry (eraSpec g) γr ∗
        CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] ∗
        eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ ∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ ∗
        eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ ∗
        billIs (3 * g + 1) {k₁} ∗ billIs (3 * g + 2) {k₂} ∗ billIs (3 * g + 3) {k₃} := by
  iintro Hn Hb₁ Hb₂ Hb₃ Hna Ho
  imod ToyMach.eraRegistry_start (E := E) g γs d₁.unit d₂.unit d₃.unit $$ Hn Hb₁ Hb₂ Hb₃ Hna Ho
    with ⟨%γr, %k₁, %k₂, %k₃, R, Hm, Hp₁, Hp₂, Hp₃, Hb⟩
  imodintro
  iexists γr, k₁, k₂, k₃
  iframe R Hm Hb
  isplitl [Hp₁]
  · iapply (eraPromise_iff γr g _ k₁ _ d₁).2 $$ Hp₁
  isplitl [Hp₂]
  · iapply (eraPromise_iff γr g _ k₂ _ d₂).2 $$ Hp₂
  · iapply (eraPromise_iff γr g _ k₃ _ d₃).2 $$ Hp₃

/-- **The power thread at a power-on, with the era's registry**: as `ToyMach.wpPower_on_era`,
with a unit of the depths `d₁`, `d₂`, `d₃` in the promises of the three forked threads; the
content of the registry is stored under the label `ce γr`. -/
theorem wpPower_on_era (i : ThreadId) (g : Nat) (d₁ d₂ d₃ : Depth) {ce : CrashRegistry.Names → K}
    [∀ γr, Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) (ce γr)] :
    powerVar g false ⊢@{PROP}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        |={∅}=> eventsVar (es ++ [.powerOn]) ∗
          ∀ γs γr k₁ k₂ k₃, isEra g γs -∗ eraMirror γs MState.reset -∗
            outShare γs (1 : Qp).half.half [] -∗ powerVar g true -∗
            CrashRegistry.registry (eraSpec g) γr -∗
            CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
            eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
            eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
            eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ -∗
            |={∅,⊤}=>m (wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg ∗
              wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg ∗
              wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top ∗ wpPower i gh gh)) -∗
      wpPower i rh gh := by
  iintro Hp H
  iapply ToyMach.wpPower_on_era i g d₁.unit d₂.unit d₃.unit $$ Hp
  iintro %es %hes He
  imod H $$ %es %hes He with H
  imodintro
  imod H with ⟨He, H⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ Hera Hμ Ho Hp R Hm Hp₁ Hp₂ Hp₃
  iapply H $$ Hera Hμ Ho Hp R Hm [Hp₁] [Hp₂] [Hp₃]
  · iapply (eraPromise_iff γr g _ k₁ _ d₁).2 $$ Hp₁
  · iapply (eraPromise_iff γr g _ k₂ _ d₂).2 $$ Hp₂
  · iapply (eraPromise_iff γr g _ k₃ _ d₃).2 $$ Hp₃

end Lantana.ToyMach.Budgeted
