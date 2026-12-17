/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.Rules
public import Lantana.ToyMach.System.EraRegistry

/-! # ToyMach with units: a thread's promise

`eraPromise γr g j k t d` is what a thread holds of its promise, with a unit of the depth `d` at
the promise's layer as the reserve: `ToyMach.eraPromise` at `d.unit`.  `eraPromise_create` makes
one, `eraRegistry_start` starts an era's registry with one under each thread, and
`wpPower_on_era` is the power-on, each with depths in place of measures.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std
open NoStepIndex (Rank)
open scoped Lantana.Measure

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [ToyGS GF] {rh gh : lwp.Hyp Expr Val GF}

/-- What a thread of era `g` at thread id `j` holds of its promise `k` with tag `t` in the era's
registry `γr`, with a unit of the depth `d` as the reserve: `ToyMach.eraPromise` at `d.unit`. -/
abbrev eraPromise (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (t : Promise)
    (d : Depth) : IProp GF :=
  ToyMach.eraPromise γr g j k t d.unit

/-- A promise with tag `t` made under thread `j`, a member of the live registry with no
children: the obligation, not registered before, joins the thread's bill, with a unit of the
depth `d`. -/
theorem eraPromise_create {γr : CrashRegistry.Names} {tags : OblMap Promise} {g : Nat}
    {j : ThreadId} {E : CoPset} (t : Promise) (d : Depth) :
    CrashRegistry.live (eraSpec g) γr tags ⊢@{IProp GF}
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      |={E}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.live (eraSpec g) γr (insert tags k t) ∗ eraPromise γr g j k t d ∗
        billIs j {k} := by
  iintro Ho Hk Hb
  icases CrashRegistry.promise_create_true (E := E) t (eraOver g) Rank.le_rfl
    (guar_eraSpec_left g t _) $$ Ho Hk with ⟨Kp, Hcr⟩
  imod billIs_insert_new (E := E) ((eraSpec g).layer t) (.call d) $$ Hb Kp
    with ⟨%k, -, Hb, Kp, Kk, Oa, #W, -, HU⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · iapply guar_eraOver_goal
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb
  isplitr
  · ipureintro
    exact hk
  unfold eraPromise ToyMach.eraPromise
  iframe Hk Hown Hkk W
  isplitr [HU]
  · iexists _, _
    iexact U
  · iapply (Budget.unit_singleton k d).1
    iapply (Budget.paid_call d).1 $$ HU

/-- The start of an era's registry, in a model update: as `ToyMach.eraRegistry_start`, with a unit
of the depths `d₁`, `d₂`, `d₃` in the promises of the primary, the secondary and the device. -/
theorem eraRegistry_start (g : Nat) (γs : EraNames) (d₁ d₂ d₃ : Depth) {E : CoPset} :
    ([∗list] j ∈ [3 * g + 1, 3 * g + 2, 3 * g + 3], thActive j ∗ thKids j ∅) ⊢@{IProp GF}
      billIs (3 * g + 1) ∅ -∗ billIs (3 * g + 2) ∅ -∗ billIs (3 * g + 3) ∅ -∗ eraName g γs -∗
      outQuarter γs [] -∗
      |={E}=>m ∃ γr k₁ k₂ k₃, CrashRegistry.registry (eraSpec g) γr ∗
        CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] ∗
        eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ ∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ ∗
        eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ ∗
        billIs (3 * g + 1) {k₁} ∗ billIs (3 * g + 2) {k₂} ∗ billIs (3 * g + 3) {k₃} :=
  ToyMach.eraRegistry_start g γs d₁.unit d₂.unit d₃.unit

/-- The power thread at a power-on, with the era's registry: as `ToyMach.wpPower_on_era`, with a
unit of the depths `d₁`, `d₂`, `d₃` in the promises of the three forked threads. -/
theorem wpPower_on_era (i : ThreadId) (g : Nat) (d₁ d₂ d₃ : Depth) :
    powerVar g false ⊢@{IProp GF}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        |={∅}=> eventsVar (es ++ [.powerOn]) ∗
          ∀ γs γr k₁ k₂ k₃, eraName g γs -∗ eraMirror γs MState.reset -∗
            outQuarter γs [] -∗ powerVar g true -∗
            CrashRegistry.registry (eraSpec g) γr -∗
            CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
            eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
            eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
            eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ -∗
            |={∅,⊤}=>m (wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg ∗
              wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg ∗
              wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top ∗ wpPower i gh gh)) -∗
      wpPower i rh gh :=
  ToyMach.wpPower_on_era i g d₁.unit d₂.unit d₃.unit

end Lantana.ToyMach.Budgeted
