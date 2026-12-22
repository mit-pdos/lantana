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
`wpPower_on_era` is the power-on, each with depths in place of measures, at a signature `S` and a
knowledge `G`.
See `docs/budget.md`, §10.

## Main statements
`eraPromise`, `eraPromise_create`, `eraRegistry_start`, `wpPower_on_era` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open scoped Lantana.Measure

variable {S : Sig} {G : S.Know}

section Promise
variable [GhostMapIn Parent OblIds ParentMap S.Base]
  [GhostMapIn OblId (Promise × Parent) OblMap S.Base]

/-- What a thread of era `g` at thread id `j` holds of its promise `k` with tag `t` in the era's
registry `γr`, with a unit of the depth `d` as the reserve: `ToyMach.eraPromise` at `d.unit`. -/
abbrev eraPromise (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (t : Promise)
    (d : Depth) : S.iProp :=
  ToyMach.eraPromise γr g j k t d.unit

end Promise

section Start
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]

/-- A promise with tag `t` made under thread `j`, a member of the live registry with no
children: the obligation, not registered before, joins the thread's bill, with a unit of the
depth `d`. -/
theorem eraPromise_create {γr : CrashRegistry.Names} {tags : OblMap Promise} {g : Nat}
    {j : ThreadId} {E : NSet Name} (t : Promise) (d : Depth) :
    CrashRegistry.live (eraSpec S g) γr tags ⊢
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      S.mupdAt G E E iprop(∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.live (eraSpec S g) γr (insert tags k t) ∗ eraPromise γr g j k t d ∗
        billIs j {k}) := by
  iintro Ho Hk Hb
  icases CrashRegistry.promise_create_true (G := G) (E := E) t (guar_eraSpec_left g t _)
    $$ Ho Hk with ⟨Kp, Hcr⟩
  imod billIs_insert_new (β := S.bound) (d := S.level.dec G) (E := E) ((eraSpec S g).layer t)
    (.call d) $$ Hb Kp with ⟨%k, -, Hb, Kp, Kk, Oa, #W, -, HU⟩
  imod Hcr $$ %k Kp Kk Oa W with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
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
  · iexists _
    iexact U
  · iapply (Budget.unit_singleton k d).1
    iapply (Budget.paid_call d).1 $$ HU

/-- The start of an era's registry, in a model update: as `ToyMach.eraRegistry_start`, with a unit
of the depths `d₁`, `d₂`, `d₃` in the promises of the primary, the secondary and the device. -/
theorem eraRegistry_start (g : Nat) (γs : EraNames) (d₁ d₂ d₃ : Depth) {E : NSet Name} :
    ([∗list] j ∈ [3 * g + 1, 3 * g + 2, 3 * g + 3], thActive j ∗ thKids j ∅) ⊢@{S.iProp}
      billIs (3 * g + 1) ∅ -∗ billIs (3 * g + 2) ∅ -∗ billIs (3 * g + 3) ∅ -∗ eraName g γs -∗
      outQuarter γs [] -∗
      S.mupdAt G E E iprop(∃ γr k₁ k₂ k₃, CrashRegistry.registry (eraSpec S g) γr ∗
        CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] ∗
        eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ ∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ ∗
        eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ ∗
        billIs (3 * g + 1) {k₁} ∗ billIs (3 * g + 2) {k₂} ∗ billIs (3 * g + 3) {k₃}) :=
  ToyMach.eraRegistry_start (G := G) g γs d₁.unit d₂.unit d₃.unit

/-- The power thread at a power-on, with the era's registry: as `ToyMach.wpPower_on_era`, with a
unit of the depths `d₁`, `d₂`, `d₃` in the promises of the three forked threads. -/
theorem wpPower_on_era {rh gh : LConf S.Base S.GF Expr Val → S.iProp} (i : ThreadId) (g : Nat)
    (d₁ d₂ d₃ : Depth) :
    powerVar g false ⊢@{S.iProp}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es -∗ S.fupdAt G ⊤ ∅ (S.fupdAt G ∅ ∅
        iprop(eventsVar (es ++ [.powerOn]) ∗
          ∀ γs γr k₁ k₂ k₃, eraName g γs -∗ eraMirror γs MState.reset -∗
            outQuarter γs [] -∗ powerVar g true -∗
            CrashRegistry.registry (eraSpec S g) γr -∗
            CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
            eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
            eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
            eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ -∗
            S.mupdAt G ∅ ⊤
              iprop(S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg ∗
                S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg ∗
                S.wpDevAt G γs g (3 * g + 3) (fun _ => 0) {k₃} .top ∗
                S.wpPower G i gh gh)))) -∗
      S.wpPower G i rh gh :=
  ToyMach.wpPower_on_era i g d₁.unit d₂.unit d₃.unit

end Start

end Lantana.ToyMach.Budgeted
