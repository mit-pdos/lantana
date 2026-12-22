/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.Harts
public import Lantana.ToyMach.System.Device
public import Lantana.ToyMach.System.World

/-! # ToyMach: the power thread and the start

The power thread alternates the power-on and the cut of the eras' crash registries; at the
power-on it runs the two harts and the device with their promises. It is proved from
specifications of the three threads at the reserves of their promises (`PrimarySpec`,
`SecondarySpec`, `DeviceSpec`; `power_spec_of_threads`), so that proofs of the threads at other
reserves give it as well. The start (`toy_start`) is the premise of `toy_adequacy` for the global
formula's reading, always (`toyStart G (□ₜ toySpec)`). Every statement is at a signature `S` and
a knowledge `G`.
See `docs/toymach.md`, §4.2.

## Main statements
`PrimarySpec`, `SecondarySpec`, `DeviceSpec`, `power_spec_of_threads`, `power_spec`,
`toy_start_of_power`, `toy_start` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S : Sig} {G : S.Know} {rh gh : LConf S.Base S.GF Expr Val → S.iProp}
  [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]

/-! ## The power thread -/

variable (G) in
/-- The specification of the primary of each era at the reserve `μ` of its promise, as
`primary_spec` states it at `primaryReserve`. -/
def PrimarySpec (μ : Measure) : Prop :=
  ∀ g γs γ γr k, CrashRegistry.registry (eraSpec S g) γr ⊢
    storeInv g γs γr k -∗ sendInv g γs γ -∗ sentVar γ [] -∗ storesQuarter γs [0] -∗
    primaryPromise γr g k μ -∗ S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg

variable (G) in
/-- The specification of the secondary of each era at the reserve `μ` of its promise, as
`secondary_spec` states it at `secondaryReserve`. -/
def SecondarySpec (μ : Measure) : Prop :=
  ∀ g γs γr k₁ k₂, CrashRegistry.registry (eraSpec S g) γr ⊢
    storeInv g γs γr k₁ -∗ resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts μ -∗
    S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg

variable (G) in
/-- The specification of the device of each era at the reserve `μ` of its promise, as
`dev_spec_era` states it at `deviceReserve`. -/
def DeviceSpec (μ : Measure) : Prop :=
  ∀ g γs γ γr k, CrashRegistry.registry (eraSpec S g) γr ⊢
    sendInv g γs γ -∗ toyAlways -∗ eraPromise γr g (3 * g + 3) k (.devPops 0) μ -∗
    S.wpDevAt G γs g (3 * g + 3) (fun _ => 0) {k} .top

/-- The power thread, from specifications of the harts and the device at the reserves of their
promises: at the power-on it allocates the era's invariants and gives the three threads their
weakest preconditions with their promises; by coinduction over the eras. -/
theorem power_spec_of_threads (μ₁ μ₂ μ₃ : Measure) (hprim : PrimarySpec G μ₁)
    (hsec : SecondarySpec G μ₂) (hdev : DeviceSpec G μ₃) (i : ThreadId) (g : Nat) :
    toyAlways ⊢ powerVar g false -∗ S.wpPower G i rh gh := by
  unfold PrimarySpec at hprim
  unfold SecondarySpec at hsec
  unfold DeviceSpec at hdev
  iintro #Ht Hp
  iunfold toyAlways at Ht
  iapply (wpPower_coind (rh := rh) (gh := gh) (i := i) (I := fun g => powerVar g false)) $$ []
    %g Hp
  iintro !> %gh' %hg #IH %g Hp
  iapply wpPower_on_era i g μ₁ μ₂ μ₃ $$ Hp
  iintro %es %heras He
  iinv Ht with HT Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HT with ⟨%es', %g', He', Ho⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨%h, He, He'⟩
  subst h
  ihave %ho : ⌜EraBytes es g none⌝ $$ [Ho]
  · icases Ho with (%ho₁ | ⟨%bs, %γs', %γr', %ho₁, -⟩)
    · obtain ⟨hg, -⟩ := ho₁.of_eras_false heras
      ipureintro
      rw [← hg]
      exact ho₁
    · cases (ho₁.of_eras_false heras).2
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera Hμ Hb Hp #R Hmem Hp₁ Hp₂ Hp₃
  rw [eraMirror_reset]
  icases Hμ with ⟨Hl, Hv, Hq⟩
  imod sentVar_alloc with ⟨%γ, Hsent, Hsent'⟩
  imod Code.handle_alloc (sendContent γs γ) G ↑(sendN.@g) $$ [Hq Hb Hsent] with #Hs
  · iapply sendContent_join $$ Hq Hb Hsent
    ipureintro
    exact ⟨rfl, List.nil_prefix⟩
  ihave #Hs : sendInv g γs γ $$ [Hs]
  · iunfold sendInv
    iexact Hs
  imod Level.alwaysIAs_alloc (G := G) (E := ∅) (T := resvSpec g) 0 (resvN.@g)
    (resvContent g γs) $$ [] [Hv] with #Hr
  · iapply guar_resvContent
  · iapply resvContent_join (G := G) $$ Hera Hv
    ipureintro
    exact fun h => nomatch h
  ihave #Hr : resvAlways g γs $$ [Hr]
  · iunfold resvAlways
    iexact Hr
  imod storeInv_alloc g γs γr k₁ μ₁ (E := ∅) $$ Hl Hp₁ with ⟨#HI, Hq, Hpp⟩
  imod Hclose
  have hon := toyContent_on (S := S) (G := G) (γs := γs) (γr := γr) (.powerOn ho)
  dsimp only [Code.ofHasCode] at hon
  imod Hclose₁ $$ [He'] with -
  · iapply hon $$ He' Hr R
  imodintro
  isplitl [Hsent' Hq Hpp]
  · iapply hprim $$ R HI Hs Hsent' Hq Hpp
  isplitl [Hp₂]
  · iapply hsec $$ R HI Hr Hp₂
  isplitl [Hp₃]
  · iapply hdev g γs γ γr k₃ $$ R Hs [] Hp₃
    iunfold toyAlways
    iexact Ht
  iapply wpPower_cut_era i g γr (⊤ \ ↑eventsN) (eraRegN_subset_diff_eventsN g) $$ R Hmem Hp
  iintro %es₁ %heras₁ He₁
  iinv Ht with HT Hclose₁
  imodintro
  icases HT with ⟨%es₂, %g₂, He₂, Ho₂⟩
  imod eventsVar_update _ _ (es₁ ++ [.powerOff]) $$ He₁ He₂ with ⟨%h, He₁, He₂⟩
  subst h
  ihave %⟨bs, ho₂⟩ : ⌜∃ bs, EraBytes es₁ g (some bs)⌝ $$ [Ho₂]
  · icases Ho₂ with (%ho₁ | ⟨%bs, %γs', %γr', %ho₁, -⟩)
    · cases (ho₁.of_eras_true heras₁).2
    · obtain ⟨hg, -⟩ := ho₁.of_eras_true heras₁
      ipureintro
      rw [← hg]
      exact ⟨bs, ho₁⟩
  have hoff := toyContent_off (S := S) (G := G) (.powerOff ho₂)
  dsimp only [Code.ofHasCode] at hoff
  imod Hclose₁ $$ [He₂] with -
  · iapply hoff $$ He₂
  imodintro
  iframe He₁
  iintro Hp -
  iapply IH $$ %(g + 1) Hp

/-- The power thread, with `primary_spec`, `secondary_spec` and `dev_spec_era`. -/
theorem power_spec (i : ThreadId) (g : Nat) :
    toyAlways ⊢ powerVar g false -∗ S.wpPower G i rh gh :=
  power_spec_of_threads primaryReserve secondaryReserve deviceReserve primary_spec secondary_spec
    dev_spec_era i g

/-! ## The start -/

omit [Component (GenMap (GhostVarR (List Nat))) S.Base] in
/-- The start from a specification of the power thread: the global formula is allocated from the
events, none yet, and the power thread runs from its half of the power mirror. -/
theorem toy_start_of_power (hpow : toyAlways ⊢ powerVar 0 false -∗ S.wpPower G 0) :
    ⊢ powerVar 0 false -∗ eventsVar [] -∗ toyStart G (□ₜ toySpec) := by
  have hc := guar_toyContent (S := S) (G := G)
  dsimp only [Code.ofHasCode] at hc
  have hoff := toyContent_off (S := S) (G := G) .nil
  dsimp only [Code.ofHasCode] at hoff
  have hG : ⊢ S.guarAt G 3 toyAlways (□ₜ toySpec) := by
    unfold toyAlways
    exact Level.guar_alwaysIAs (Ordinal.ofNat_lt_ofNat_iff.2 (by decide))
  iintro Hp He
  iunfold toyStart
  imod Level.alwaysIAs_alloc (G := G) (E := ⊤) (T := toySpec) 2 eventsN toyContent
    $$ [] [He] with #Ht
  · iapply hc
  · iapply hoff $$ He
  imodintro
  iexists 3, toyAlways
  isplitr
  · iapply hG
  isplitr
  · iunfold toyAlways
    iexact Ht
  iintro #Ht'
  imodintro
  iapply hpow $$ Ht' Hp

/-- The start, with the power thread of `power_spec`. -/
theorem toy_start : ⊢ powerVar 0 false -∗ eventsVar [] -∗ toyStart G (□ₜ toySpec) :=
  toy_start_of_power (power_spec 0 0)

end Lantana.ToyMach
