/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.EraCut
public import Lantana.ToyMach.System.Wait

/-! # ToyMach: the device with its standing promise

The device owes one promise at all times of its era, `devPops m`: the era emits more than the
`m` bytes it had emitted when the promise was made, or its queue is empty. Each round of its
loop reaches the pop arm on a fairness witness of `arm i`, paid from the promise's reserve, and
at the pop discharges the promise and makes the next one. The loop is proved for any round
(`dev_loop_of_round`), which the proofs with units instantiate as well.
See `docs/toymach.md`, §9.

## Main statements
`eventsN_subset_diff_sendN_regN`, `deviceReserve`, `dev_top_wit`, `dev_round`,
`dev_loop_of_round`, `dev_loop`, `dev_spec_era` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.Measure Lantana.TrProp

variable {S : Sig} {G : S.Know}

/-! ## Namespaces -/

/-- The global invariant on the events is apart from an era's invariant on what was sent and from
its registry. -/
theorem eventsN_subset_diff_sendN_regN (g : Nat) :
    (↑eventsN : NSet Name) ⊆ (⊤ \ ↑(sendN.@g)) \ ↑(eraSpec S g).regN := by
  change (↑eventsN : NSet Name) ⊆ (⊤ \ ↑(sendN.@g)) \ ↑((eraRegN.@g).@"reg")
  solve_ndisj

/-! ## A round -/

section Round

variable {rh gh : LConf S.Base S.GF Expr Val → S.iProp} {γs : EraNames} {g : Nat}
  {i : ThreadId} {c : Idx → Nat}

/-- The reserve of the device's promise for one round: a large unit, which pays the first
attempt of the loop head and then the pop, and the fuel of the witness's package, a large unit
for each credit. -/
def deviceReserve : Measure := ℵ + ℵ * ▽

/-- The fuel of the device's reserve: a large unit and the fuel of the witness's package. -/
theorem fuel_deviceReserve (k : OblId) (ℓ : Layer) :
    (Obl.fuel k ℓ deviceReserve : S.iProp) ⊢ Obl.fuel k ℓ ℵ ∗ Obl.fuel k ℓ (ℵ * ▽) :=
  (Obl.fuel_add k ℓ ℵ (ℵ * ▽)).1

/-- The device at its loop head, on a fairness witness of `arm i` whose package carries a large
unit, reaches its pop arm with the large unit that paid the attempt back. -/
theorem dev_top_wit {kw : FairWitId} {e : Nat} {k : OblId} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      (∀ c', Obl.fuels {k} ℵ -∗ S.wpDevAt G γs g i c' {k} .pop gh gh) ⊢
        Fair.wit kw (.arm i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (0, ℵ)) -∗ Obl.fuels {k} ℵ -∗
        S.wpDevAt G γs g i c {k} .top rh gh := by
  induction α using WellFounded.induction Ordinal.lt_wf generalizing rh with
  | h α IH =>
    intro c he
    iintro Hd #Hw Hfu Hf
    iapply wpDevAt_top_wit_acc he $$ Hw Hf
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplit
    · iintro Hf
      imod Hclose
      imodintro
      iapply Hd $$ Hf
    · iintro Hcr
      imod Hclose
      imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      ihave Hf := Obl.fuels_singleton_of_package k 0 ℵ $$ HP
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu Hf

/-- One round of the device from the fuel of its promise: it allocates a fairness witness of
`arm i` and reaches its pop arm with a large unit. -/
theorem dev_round (k : OblId) :
    (∀ c', Obl.fuels {k} ℵ -∗ S.wpDevAt G γs g i c' {k} .pop gh gh) ⊢
      Obl.fuel k 0 deviceReserve -∗ S.wpDevAt G γs g i c {k} .top rh gh := by
  iintro Hd Hf
  icases fuel_deviceReserve k 0 $$ Hf with ⟨Hf₁, Hpk⟩
  iapply wpDevAt_wit_alloc (i := i) (f := .arm i) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpThreadAt_fupd
  imod Fair.fuels_add kw α ∅ k 0 ℵ $$ Hfu Hpk with Hfu
  imodintro
  iapply dev_top_wit α c rfl $$ Hd Hw Hfu [Hf₁]
  iapply Obl.fuels_singleton $$ Hf₁

end Round

/-! ## The loop -/

section Loop
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]
  {rh gh : LConf S.Base S.GF Expr Val → S.iProp}

/-- The device's loop, for any round that takes it from the fuel of its promise to its pop arm
with a large unit: at the pop it discharges its promise and makes the next one; by coinduction
over the rounds. -/
theorem dev_loop_of_round (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (i : ThreadId) (μ : Measure)
    (hround : ∀ (rh gh : LConf S.Base S.GF Expr Val → S.iProp) c k,
      (∀ c', Obl.fuels {k} ℵ -∗ S.wpDevAt G γs g i c' {k} .pop gh gh) ⊢
        Obl.fuel k 0 μ -∗ S.wpDevAt G γs g i c {k} .top rh gh) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ sendInv g γs γ -∗ toyAlways -∗
      eraName g γs -∗
      ∀ c m bs₀ k, outSnap γs bs₀ -∗ ⌜m ≤ bs₀.length⌝ -∗
        eraPromise γr g i k (.devPops m) μ -∗ S.wpDevAt G γs g i c {k} .top rh gh := by
  have hN : (↑(eraSpec S g).N : NSet Name) ⊆ ⊤ \ ↑(sendN.@g) := eraRegN_subset_diff_sendN g g
  have hE := eventsN_subset_diff_sendN_regN (S := S) g
  iintro #Hr #Hs #Ht #Hn
  iunfold sendInv at Hs
  iunfold toyAlways at Ht
  iintro %c %m %bs₀ %k Hsn Hm Hp
  iapply (wpDevAt_coind (rh := rh) (gh := gh) (m := fun _ => DevProg.top)
    (c := fun x : (Idx → Nat) × Nat × List Nat × OblId => x.1) (D := fun x => {(x.2.2.2)})
    (I := fun x => iprop(outSnap γs x.2.2.1 ∗ ⌜x.2.1 ≤ x.2.2.1.length⌝ ∗
      eraPromise γr g i x.2.2.2 (.devPops x.2.1) μ))) $$ [] %(c, m, bs₀, k)
    [Hsn Hm Hp]
  rotate_left
  · iframe Hsn Hm Hp
  iintro !> %gh' %hg #IH %⟨c, m, bs₀, k⟩ ⟨#Hsn, %hm, Hp⟩
  dsimp only
  icases Hp with ⟨Hk, Hown, Hkk, ⟨%P, #HP⟩, -, Hf⟩
  rw [eraSpec_layer_devPops]
  iapply hround $$ [Hk Hown Hkk] Hf
  iintro %c' Hf₂
  iapply wpDevAt_pop_acc_mupd $$ Hf₂
  iinv Hs with HS Hclose₁
  imod CrashRegistry.registry_acc ((eraSpec S g).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  rotate_left
  · iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro -
    ileft
    rw [eraSpec_dead]
    iexact HD
  iinv Ht with HT Hclose₂
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose₃
  iright
  icases HS with ⟨%q, %bs, %sent, Hq, Hbq, Hsent, %⟨hsent, hpre⟩⟩
  rw [eraSpec_link_eq g tags]
  iunfold devLink at HL
  icases HL with ⟨HLs, %γs', %bs', #Hn', Hbl, %⟨k', hk'⟩⟩
  ihave %hγ := eraName_agree _ _ _ $$ Hn Hn'
  subst hγ
  ihave %hb := outShare_agree _ _ _ _ _ $$ Hbq Hbl
  subst hb
  ihave %hpre₀ := outShare_snap_prefix _ _ _ _ $$ Hbq Hsn
  ihave Hb := (outVar_quarters γs bs).2 $$ [Hbq Hbl]
  · iframe Hbq Hbl
  icases HT with ⟨%es, %g', He, Hev⟩
  iexists q, bs, es
  iframe Hq Hb He
  iintro %⟨heras, hbs⟩ Hq Hb He Hbill
  icases (outVar_quarters γs _).1 $$ Hb with ⟨Hbq, Hbl⟩
  ihave #Hsn' := outShare_snap _ _ _ $$ Hbq
  icases Hev with (%ho | ⟨%bsx, %γsx, %γrx, %ho, #Hres, #HRx⟩)
  · cases (ho.of_eras_true heras).2
  obtain ⟨hg, hbsx⟩ := ho.of_eras_true heras
  subst g'
  obtain rfl : bsx = bs := by
    rw [hbs]
    exact Option.some.inj hbsx
  imod Hclose₃
  imod Hclose₂ $$ [He] with -
  · have hon := toyContent_on (S := S) (G := G) (γs := γsx) (γr := γrx)
      (EraBytes.pop ho hsent hpre)
    dsimp only [Code.ofHasCode] at hon
    iapply hon $$ He Hres HRx
  icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
  have hobl := (eraSpec S g).oblN_ndot_subset_diff hN k
  ihave Hdis : S.mupdAt G ((⊤ \ ↑(sendN.@g)) \ ↑(eraSpec S g).regN)
      ((⊤ \ ↑(sendN.@g)) \ ↑(eraSpec S g).regN)
      iprop(CrashRegistry.live (eraSpec S g) γr (delete tags k) ∗
        CrashRegistry.kids γr (.thread i) (({k} : OblIds).erase k) ∗ queueVar γs q.tail ∗
        Obl.discharged k) $$ [Ho Hown Hkk Hk Hq]
  · rcases q with _ | ⟨b, q₀⟩
    · simp only [List.tail_nil]
      imod CrashRegistry.promise_discharge_drop hobl
        (R := iprop(eraName g γs ∗ queueVar γs [])) $$ Ho Hown Hkk Hk HP [] [Hq]
        with ⟨Ho, Hk, ⟨-, Hq⟩, #Hd⟩
      · iapply guar_queueVar_devPops
      · iframe Hn Hq
      imodintro
      iframe Ho Hk Hq Hd
    · imod CrashRegistry.promise_discharge_drop hobl
        (R := iprop(eraName g γs ∗ outSnap γs (bsx ++ (b :: q₀).take 1))) $$
        Ho Hown Hkk Hk HP [] []
        with ⟨Ho, Hk, -, #Hd⟩
      · iapply guar_outSnap_devPops
        simp only [List.take_succ_cons, List.take_zero, List.length_append,
          List.length_singleton]
        exact Nat.lt_succ_of_le (Nat.le_trans hm hpre₀.length_le)
      · iframe Hn Hsn'
      imodintro
      iframe Ho Hk Hq Hd
  imod Hdis with ⟨Ho, Hk, Hq, #Hd⟩
  imod billIs_erase_discharged $$ Hbill Hd with Hbill
  rw [OblIds.erase_singleton]
  imod eraPromise_create (G := G) (.devPops (bsx ++ q.take 1).length) μ $$ Ho Hk Hbill
    with ⟨%k₂, %hk₂, Ho, Hp₂, Hbill⟩
  imod Hclose $$ [Ho HLs Hbl] with -
  · ileft
    iexists _
    iframe Ho
    iapply eraSpec_link_insert_devPops hk₂ $$ [HLs] Hn Hbl
    iapply secLink_delete ht (fun h => nomatch h) $$ HLs
  imod Hclose₁ $$ [Hq Hbq Hsent] with -
  · iapply sendContent_join (G := G) $$ Hq Hbq Hsent
    ipureintro
    refine ⟨?_, hpre⟩
    rw [List.append_assoc, ← List.drop_one, List.take_append_drop, hsent]
  imodintro
  iexists {k₂}
  iframe Hbill
  iapply IH $$ %(c', (bsx ++ q.take 1).length, bsx ++ q.take 1, k₂) [Hp₂]
  iframe Hsn' Hp₂
  ipureintro
  exact Nat.le_refl _

/-- The device's loop with the rounds of `dev_round`. -/
theorem dev_loop (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (i : ThreadId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ sendInv g γs γ -∗ toyAlways -∗
      eraName g γs -∗
      ∀ c m bs₀ k, outSnap γs bs₀ -∗ ⌜m ≤ bs₀.length⌝ -∗
        eraPromise γr g i k (.devPops m) deviceReserve -∗
        S.wpDevAt G γs g i c {k} .top rh gh :=
  dev_loop_of_round g γs γ γr i deviceReserve fun _ _ _ k => dev_round k

/-- The device from the fork: its loop from a snapshot of no byte, with its promise `devPops 0`. -/
theorem dev_spec_era (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ sendInv g γs γ -∗ toyAlways -∗
      eraPromise γr g (3 * g + 3) k (.devPops 0) deviceReserve -∗
      S.wpDevAt G γs g (3 * g + 3) (fun _ => 0) {k} .top rh gh := by
  iintro #Hr #Hs #Ht Hp
  iapply wpThreadAt_eraName
  iintro #Hera
  iapply wpThreadAt_fupd
  imod monoList_lb_nil (α := Nat) γs.out with #Hsn
  imodintro
  iapply dev_loop g γs γ γr (3 * g + 3) $$ Hr Hs Ht Hera %(fun _ => 0) %0 %([] : List Nat) %k
    [Hsn] [] Hp
  · iunfold outSnap
    iexact Hsn
  · ipureintro
    exact Nat.le_refl 0

end Loop

end Lantana.ToyMach
