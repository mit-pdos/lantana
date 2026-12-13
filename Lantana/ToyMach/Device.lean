/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraCut
public import Lantana.ToyMach.Wait

/-! # ToyMach: the device with its standing promise

The device owes one promise at all times of its era, `devPops m`: the era emits more than the
`m` bytes it had emitted when the promise was made, or its queue is empty.  Each round of its
loop (`dev_loop`) reaches the pop arm on a fairness witness of `arm i` (`dev_top_wit`), paid
from the promise's reserve (`deviceReserve`), and at the pop discharges the promise and makes
the next one.  `dev_spec_era` is the device from the fork.  The contents of the invariants and of
the registries are stored under labels given with their `Stored` instances.
See `docs/toymach.md`, §9. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

variable {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] {rh gh : lwp.Hyp_gen Expr Val PROP}

/-! ## Namespaces -/

/-- The global invariant on the events is apart from the invariant on what was sent and from the
era's registry. -/
theorem eventsN_subset_diff_sendN_regN [EraLabels_gen PROP] (g : Nat) :
    (↑eventsN : CoPset) ⊆ (⊤ \ ↑(sendN.@g)) \ ↑(eraSpec (PROP := PROP) g).regN := by
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩,
    fun h' => ?_⟩
  · exact ndot_ne_disjoint toyN (by decide : "events" ≠ "send") p
      ⟨hp, nclose_subseteq sendN g p h'⟩
  · exact (LawfulSet.mem_diff.mp (eraRegN_subset_diff_eventsN g p
      (nclose_subseteq (eraRegN.@g) "reg" p h'))).2 hp

section Round

variable [TemporalInterp_gen Expr State Event PROP]

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}

/-! ## The loop -/

/-- The reserve of the device's promise for one round: a large unit, which pays the first
attempt of the loop head and then the pop, and the fuel of the witness's package, a large unit
for each credit. -/
def deviceReserve : Measure := ℵ + ℵ * ▽

omit [DecGS PROP K] [TemporalGS_gen Expr State Event Lv GS] [ToyGS_gen GS]
  [TemporalInterp_gen Expr State Event PROP] in
/-- The reserve of the device's promise is a large unit and the fuel of a package. -/
theorem fuel_deviceReserve (k : OblId) (ℓ : Layer) :
    Obl.fuel (PROP := PROP) k ℓ deviceReserve ⊢ Obl.fuel k ℓ ℵ ∗ Obl.fuel k ℓ (ℵ * ▽) :=
  (Obl.fuel_add k ℓ ℵ (ℵ * ▽)).1

omit [Level Lv] in
/-- The device that owes `k`, at its loop head with a fairness witness `kw` of `arm i` at its
count `e` whose package carries a large unit of `k`, and a large unit of `k` that pays the
attempt, reaches its pop arm with the large unit back. -/
theorem dev_top_wit {kw : FairWitId} {e : Nat} {k : OblId} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      (∀ c', Obl.fuels {k} ℵ -∗ wpDevAt γs g i c' {k} .pop gh gh) ⊢@{PROP}
        Fair.wit kw (.arm i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (0, ℵ)) -∗ Obl.fuels {k} ℵ -∗
        wpDevAt γs g i c {k} .top rh gh := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf generalizing rh with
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
      ihave Hf := fuels_singleton_of_package k 0 ℵ rfl $$ HP
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu Hf

end Round

variable [EraLabels_gen PROP] {cr : Nat → EraNames → K}
  [∀ g γs, Stored (resvContent (PROP := PROP) g γs) (cr g γs)] {ce : Nat → CrashRegistry.Names → K}
  [∀ g γr, Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) (ce g γr)] {ct : K}
  [Stored (toyContent (PROP := PROP)) ct]

/-- **The device's loop** at thread `i` of era `g`, with its promise `k`, `devPops m`, in its
bill: each round reaches the pop arm on a fairness witness of `arm i`, and there the device
discharges `k`, makes `devPops` of the new count and closes the registry with the link at that
count; by coinduction over the rounds. -/
theorem dev_loop (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (i : ThreadId) {cs : K} [Stored (sendContent (PROP := PROP) γs γ) cs] :
    CrashRegistry.registry (eraSpec g) γr ⊢@{PROP} sendInv g γs γ -∗ toyAlways -∗
      eraName g γs -∗
      ∀ c m bs₀ k, outSnap γs bs₀ -∗ ⌜m ≤ bs₀.length⌝ -∗
        eraPromise γr g i k (.devPops m) deviceReserve -∗ wpDevAt γs g i c {k} .top rh gh := by
  have hN : (↑(eraSpec (PROP := PROP) g).N : CoPset) ⊆ ⊤ \ ↑(sendN.@g) :=
    eraRegN_subset_diff_sendN g g
  have hS : (↑(sendN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  have hE := eventsN_subset_diff_sendN_regN (PROP := PROP) g
  iintro #Hr #Hs #Ht #Hn
  iunfold sendInv at Hs
  iunfold toyAlways at Ht
  iintro %c %m %bs₀ %k Hsn Hm Hp
  iapply (wpDevAt_coind (rh := rh) (gh := gh) (d := fun _ => DevProg.top)
    (c := fun x : (Idx → Nat) × Nat × List Nat × OblId => x.1) (B := fun x => {(x.2.2.2)})
    (I := fun x => iprop(outSnap γs x.2.2.1 ∗ ⌜x.2.1 ≤ x.2.2.1.length⌝ ∗
      eraPromise γr g i x.2.2.2 (.devPops x.2.1) deviceReserve))) $$ [] %(c, m, bs₀, k)
    [Hsn Hm Hp]
  rotate_left
  · iframe Hsn Hm Hp
  iintro !> %gh' %hg #IH %⟨c, m, bs₀, k⟩ ⟨#Hsn, %hm, Hp⟩
  dsimp only
  iunfold eraPromise at Hp
  rw [eraSpec_layer_devPops]
  icases Hp with ⟨Hk, Hown, Hkk, ⟨%P, %Q, #HP⟩, -, Hf⟩
  icases fuel_deviceReserve k 0 $$ Hf with ⟨Hf₁, Hpk⟩
  iapply wpDevAt_wit_alloc (i := i) (f := .arm i) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpDevAt_fupd
  imod Fair.fuels_add kw α ∅ k 0 ℵ $$ Hfu Hpk with Hfu
  imodintro
  iapply dev_top_wit α c rfl $$ [Hk Hown Hkk] Hw Hfu [Hf₁]
  rotate_left
  · iapply Obl.fuels_singleton $$ Hf₁
  iintro %c' Hf₂
  iapply wpDevAt_pop_acc_mupd $$ Hf₂
  iinv Hs with HS Hclose₁
  imod CrashRegistry.registry_acc ((eraSpec g).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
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
  iunfold sendContent at HS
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
  iunfold toyContent at HT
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
  · iunfold toyContent
    iexists es ++ popEvents q, g
    iframe He
    iright
    iexists bsx ++ q.take 1, γsx, γrx
    iframe Hres HRx
    ipureintro
    exact EraBytes.pop ho hsent hpre
  icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
  have hobl := (eraSpec (PROP := PROP) g).oblN_ndot_subset_diff hN k
  ihave Hdis : |={(⊤ \ ↑(sendN.@g)) \ ↑(eraSpec (PROP := PROP) g).regN}=>m
      (CrashRegistry.live (eraSpec g) γr (delete tags k) ∗
        CrashRegistry.kids γr (.thread i) (({k} : OblIds).erase k) ∗ queueVar γs q.tail ∗
        Obl.discharged k) $$ [Ho Hown Hkk Hk Hq]
  · rcases q with _ | ⟨b, q₀⟩
    · simp only [List.tail_nil]
      imod CrashRegistry.promise_discharge_drop_at hobl
        (R := iprop(eraName g γs ∗ queueVar γs [])) $$ Ho Hown Hkk Hk HP [] [Hq]
        with ⟨Ho, Hk, ⟨-, Hq⟩, #Hd⟩
      · iapply guarAt_queueVar_devPops
      · iframe Hn Hq
      imodintro
      iframe Ho Hk Hq Hd
    · imod CrashRegistry.promise_discharge_drop_at hobl
        (R := iprop(eraName g γs ∗ outSnap γs (bsx ++ (b :: q₀).take 1))) $$
        Ho Hown Hkk Hk HP [] []
        with ⟨Ho, Hk, -, #Hd⟩
      · iapply guarAt_outSnap_devPops
        simp only [List.take_succ_cons, List.take_zero, List.length_append,
          List.length_singleton]
        exact Nat.lt_succ_of_le (Nat.le_trans hm hpre₀.length_le)
      · iframe Hn Hsn'
      imodintro
      iframe Ho Hk Hq Hd
  imod Hdis with ⟨Ho, Hk, Hq, #Hd⟩
  imod bill_erase_discharged $$ Hbill Hd with Hbill
  rw [OblIds.erase_singleton]
  imod eraPromise_create (.devPops (bsx ++ q.take 1).length) deviceReserve $$ Ho Hk Hbill
    with ⟨%k₂, %hk₂, Ho, Hp₂, Hbill⟩
  imod Hclose $$ [Ho HLs Hbl] with -
  · ileft
    iexists _
    iframe Ho
    iapply eraSpec_link_insert_devPops hk₂ $$ [HLs] Hn Hbl
    iapply secLink_delete ht (fun h => nomatch h) $$ HLs
  imod Hclose₁ $$ [Hq Hbq Hsent] with -
  · iunfold sendContent
    iexists q.tail, bsx ++ q.take 1, sent
    iframe Hq Hbq Hsent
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

/-- **The device** at its thread `3 * g + 3`, from the fork, at the counts zero and with its
promise `k`, `devPops 0`, in its bill: it runs its loop from a snapshot of no byte
(`dev_loop`). -/
theorem dev_spec_era (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) {cs : K} [Stored (sendContent (PROP := PROP) γs γ) cs] :
    CrashRegistry.registry (eraSpec g) γr ⊢@{PROP} sendInv g γs γ -∗ toyAlways -∗
      eraPromise γr g (3 * g + 3) k (.devPops 0) deviceReserve -∗
      wpDevAt γs g (3 * g + 3) (fun _ => 0) {k} .top rh gh := by
  iintro #Hr #Hs #Ht Hp
  iapply wpDevAt_isEra
  iintro #Hera
  iapply wpDevAt_fupd
  imod MonoList.lb_own_nil (G := GS) (PROP := PROP) (α := Nat) γs.out
    with #Hsn
  imodintro
  iunfold isEra at Hera
  iapply dev_loop g γs γ γr (3 * g + 3) $$ Hr Hs Ht Hera %(fun _ => 0) %0 %([] : List Nat) %k
    [Hsn] [] Hp
  · iunfold outSnap
    iexact Hsn
  · ipureintro
    exact Nat.le_refl 0

end Lantana.ToyMach
