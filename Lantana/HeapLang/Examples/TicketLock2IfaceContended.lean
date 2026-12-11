/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2IfaceClient

/-! # A contended client of the ticket lock through the lock's interface

The main thread creates a lock, forks a worker that acquires and releases it, acquires and
releases it itself, and returns `42`; it commits to creating a fair lock, as in
`TicketLock2Client`. Whichever thread calls `acquire` second waits inside the operation for the
other's `release`: the obligation it waits on, the holder's `κu`, does not occur in the client.

* `worker_specX`: the forked thread against `lockX μi μa μr` of `TicketLock2Iface.lean`, with
  no obligation; its unlock obligation `κu` has the measure `2 + μr`, which pays the rest.
* `main_specX`: the main thread against the interface, with the measure `100 + μi + μa + μr`.
  It lends the worker the handle and the level (`TicketLock2.lock_config_persist`), both
  persistent.
* `main_spec`: linked (`lwp_lockX_link`, from `lockSpec_exists`).
* `main_pre`, `contendedClient_adequacy`, `contendedClient_safety_adequacy`,
  `contendedClient_liveness_safety`: stated and proved as `TicketLock2Client`'s for this
  program, whose `mainRes`, `mainPost`, `gMain`, `clientSpec`, `guar_mainRes` and `σ0` they
  use. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2IfaceContended

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (TicketLock2G TicketLockName isFairLock aleph
  ownFairLockLevel lock_config_persist)
open Lantana.HeapLang.Examples.TicketLock2Client (v42 returnN lockN someFairLock mainRes
  mainRes_hasRank mainPost clientSpec gMain gMain_external_subset guar_mainRes σ0)
open Lantana.HeapLang.Examples.TicketLock2Iface (lockX init_specX acquire_specX release_specX
  lockSpec_exists lwp_lockX_link)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- The forked thread: `acquire l; release l`, at the lock `tl`. -/
abbrev worker (tl : Val) : Exp :=
  hl(v(&TicketLock2.acquire) v(&tl); v(&TicketLock2.release) v(&tl))

/-- `λ _, let l := init (); fork (acquire l; release l); acquire l; release l; 42`. -/
def main : Val :=
  hl_val(λ _,
    let l := v(&TicketLock2.init) #();
    fork(v(&TicketLock2.acquire) l; v(&TicketLock2.release) l);
    v(&TicketLock2.acquire) l;
    v(&TicketLock2.release) l;
    #42)

/-! ## The specification -/

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx] [FullDomain GF]

omit [FullDomain GF] in
/-- **The worker against the lock's interface**: no obligation before `acquire`; the unlock
obligation pays the rest. -/
theorem worker_specX (μi μa μr : Measure) (j : ThreadId) (tl : Val) (γ : TicketLockName)
    (ℓ : Layer) :
    ⊢@{IProp GF} l⟨lockX μi μa μr, lockX μi μa μr⟩{{{ threadExpr j [] (worker tl) ∗
          thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ ∗ ownFairLockLevel γ ℓ .discard ∗
          isFairLock tl γ iprop(True) }}}
        (worker tl) @ j
      l{{{ (v : Val), RET v; lwp.liftTerm j (fun _ _ => iprop(True)) v }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, #CF, #Hfl⟩ HΦ
  unfold worker
  lwp_bind hl(v(&TicketLock2.acquire) v(&tl)) HT
  iapply acquire_specX (GF := GF) (Idx := Idx) μi μa μr (2 + μr) j ∅ tl γ .discard ℓ
    iprop(True) _ $$ [HT HK HG]
  · iframe HT HK HG CF Hfl
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  iintro %κu ⟨HT, -, HK, HG, Kκu, Fκu, -, Htok, -⟩
  ihave HT := (threadExpr_fill j [] _ _).mpr $$ HT
  lwp_expr_simp
  icases (Obl.fuel_add κu _ _ _).mp $$ Fκu with ⟨Fκu, Fκur⟩
  ihave HF0 := Obl.fuels_empty (GF := GF) _
  ihave HF2 := Obl.fuels_insert ∅ κu ℓ _ $$ Fκu HF0
  lwp_step HT HG HF2
  lwp_step HT HG HF2
  lwp_expr_simp
  iapply lwp_mupd
  ihave HF0 := Obl.fuels_empty (GF := GF) _
  ihave HFr := Obl.fuels_insert ∅ κu ℓ _ $$ Fκur HF0
  iapply release_specX μi μa μr j ((∅ : OblIds).insert κu) tl γ iprop(True) κu _
    $$ [HT HK HG HFr Kκu Htok]
  · iframe HT HK HG HFr Kκu Htok Hfl
    ipureintro
    exact Std.ExtTreeSet.mem_insert_self
  iintro ⟨-, HK, -⟩
  have hκ : ∀ z, z ∈ ((∅ : OblIds).insert κu).erase κu ↔ z ∈ (∅ : OblIds) := by
    intro z
    simp
  ihave HK := Par.kids_congr hκ $$ HK
  imod Th.terminate ⊤ j $$ HA HK with #Hd
  imodintro
  iapply HΦ
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-- **The contended client against the lock's interface**, for all measures `μi`, `μa`, `μr` of
the operations, at `⟨lockX, lockX⟩`. -/
theorem main_specX (μi μa μr : Measure) (i : ThreadId) (kr kc : OblId) :
    ⊢@{IProp GF} l⟨lockX μi μa μr, lockX μi μa μr⟩{{{ threadExpr i [] hl(v(&main) #()) ∗
          thActive i ∗ thKids i {kr, kc} ∗ thCarriers i {kr, kc} ∗
          ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g aleph (100 + μi + μa + μr)) ∗
          ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kr 1 (exits v42 @ i) ∗
          finallyI lockN kc 1 someFairLock }}}
        hl(v(&main) #()) @ i
      l{{{ (w : Val), RET w; threadExpr i [] hl(v(&w)) ∗ ⌜w = v42⌝ ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) w }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hkr, Hkc, HFr, HFc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, HFrel⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, HFacq⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, HFini⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.init) #()) HT
  iapply init_specX μi μa μr 0 i {kr, kc} _ $$ [HT HG HFini]
  · iframe HT HG
    iapply Obl.fuels_init _ _ _ $$ HFini
  iintro %tl %γ ⟨HT, HG, CF, Hmk⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Hmk $$ %⊤ %iprop(True) %_ %inferInstance [] with #Hfl
  · ipureintro
    trivial
  imod lock_config_persist γ _ 0 $$ CF with #CF
  imod finallyI_discharge (E := ⊤) (.thread i) {kr, kc} (fun _ _ => CoPset.mem_full) (by simp)
    $$ HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · iexists tl, γ
    iexact Hfl
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ ({kr, kc} : OblIds).erase kc ↔ z ∈ ({kr} : OblIds) := by
    intro z
    simp
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HF := Obl.fuels_subset _ (B := {kr}) (fun z hz => by simp_all) $$ HF
  ihave HFacq := BigSepS.bigSepS_subseteq (Y := ({kr} : OblIds)) (fun z hz => by simp_all)
    $$ HFacq
  ihave HFrel := BigSepS.bigSepS_subseteq (Y := ({kr} : OblIds)) (fun z hz => by simp_all)
    $$ HFrel
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(fork(v(&TicketLock2.acquire) v(&tl); v(&TicketLock2.release) v(&tl))) HT
  icases Obl.fuels_add 1 96 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_fork (G := ({kr} : OblIds)) (R := ∅) ∅ iprop(True) _
    (fun z hz => by simp at hz) $$ [] [HT HK HG HF1]
  · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, -⟩ HΦ'
    iapply worker_specX μi μa μr j tl γ 0 $$ [HTj HAj HKj HGj] HΦ'
    iframe HTj HAj HKj HGj CF Hfl
  · iframe HT HK
    isplitl [HG HF1]
    · iapply stepPre_nil $$ HG HF1
    isplitl
    · iapply Obl.fuels_empty
    · ipureintro
      trivial
  iintro ⟨HT, ⟨HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ ({kr} : OblIds) \ ∅ ↔ z ∈ ({kr} : OblIds) := by
    intro z
    simp
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.acquire) v(&tl)) HT
  have hacq' := acquire_specX (GF := GF) (Idx := Idx) μi μa μr (2 + μr) i {kr} tl γ .discard 0
    iprop(True)
  rw [Ordinals.Ordinal.zero_nadd] at hacq'
  iapply hacq' _ $$ [HT HK HG HFacq]
  · iframe HT HK HG HFacq CF Hfl
  iintro %κu ⟨HT, %hκu, HK, HG, Kκu, Fκu, -, Htok, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  icases (Obl.fuel_add κu _ _ _).mp $$ Fκu with ⟨Fκu, Fκur⟩
  icases Obl.fuels_add 2 92 _ $$ HF with ⟨HF2, HF⟩
  ihave HF2 := Obl.fuels_insert {kr} κu 0 _ $$ Fκu HF2
  lwp_step HT HG HF2
  lwp_step HT HG HF2
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.release) v(&tl)) HT
  ihave HFrel := Obl.fuels_init _ _ _ $$ HFrel
  ihave HFrel := Obl.fuels_insert {kr} κu 0 _ $$ Fκur HFrel
  iapply release_specX μi μa μr i (({kr} : OblIds).insert κu) tl γ iprop(True) κu _
    $$ [HT HK HG HFrel Kκu Htok]
  · iframe HT HK HG HFrel Kκu Htok Hfl
    ipureintro
    exact Std.ExtTreeSet.mem_insert_self
  iintro ⟨HT, HK, HG⟩
  have hκ : ∀ z, z ∈ (({kr} : OblIds).insert κu).erase κu ↔ z ∈ ({kr} : OblIds) := by
    intro z
    simp at hκu ⊢
    grind
  ihave HG := Th.carriers_congr hκ $$ HG
  ihave HK := Par.kids_congr hκ $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  rw [show (hl(#42) : Exp) = .val v42 from rfl]
  iapply lwp_value_mupd_intro'
  imod threadExpr_terminate_finally i ⊤ v42 kr returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkr HFr with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  isplitr
  · ipureintro
    rfl
  · unfold lwp.liftTerm
    isplitl
    · iexact Hd
    · ipureintro
      trivial

/-- `main` returns `42` and keeps its commitment to create a fair lock: the client against the
interface, linked with the lock. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kr, kc} ∗
          thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g aleph μ) ∗
          ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kr 1 (exits v42 @ i) ∗
          finallyI lockN kc 1 someFairLock }}}
        hl(v(&main) #()) @ i
      l{{{ (w : Val), RET w; threadExpr i [] hl(v(&w)) ∗ ⌜w = v42⌝ ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) w }}} := by
  obtain ⟨μi, μa, μr, hlock⟩ := lockSpec_exists (GF := GF)
  refine ⟨100 + μi + μa + μr, fun i kr kc => ?_⟩
  iintro %Φ !> Hpre HΦ
  iapply lwp_lockX_link hlock
  iapply main_specX μi μa μr i kr kc $$ Hpre HΦ

/-- From the main thread's token, its running handle, its empty set of children and its empty
bill: its commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ μ : Measure, mainRes i μ ∗
        (mainRes i μ -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  obtain ⟨μ, hmain⟩ := main_spec (GF := GF)
  iintro HT HA HG HB
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ aleph μ $$ [] HG HB with
    ⟨%kr, -, HG, HB, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %returnN %iprop(True) %(exits v42 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Ur
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ aleph μ $$ [] HG HB with
    ⟨%kc, %hkc, HG, HB, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %lockN %iprop(True) %(someFairLock (GF := GF)) %_ %_ %_ %inferInstance
    %inferInstance %inferInstance %inferInstance [] with Uc
  · ipureintro
    trivial
  have hne : kr ≠ kc := by
    rintro rfl
    exact hkc Std.ExtTreeSet.mem_insert_self
  have hG : ∀ z, z ∈ ((∅ : OblIds).insert kr).insert kc ↔ z ∈ ({kr, kc} : OblIds) := by
    intro z
    simp
    grind
  imodintro
  iexists μ
  isplitl [Ur Uc HG HB Hkr Hkc Fkr Fkc]
  · unfold mainRes finallyI
    iexists kr, kc
    iframe Ur Uc Hkr Hkc
    isplitl [HG]
    · iapply Par.kids_congr hG $$ HG
    isplitl [HB]
    · iapply Th.carriers_congr hG $$ HB
    isplitr
    · ipureintro
      exact hne
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kr, %kc, HFr, HFc, HG, HB, Hkr, Hkc, %hne, HF⟩
  imodintro
  iapply hmain i kr kc $$ [HT HA HG HB HF Hkr Hkc HFr HFc]
  · iframe
    ipureintro
    exact hne
  iintro %w ⟨-, %hw, Hd⟩
  unfold lwp.liftTerm
  icases Hd with ⟨Hd, -⟩
  iframe Hd
  ipureintro
  exact hw

end Spec

/-! ## Adequacy -/

section Adequacy

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

/-- In every fair behavior from the initial configuration, the main thread returns `42`, and a
ticket lock gets created that is starvation free. -/
theorem contendedClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain 0) (clientSpec 0)
    (gMain_external_subset 0) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HG HB with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes 0 μ, HasRank.fits⟩
  isplitr
  · iapply guar_mainRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `42`. -/
theorem contendedClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ w => w = v42) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HG HB with ⟨%μ, HP, Hwp⟩
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Liveness and safety together, over the same fair behaviors: the main thread returns `42`,
a starvation-free lock gets created, and no thread is ever stuck. -/
theorem contendedClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ ∧ safetyIris 0 (fun _ w => w = v42) τ :=
  ⟨contendedClient_adequacy τ hbeh hfair hpos hinit,
    contendedClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.TicketLock2IfaceContended
