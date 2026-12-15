/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TicketLock2IfaceClient
public import Lantana.HeapLang.Examples.TicketLock2IfaceContended

/-! # A contended client of the ticket lock through the lock's specification, with units

The program `main` of `Lantana.HeapLang.Examples.TicketLock2IfaceContended` (a worker forked to
acquire and release the lock, then the main thread acquires and releases it and returns `42`),
proved with the gas tactics against the specification `lockSpec` of
`Lantana/Budget/HeapLang/Examples/TicketLock2Iface.lean` and closed.

* `worker_specX`: the worker, against every `J` that contains `acquire` and `release`, has no
  funds: it calls `acquire` with the empty bill and the empty unit (`Budget.fund_empty`), and
  the unit of fuel of its unlock obligation `κu` at the lock's level is the gas of the rest at
  the layer `0` (`Budget.gas_adopt`).
* `main_specX`: the main thread against `lockSpec ∪ J`, with the funds of
  `TicketLock2Client.Budgeted.main_spec`; the fork is paid by the gas (`gas_fuel`). It lends the
  worker the handle and the level (`TicketLock2.lock_config_persist`), both persistent.
* `main_spec`: closed (`lockSpec_implemented`, at `J = ∅`).
* `main_pre`, `contendedClient_adequacy`, `contendedClient_safety_adequacy`,
  `contendedClient_liveness_safety`: as `TicketLock2Client.Budgeted`'s, whose `mainDepth`,
  `mainLayer`, `mainRes` and `guar_mainRes` they use. The closed statements are those of
  `TicketLock2IfaceContended` (the examples at the end). -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2IfaceContended.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (TicketLock2G TicketLockName isFairLock
  ownFairLockLevel lock_config_persist)
open Lantana.HeapLang.Examples.TicketLock2.Budgeted (initDepth acquireDepth releaseDepth)
open Lantana.HeapLang.Examples.TicketLock2Client (v42 returnN lockN someFairLock mainPost
  clientSpec gMain gMain_external_subset σ0)
open Lantana.HeapLang.Examples.TicketLock2Client.Budgeted (mainDepth mainLayer mainRes
  mainRes_hasRank guar_mainRes)
open Lantana.HeapLang.Examples.TicketLock2IfaceContended (main worker tp0)
open Lantana.HeapLang.Examples.TicketLock2Iface.Budgeted (acquireSpec releaseSpec lockSpec
  init_specX acquire_specX release_specX lockSpec_implemented)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The specification -/

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

/-- **The worker against every specification that contains `acquire` and `release`, with
units**: no funds before `acquire`; the unit of its unlock obligation pays the rest. -/
theorem worker_specX {J : lwp.CallSpec Exp Val GF} [acquireSpec.Sub J] [releaseSpec.Sub J]
    (L : Layer) (h : 1 +ₕ ω ≤ L) (j : ThreadId) (tl : Val) (γ : TicketLockName) :
    ⊢@{IProp GF} l⟦J⟧{{{ threadExpr j [] (worker tl) ∗ thActive j ∗ thKids j ∅ ∗
          thCarriers j ∅ ∗ ownFairLockLevel γ 1 .discard ∗ isFairLock tl γ iprop(True) }}}
        (worker tl) @ j
      l{{{ (v : Val), RET v; lwp.liftTerm j (fun _ _ => iprop(True)) v }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, #CF, #Hfl⟩ HΦ
  unfold worker
  lwp_bind hl(v(&TicketLock2.acquire) v(&tl)) HT
  have hB : ⊢@{IProp GF} Budget.unit ∅ L acquireDepth := Budget.fund_empty _ _
  ihave HB := hB
  iapply acquire_specX L j ∅ tl γ .discard 1 h iprop(True) _ $$ [HT HK HG HB]
  · iframe HT HK HG HB CF Hfl
  iintro %κu ⟨HT, -, HK, HG, Kκu, Fκu, -, Htok, -⟩
  ihave HT := (threadExpr_fill j [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_adopt (L := 0) (by layer_lt) κu releaseDepth ℵ $$ Fκu with HGas
  have hs : ∀ z, z ∈ (∅ : OblIds).insert κu ↔ z ∈ ({κu} : OblIds) := by
    intro z
    simp
  ihave HG := Th.carriers_congr hs $$ HG
  ihave HK := Par.kids_congr hs $$ HK
  gas_step
  gas_step
  lwp_expr_simp
  iapply lwp_mupd
  gas_unit HB
  iapply release_specX 0 j {κu} tl γ iprop(True) κu _ $$ [HT HK HG HB Kκu Htok]
  · iframe HT HK HG HB Kκu Htok Hfl
    ipureintro
    simp
  iintro ⟨-, HK, -⟩
  have hκ : ∀ z, z ∈ ({κu} : OblIds).erase κu ↔ z ∈ (∅ : OblIds) := by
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

/-- **The contended client against the lock's specification, with units**, at
`lWP[lockSpec ∪ J]`, for every `J`. -/
theorem main_specX {J : lwp.CallSpec Exp Val GF} (L : Layer) (h : 1 +ₕ ω ≤ L) (i : ThreadId)
    (kr kc : OblId) :
    ⊢@{IProp GF} l⟦lockSpec ∪ J⟧{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗
          thKids i {kr, kc} ∗ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L mainDepth ∗
          ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kr 1 (exits v42 @ i) ∗
          finallyI lockN kc 1 someFairLock }}}
        hl(v(&main) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i [] hl(v(&r)) ∗ ⌜r = v42⌝ ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) r }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hkr, Hkc, HFr, HFc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.init) #()) HT
  gas_unit HB : initDepth
  iapply init_specX L 1 i {kr, kc} _ $$ [HT HG HB]
  · iframe
  iintro %tl %γ ⟨HT, HG, CF, Hmk⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Hmk $$ %⊤ %iprop(True) %_ %inferInstance [] with #Hfl
  · ipureintro
    trivial
  imod lock_config_persist γ _ 1 $$ CF with #CF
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
  ihave HGas := Budget.gas_subset _ _ (B := {kr}) (fun z hz => by simp_all) $$ HGas
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(fork(v(&TicketLock2.acquire) v(&tl); v(&TicketLock2.release) v(&tl))) HT
  gas_fuel HF1
  iapply lwp_fork (G := ({kr} : OblIds)) (R := ∅) ∅ iprop(True) _
    (fun z hz => by simp at hz) $$ [] [HT HK HG HF1]
  · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, -⟩ HΦ'
    iapply worker_specX L h j tl γ $$ [HTj HAj HKj HGj] HΦ'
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
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.acquire) v(&tl)) HT
  gas_unit HB : acquireDepth
  iapply acquire_specX L i {kr} tl γ .discard 1 h iprop(True) _ $$ [HT HK HG HB]
  · iframe HT HK HG HB CF Hfl
  iintro %κu ⟨HT, %hκu, HK, HG, Kκu, Fκu, -, Htok, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_part (L' := 0) (by layer_lt) κu $$ Fκu HGas with ⟨HGas, HGκ⟩
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.release) v(&tl)) HT
  gas_unit HB : releaseDepth at 0
  iapply release_specX 0 i (({kr} : OblIds).insert κu) tl γ iprop(True) κu _
    $$ [HT HK HG HB Kκu Htok]
  · iframe HT HK HG HB Kκu Htok Hfl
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
  gas_step
  gas_step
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

/-- The main thread, with funds of the layer `L` above the tickets of a lock of the level `1`:
the client against the lock's specification, closed by the lock. -/
theorem main_spec (L : Layer) (h : 1 +ₕ ω ≤ L) (i : ThreadId) (kr kc : OblId) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kr, kc} ∗
          thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L mainDepth ∗
          ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kr 1 (exits v42 @ i) ∗
          finallyI lockN kc 1 someFairLock }}}
        hl(v(&main) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i [] hl(v(&r)) ∗ ⌜r = v42⌝ ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) r }}} := by
  iintro %Φ !> Hpre HΦ
  iapply lockSpec_implemented
  iapply main_specX L h i kr kc $$ Hpre HΦ

/-- From the main thread's token, its running handle, its empty set of children and its empty
bill: its commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) :
    (threadExpr i [] hl(v(&main) #()) : IProp GF)
      ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m mainRes i ∗
        (mainRes i -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  iintro HT HA HG HB
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ mainLayer 1 $$ [] HG HB with
    ⟨%kr, -, HG, HB, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %returnN %iprop(True) %(exits v42 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance [] with Ur
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ mainLayer 1 $$ [] HG HB with
    ⟨%kc, %hkc, HG, HB, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %lockN %iprop(True) %(someFairLock (GF := GF)) %_ %_ %_ %inferInstance
    %inferInstance %inferInstance [] with Uc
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
    iapply (Budget.seed_pair hne _).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kr, %kc, HFr, HFc, HG, HB, Hkr, Hkc, %hne, HF⟩
  imod Budget.seed_unit (L := 1 +ₕ ω)
    (Ordinals.Ordinal.nadd_lt_nadd_right (by layer_lt) ω) mainDepth $$ HF with HF
  imodintro
  iapply main_spec (1 +ₕ ω) Ordinals.Ordinal.le_rfl i kr kc
    $$ [HT HA HG HB HF Hkr Hkc HFr HFc]
  · iframe
    ipureintro
    exact hne
  iintro %r ⟨-, %hr, Hd⟩
  unfold lwp.liftTerm
  icases Hd with ⟨Hd, -⟩
  iframe Hd
  ipureintro
  exact hr

end Spec

/-! ## Adequacy -/

section Adequacy

/-- In every fair behavior from the initial configuration, the main thread returns `42`, and a
ticket lock gets created that is starvation free. -/
theorem contendedClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain 0) (clientSpec 0)
    (gMain_external_subset 0) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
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
  imod main_pre 0 $$ HT HA HG HB with ⟨HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes 0, HasRank.fits⟩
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
    safetyIris 0 (fun _ r => r = v42) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _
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
  imod main_pre 0 $$ HT HA HG HB with ⟨HP, Hwp⟩
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Liveness and safety together, over the same fair behaviors: the main thread returns `42`,
a starvation-free lock gets created, and no thread is ever stuck. -/
theorem contendedClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ ∧ safetyIris 0 (fun _ r => r = v42) τ :=
  ⟨contendedClient_adequacy τ hbeh hfair hpos hinit,
    contendedClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

/-! ## The closed statements are `TicketLock2IfaceContended`'s

Each equation type-checks only if the two theorems state the same proposition. -/

example : @contendedClient_adequacy =
    @TicketLock2IfaceContended.contendedClient_adequacy := rfl
example : @contendedClient_safety_adequacy =
    @TicketLock2IfaceContended.contendedClient_safety_adequacy := rfl
example : @contendedClient_liveness_safety =
    @TicketLock2IfaceContended.contendedClient_liveness_safety := rfl

end Lantana.HeapLang.Examples.TicketLock2IfaceContended.Budgeted
