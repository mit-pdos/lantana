/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2Client
public import Lantana.Budget.HeapLang.Examples.TicketLock2

/-! # A client of the starvation-free ticket lock, with units

The main thread of `Lantana.HeapLang.Examples.TicketLock2Client` against the specifications of
`TicketLock2.Budgeted`: `main_spec`, `mainRes` and `main_pre`.  The lock is of the level `1`, the
main thread's funds are at `1 + ω`, above its tickets, and its obligations at `mainLayer`.  The
unlock obligation has its own gas at `0` for the critical section (`Budget.gas_part`).
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Client.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (TicketLock2G)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `main`, which calls `init`, `acquire` and `release`. -/
abbrev mainDepth : Depth :=
  Depth.above [TicketLock2.Budgeted.initDepth, TicketLock2.Budgeted.acquireDepth,
    TicketLock2.Budgeted.releaseDepth]

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx] [FullDomain GF]

/-- The main thread, with funds of the layer `L` above the tickets of a lock of the level `1`.
Besides returning, it commits to creating a fair lock. -/
theorem main_spec (L : Layer) (h : 1 +ₕ ω ≤ L) (i : ThreadId) (kr kc : OblId) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kr, kc} ∗
          thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L mainDepth ∗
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
  gas_unit HB : TicketLock2.Budgeted.initDepth
  iapply TicketLock2.Budgeted.init_spec L 1 i {kr, kc} _ $$ [HT HG HB]
  · iframe
  iintro %tl %γ ⟨HT, HG, CF, Hmk⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Hmk $$ %⊤ %iprop(True) %_ %inferInstance [] with #Hfl
  · ipureintro
    trivial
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
  lwp_bind hl(v(&TicketLock2.acquire) v(&tl)) HT
  gas_unit HB : TicketLock2.Budgeted.acquireDepth
  iapply TicketLock2.Budgeted.acquire_spec L i {kr} tl γ (.own 1) 1 h iprop(True) _
    $$ [HT HK HG HB CF]
  · iframe HT HK HG HB CF
    iexact Hfl
  iintro %κu ⟨HT, %hκu, HK, HG, Kκu, Fκu, -, Htok, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_part (L' := 0) (by layer_lt) κu $$ Fκu HGas with ⟨HGas, HGκ⟩
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.release) v(&tl)) HT
  gas_unit HB : TicketLock2.Budgeted.releaseDepth at 0
  iapply TicketLock2.Budgeted.release_spec 0 i (({kr} : OblIds).insert κu) tl γ iprop(True) κu _
    $$ [HT HK HG HB Kκu Htok]
  · iframe HT HK HG HB Kκu Htok
    isplitr
    · ipureintro
      exact Std.ExtTreeSet.mem_insert_self
    isplitr
    · ipureintro
      trivial
    · iexact Hfl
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
  iapply lwp_value_mupd'.mpr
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

/-- The layer of the obligations of the main thread, whose funds are of the layer `1 + ω`. -/
abbrev mainLayer : Layer := 2 +ₕ ω

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) : IProp GF :=
  iprop(∃ kr kc : OblId, finallyI returnN kr 1 (exits v42 @ i) ∗ finallyI lockN kc 1 someFairLock ∗
    (thKids i {kr, kc} ∗ thCarriers i {kr, kc} ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ ⌜kr ≠ kc⌝ ∗
      Budget.seed {kr, kc} mainLayer))

instance mainRes_hasRank (i : ThreadId) :
    HasRank (mainRes (GF := GF) i) (Rank.succ (Rank.succ (Rank.succ Rank.zero))) := by
  unfold mainRes; exact HasRank.of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.le_succ _)))

/-- From the main thread's token, its running handle, its empty set of children and its empty
bill: its commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m mainRes i ∗
        (mainRes i -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  iintro HT HA HG HB
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ mainLayer 1 $$ [] HG HB with
    ⟨%kr, -, HG, HB, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %returnN %iprop(True) %(exits v42 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Ur
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ mainLayer 1 $$ [] HG HB with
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

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [TicketLock2G GF]
  [FairChoices Idx]

/-- Checked at the rank of `mainRes` (`IntoGuarAt`), with the guarantee of the lock at its own
rank. -/
theorem guar_mainRes (i : ThreadId) : ⊢@{IProp GF} mainRes i ⊨ₜ gMain i := by
  have (tl : Val) (γ : TicketLock2.TicketLockName) :
      IntoGuarAt _ (TicketLock2.isFairLock (GF := GF) tl γ iprop(True))
        (TicketLock2.fairLockTrSpec tl) :=
    ⟨TicketLock2.guar_isFairLock tl γ iprop(True)⟩
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- In every fair behavior from the initial configuration, the main thread returns `42`, and a
ticket lock gets created that is starvation free. -/
theorem ticketLockClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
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
theorem ticketLockClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ r => r = v42) τ := by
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
  imod main_pre 0 $$ HT HA HG HB with ⟨HP, Hwp⟩
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Liveness and safety together, over the same fair behaviors: the main thread returns `42`,
a starvation-free lock gets created, and no thread is ever stuck. -/
theorem ticketLockClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ ∧ safetyIris 0 (fun _ r => r = v42) τ :=
  ⟨ticketLockClient_adequacy τ hbeh hfair hpos hinit,
    ticketLockClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.TicketLock2Client.Budgeted
