/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2Client
public import Lantana.Budget.HeapLang.Examples.TicketLock2

/-! # A client of the starvation-free ticket lock, with units

The main thread of `Lantana.HeapLang.Examples.TicketLock2Client` against the specifications of
`TicketLock2.Budgeted`.  It is called at a wait level `w` and creates the lock at the level
`v.oblLayer` of a lower wait level `v`, whose tickets are below the funds of `w`: it acquires at
`w`, then runs at `v`, where the unlock obligation joins its bill (`Budget.gas_insert`).
`mainRes` and `main_pre` name no measure.  See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.WaitLevel

open Ordinals

/-- A wait level is at or below its funds. -/
theorem le_fundLayer (w : WaitLevel) : w ≤ w.fundLayer := by
  unfold fundLayer
  refine Ordinal.le_trans ?_ (Ordinal.le_add_right _ _)
  conv => lhs; rw [← Ordinal.one_mul w]
  exact Ordinal.mul_le_mul_right
    (Ordinal.le_of_lt (Ordinal.ofNat_lt_ofNat_iff.mpr (by decide))) w

end Lantana.WaitLevel

namespace Lantana.HeapLang.Examples.TicketLock2Client.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock2 (TicketLock2G)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `main`, which calls `init`, `acquire` and `release`. -/
abbrev mainDepth : Depth :=
  Depth.above [TicketLock2.Budgeted.initDepth, TicketLock2.Budgeted.acquireDepth,
    TicketLock2.Budgeted.releaseDepth]

section Spec
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [TicketLock2G GF]
  [FairChoices Idx]

/-- The main thread, called at the wait level `w`, with a lock of the level `v.oblLayer` whose
tickets are below the funds of `w`.  Besides returning, it commits to creating a fair lock. -/
theorem main_spec (v w : WaitLevel) (h : v.oblLayer +ₕ ω ≤ w.fundLayer) (i : ThreadId)
    (kr kc : OblId) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kr, kc} ∗
          thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} w mainDepth ∗
          ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kr 1 (exits v42 @ i) ∗
          finallyI lockN kc 1 someFairLock }}}
        hl(v(&main) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i [] hl(v(&r)) ∗ ⌜r = v42⌝ ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) r }}} := by
  have hvw : v ≤ w := by
    rcases Ordinals.Ordinal.le_or_lt v w with hle | hlt
    · exact hle
    · exact absurd (Ordinals.Ordinal.lt_of_lt_of_le
        (WaitLevel.fundLayer_lt_oblLayer (Ordinals.Ordinal.le_of_lt hlt))
        (Ordinals.Ordinal.le_trans (Ordinals.Ordinal.le_self_nadd _ _) h))
        (Ordinals.Ordinal.lt_irrefl _)
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hkr, Hkc, HFr, HFc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_step with Hc : Ordinals.Ordinal.ofNat (1 + 1)
  icases (tlc_split_nat 1 1).mp $$ Hc with ⟨Hc1, Hc2⟩
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.init) #()) HT
  gas_unit HB : TicketLock2.Budgeted.initDepth
  iapply TicketLock2.Budgeted.init_spec w 0 v.oblLayer i {kr, kc} _ $$ [HT HG HB]
  · iframe
  iintro %tl %γ ⟨HT, -, HG, CF, Hmk⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Hmk $$ %⊤ %iprop(True) [] with #Hfl
  · ipureintro
    trivial
  ihave Hc1 := tlc_one_nat.mpr $$ Hc1
  imod finallyI_discharge (E := ⊤) (.thread i) {kr, kc} (fun _ _ => CoPset.mem_full) (by simp)
    $$ Hc1 HK Hkc HFc [] with ⟨-, HK, #Dc⟩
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
  iapply TicketLock2.Budgeted.acquire_spec w 0 i {kr} tl γ (.own 1) v.oblLayer h iprop(True) _
    $$ [HT HK HG HB CF]
  · iframe HT HK HG HB CF
    iexact Hfl
  iintro %κu ⟨HT, -, %hκu, HK, HG, Kκu, Fκu, -, Htok, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_waitLevel_mono hvw _ _ $$ HGas with HGas
  imod Budget.gas_insert (WaitLevel.fundLayer_lt_oblLayer Ordinals.Ordinal.le_rfl) κu _ _
    $$ Fκu HGas with HGas
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&TicketLock2.release) v(&tl)) HT
  gas_unit HB : TicketLock2.Budgeted.releaseDepth
  iapply TicketLock2.Budgeted.release_spec v 0 i (({kr} : OblIds).insert κu) tl γ iprop(True) κu _
    $$ [HT HK HG HB Kκu Htok]
  · iframe HT HK HG HB Kκu Htok
    isplitr
    · ipureintro
      exact Std.ExtTreeSet.mem_insert_self
    isplitr
    · ipureintro
      trivial
    · iexact Hfl
  iintro ⟨HT, -, HK, HG⟩
  have hκ : ∀ z, z ∈ (({kr} : OblIds).insert κu).erase κu ↔ z ∈ ({kr} : OblIds) := by
    intro z
    simp at hκu ⊢
    grind
  ihave HG := Th.carriers_congr hκ $$ HG
  ihave HK := Par.kids_congr hκ $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := {kr}) (fun z hz => by simp_all) $$ HGas
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  rw [show (hl(#42) : Exp) = .val v42 from rfl]
  iapply lwp_value_mupd'.mpr
  ihave Hc2 := tlc_one_nat.mpr $$ Hc2
  imod threadExpr_terminate_finally i ⊤ v42 kr returnN (fun _ _ => CoPset.mem_full)
    $$ HT Hc2 HA HK Hkr HFr with ⟨HT, #Hd⟩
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

/-- The wait level of the main thread: its funds are above the tickets of a lock of the level
`WaitLevel.oblLayer 0`. -/
abbrev mainLevel : WaitLevel := WaitLevel.oblLayer 0 +ₕ ω

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) : IProp GF :=
  iprop(∃ kr kc : OblId, finallyI returnN kr 1 (exits v42 @ i) ∗ finallyI lockN kc 1 someFairLock ∗
    (thKids i {kr, kc} ∗ thCarriers i {kr, kc} ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ ⌜kr ≠ kc⌝ ∗
      Budget.seed {kr, kc} mainLevel))

/-- From the main thread's token, its running handle, its empty set of children and its empty
bill: its commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m mainRes i ∗
        (mainRes i -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  iintro HT HA HG HB
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ (WaitLevel.oblLayer mainLevel) 1 $$ [] HG HB with
    ⟨%kr, -, HG, HB, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %returnN %iprop(True) %(exits v42 @ i) [] with Ur
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ (WaitLevel.oblLayer mainLevel) 1 $$ [] HG HB with
    ⟨%kc, %hkc, HG, HB, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %lockN %iprop(True) %(someFairLock (GF := GF)) [] with Uc
  · inext
    ipureintro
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
    unfold Budget.seed
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kr, %kc, HFr, HFc, HG, HB, Hkr, Hkc, %hne, HF⟩
  imod Budget.seed_unit (w := mainLevel) Ordinals.Ordinal.le_rfl mainDepth $$ HF with HF
  imodintro
  iapply main_spec 0 mainLevel (WaitLevel.le_fundLayer _) i kr kc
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
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [TicketLock2G GF]
  [FairChoices Idx]

theorem guar_mainRes (i : ThreadId) : ⊢@{IProp GF} mainRes i ⊨ₜ gMain i := by
  unfold mainRes gMain finallyI
  iapply guar_exists_ghost
  iintro %kr
  iapply guar_exists_ghost
  iintro %kc
  iapply guar_sep
  · iapply (GuarOf.guar_of (P := untilI (Expr := Exp) (State := State) returnN kr 1 iprop(True)
      (exits v42 @ i)))
  iapply guar_sep
  · iapply (GuarOf.guar_of (P := untilI (Expr := Exp) (State := State) lockN kc 1 iprop(True)
      (someFairLock (GF := GF))))
  iapply guar_true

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
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro Hc HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HG HB with ⟨HP, Hwp⟩
  imodintro
  iexists mainRes 0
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
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro Hc HG -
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
