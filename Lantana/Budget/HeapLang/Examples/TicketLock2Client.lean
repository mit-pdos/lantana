/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2Client
public import Lantana.Budget.HeapLang.Lib.TicketLock2

/-! # A client of the starvation-free ticket lock, paid by units

The example `Lantana.HeapLang.Examples.TicketLock2Client` with a unit of a depth in place of fuel
of a measure. A main thread of the client of the depth `d` is paid by a unit of `d` for each of
its two obligations `kr` and `kc`, in fuel of a layer `L` at or above `ω`, the layer of the
waiting of a lock of the level `0` (`MainSpec`); `main` has the depth `mainDepth`, above those of
the lock's functions. The unlock obligation carries a unit of `mainDepth` at the lock's level,
whose gas pays `release` with the thread's. The commitments are made at the layer `aleph`, each
with a seed, which funds the main thread at `ω` (`mainRes`, `pre_of_spec`). The program, the
commitments' contents, the properties of the runs, the initial configuration, the closing
signature and the statements of the closed theorems are the example's.

## Main statements
`mainDepth`, `MainSpec`, `main_spec`, `mainRes`, `guar_mainRes`, `pre_of_spec`, `main_pre`,
`ticketLockClient_adequacy`, `ticketLockClient_safety_adequacy`,
`ticketLockClient_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Client.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock2 (TicketLockName isFairLock aleph)
open Lantana.HeapLang.TicketLock2.Budgeted (initDepth acquireDepth releaseDepth)
open Lantana.HeapLang.TicketLock (IntMap)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `main`, which calls `init`, `acquire` and `release`. -/
abbrev mainDepth : Depth := Depth.above [initDepth, acquireDepth, releaseDepth]

/-! ## The specification -/

section Spec
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

variable (S) in
/-- The specification of a main thread `e` of the client, of the depth `d`: it returns `42` and
keeps the commitment `kc` to make a fair lock. It is paid by a unit of `d` for each obligation of
the bill `{kr, kc}` of the thread, whose children they are, in fuel of a layer `L` at or above
`ω`, the layer of the waiting of a lock of the level `0`; `kr` stays a child of the thread. -/
def MainSpec (d : Depth) (e : Exp) : Prop :=
  ∀ (L : Layer), ω ≤ L → ∀ (i : ThreadId) (kr kc : OblId),
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L d ∗ thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗
        oblKids kc ∅ ∗ finallyI 2 lockN kc 1 someFairLock }}
      e @ i
    l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }}

/-- `main` makes a lock at the level `0`, takes it, releases it and returns `42`. -/
theorem main_spec : MainSpec S mainDepth hl(v(&main) #()) := by
  intro L h i kr kc
  lwp_start
  iintro ⟨HD, HB, HK, %hne, Hkc, Hfc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_pures
  gas_unit HB : initDepth
  lwp_apply TicketLock2.Budgeted.init_spec L 0 i {kr, kc} G $$ [$HD $HB] with
    %tl %γ ⟨HT, HD, CF, Hmk⟩
  imod Hmk $$ %⊤ %code(True) [] with #IFL
  · rw [Code.Means.pred_eq]
    ipureintro
    trivial
  imod Level.finallyI_discharge_mupd (E := ⊤) (.thread i) {kr, kc} (by simp) $$ HK Hkc Hfc []
    with ⟨-, HK, #Hdc⟩
  · iexists tl, γ
    iexact IFL
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HD Hdc with HD
  have hkr : ∀ z, z ∈ ({kr, kc} : OblIds).erase kc ↔ z ∈ ({kr} : OblIds) := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_pair, Iris.Std.LawfulSet.mem_singleton]
    grind
  have hsub : ({kr} : OblIds) ⊆ {kr, kc} := fun z hz => by
    simp only [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  ihave HD := Th.carriers_congr hkr $$ HD
  ihave HK := Par.kids_congr hkr $$ HK
  ihave HGas := Budget.gas_subset _ _ hsub $$ HGas
  gas_pures
  gas_unit HB : acquireDepth
  lwp_apply TicketLock2.Budgeted.acquire_spec L mainDepth i {kr} tl γ (.own 1) 0
    (by rwa [Ordinal.zero_nadd]) code(True) G $$ [$HD $HB $HK $CF $IFL] with
    %κu ⟨HT, %hκu, HD, HK, Kk, HBk, -, Tk, HR⟩
  imod Budget.enter $$ HBk with HGk
  gas_pures
  gas_unit HB : releaseDepth at 0
  lwp_apply TicketLock2.Budgeted.release_spec 0 i (({kr} : OblIds).insert κu) (.thread i)
    (({kr} : OblIds).insert κu) tl γ κu code(True) G $$ [$HD $HB $HK $Kk $Tk $HR $IFL] with
    ⟨HT, HD, HK⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  gas_pures
  lwp_value
  imodintro
  have hD : ∀ z, z ∈ (({kr} : OblIds).insert κu).erase κu ↔ z ∈ ({kr} : OblIds) := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu (h ▸ hz), .inr hz⟩⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  iframe HT HD HK

/-- The commitments of the main thread `i`, `kr` to return `42` and `kc` to make a fair lock, as
finallys, with its bill, the seed of its funds at the layer `aleph` and its children. -/
def mainRes (i : ThreadId) : S.iProp :=
  iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v42 @ i) ∗
    finallyI 2 lockN kc 1 someFairLock ∗
    (thCarriers i {kr, kc} ∗ Budget.seed {kr, kc} aleph ∗ thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗
      oblKids kr ∅ ∗ oblKids kc ∅))

end Spec

/-! ## The guarantee -/

section Guarantee
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- Checked at the level above the finallys, the lock's guarantee at the level of the content of
its finally. -/
theorem guar_mainRes (i : ThreadId) : ⊢ mainRes (S := S) i ⊨ₜ[3] gMain i := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

section Main
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The premise of a main thread `e` of the client at the initial state: the commitments are
allocated as finallys at the layer `aleph`, each with one unit of fuel, the seed of the funds of
`e`; their resource guarantees the property of the runs, and from it the main thread runs `e`,
keeps both commitments and terminates with `42`. -/
theorem pre_of_spec {d : Depth} {e : Exp} (h : MainSpec S d e) :
    threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] clientSpec 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP e @ 0 {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }}) := by
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ aleph 1 $$ [] HK HD with
    ⟨%kc, -, HK, HD, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %2 %lockN %someFairLock with Hfc
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ aleph 1 $$ [] HK HD with
    ⟨%kr, %hkr, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v42 @ 0) with Hfr
  have hne : kr ≠ kc := fun h => hkr (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists 3, mainRes 0
  isplitr
  · iapply guarAt_weaken (gMain_external_subset 0)
    iapply guar_mainRes
  unfold mainRes
  isplitl [Hfr Hfc HD Fkc Fkr HK Hkr Hkc]
  · iexists kr, kc
    iframe Hfr Hfc HD HK Hkr Hkc
    isplitl
    · iapply (Budget.seed_pair hne _).2
      iframe Fkr Fkc
    ipureintro
    exact hne
  iintro ⟨%kr, %kc, Hfr, Hfc, HD, HF, HK, %hne, Hkr, Hkc⟩
  imod Budget.seed_unit (L := ω) (by layer_lt) d $$ HF with HB
  imodintro
  iapply Sig.glwp_mupd
  iapply h ω Ordinal.le_rfl 0 kr kc [] $$ [$HT $HD $HB $HK $Hkc $Hfc]
  · ipureintro
    exact hne
  iintro ⟨HT, HD, HK⟩
  imod Sig.terminate_finally 0 ⊤ v42 kr 0 returnN $$ HT HA HK Hkr Hfr with ⟨-, Hdone⟩
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

/-- The premise of the main thread at the initial state, from `main_spec`. -/
theorem main_pre :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] clientSpec 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }}) :=
  pre_of_spec main_spec

end Main

/-! ## The closed theorems -/

/-- In every fair behavior from the initial configuration, the main thread returns `42`, and a
ticket lock is made that is starvation free. -/
theorem ticketLockClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := clientSig) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, no thread is ever stuck, and the main
thread, once it has terminated, has returned `42`. -/
theorem ticketLockClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ w => w = v42) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- In every fair behavior from the initial configuration, the main thread returns `42`, a ticket
lock is made that is starvation free, no thread is ever stuck, and the main thread, once it has
terminated, has returned `42`. -/
theorem ticketLockClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ ∧ safetyIris 0 (fun _ w => w = v42) τ :=
  Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

end Lantana.HeapLang.Examples.TicketLock2Client.Budgeted

end
