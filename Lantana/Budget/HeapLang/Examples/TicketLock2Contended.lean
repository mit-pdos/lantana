/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2Contended
public import Lantana.Budget.HeapLang.Examples.TicketLock2Client

/-! # A contended client of the starvation-free ticket lock, paid by units

The example `Lantana.HeapLang.Examples.TicketLock2Contended` with a unit of a depth in place of
fuel of a measure, against the specifications of `TicketLock2.Budgeted`. The worker's bill is
empty before `acquire`, which it then calls for free; its unlock obligation carries a unit of
`workerDepth`, which pays the rest of the worker. `main` has the depth `mainDepth` and the
specification of the client's main thread (`TicketLock2Client.Budgeted.MainSpec`), whose
commitments, guarantee and premise it shares. The program, the initial configuration and the
statements of the closed theorems are the example's.

## Main statements
`workerDepth`, `mainDepth`, `worker_spec`, `main_spec`, `main_pre`, `contendedClient_adequacy`,
`contendedClient_safety_adequacy`, `contendedClient_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Contended.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock2 (TicketLockName isFairLock)
open Lantana.HeapLang.TicketLock2.Budgeted (initDepth acquireDepth releaseDepth)
open Lantana.HeapLang.TicketLock (IntMap)
open Lantana.HeapLang.Examples.TicketLock2Client (v42 lockN someFairLock clientSpec σ0
  clientSig)
open Lantana.HeapLang.Examples.TicketLock2Client.Budgeted (MainSpec pre_of_spec)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The depths -/

/-- The depth of the rest of the worker once it holds the lock, which calls `release`: the unit
that its unlock obligation carries. -/
abbrev workerDepth : Depth := Depth.above [releaseDepth]

/-- The depth of `main`, which calls `init`, `acquire` and `release`, and forks a worker with an
empty bill. -/
abbrev mainDepth : Depth := Depth.above [initDepth, acquireDepth, releaseDepth]

/-! ## The specifications -/

section Spec
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The worker, with the lock's handle and its persisted level: its bill is empty before
`acquire`, and the unit of the depth `workerDepth` that its unlock obligation carries pays the
rest. -/
theorem worker_spec (j : ThreadId) (tl : Val) (γ : TicketLockName) (ℓ : Layer) :
    l{{ thCarriers j ∅ ∗ thKids j ∅ ∗ lockLevel γ.γc .discard ℓ ∗ isFairLock tl γ code(True) }}
      (worker tl) @ j
    l{{ RET hl_val(#()); thCarriers j ∅ ∗ thKids j ∅ }} := by
  lwp_start
  iintro ⟨HD, HK, #CF, #IFL⟩ HΦ
  unfold worker
  lwp_apply TicketLock2.Budgeted.acquire_spec (ℓ +ₕ ω) workerDepth j ∅ tl γ .discard ℓ
    Ordinal.le_rfl code(True) G $$ [$HD $HK $CF $IFL] with
    %κu ⟨HT, -, HD, HK, Kk, HBk, -, Tk, HR⟩
  · iapply Budget.unit_empty
  have hs : ∀ z, z ∈ (∅ : OblIds).insert κu ↔ z ∈ ({κu} : OblIds) := fun z => by
    rw [OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton]
    exact ⟨fun h => h.resolve_right (fun h => absurd h Iris.Std.LawfulSet.mem_empty), .inl⟩
  ihave HD := Th.carriers_congr hs $$ HD
  ihave HK := Par.kids_congr hs $$ HK
  imod Budget.enter $$ HBk with HGk
  gas_pures
  gas_unit HB : releaseDepth
  lwp_apply TicketLock2.Budgeted.release_spec ℓ j {κu} (.thread j) {κu} tl γ κu code(True) G $$
    [$HD $HB $HK $Kk $Tk $HR $IFL] with ⟨HT, HD, HK⟩
  · ipureintro
    exact Iris.Std.LawfulSet.mem_singleton.2 rfl
  have hD : ∀ z, z ∈ ({κu} : OblIds).erase κu ↔ z ∈ (∅ : OblIds) := fun z => by
    rw [OblIds.mem_erase, Iris.Std.LawfulSet.mem_singleton]
    exact ⟨fun ⟨hz, hz'⟩ => absurd hz' hz, fun hz => absurd hz Iris.Std.LawfulSet.mem_empty⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  iframe HT HD HK

/-- `main` has the specification of the client's main thread: it returns `42` and keeps the
commitment to make a fair lock; the forked worker terminates. -/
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
  imod lockLevel_persist $$ CF with #CF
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
  -- The worker's bill is empty: the fork costs the thread's step only.
  gas_fuel HF
  ihave ∗HF0 := Obl.fuels_empty (B := S.Base) (GF := S.GF) 1
  lwp_fork ∅ $$ []
  · iintro %j HTj HAj HKj HDj
    iapply Sig.glwp_mupd
    lwp_apply worker_spec j tl γ 0 $$ [$HDj $HKj $CF $IFL] with ⟨-, -, HKj⟩
    imod Th.terminate ⊤ j $$ HAj HKj with Hdone
    imodintro
    iapply lwp.liftTerm_of_done $$ Hdone
  have hdiff : ∀ z, z ∈ ({kr} : OblIds) \ ∅ ↔ z ∈ ({kr} : OblIds) := fun z => by
    rw [Iris.Std.LawfulSet.diff_empty]
  ihave HD := Th.carriers_congr hdiff $$ HD
  ihave HK := Par.kids_congr hdiff $$ HK
  gas_pures
  gas_unit HB : acquireDepth
  lwp_apply TicketLock2.Budgeted.acquire_spec L mainDepth i {kr} tl γ .discard 0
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

end Spec

/-! ## Adequacy -/

section Main
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The premise of the main thread at the initial state, from `main_spec`, with the commitments
of `TicketLock2Client.Budgeted`. -/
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
theorem contendedClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := clientSig) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, no thread is ever stuck, and the main
thread, once it has terminated, has returned `42`. -/
theorem contendedClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ r => r = v42) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- In every fair behavior from the initial configuration, the main thread returns `42`, a ticket
lock is made that is starvation free, no thread is ever stuck, and the main thread, once it has
terminated, has returned `42`. -/
theorem contendedClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ ∧ safetyIris 0 (fun _ r => r = v42) τ :=
  Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

end Lantana.HeapLang.Examples.TicketLock2Contended.Budgeted

end
