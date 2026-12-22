/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock2
public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Standard

/-! # A client of the starvation-free ticket lock

The program `main`: the main thread makes a ticket lock, takes it, releases it and returns `42`.
Besides termination, its adequacy theorem gives the starvation freedom of the lock, from the
lock's guarantee, through a commitment: the main thread commits to making a fair lock, which it
keeps right after `init`. Its obligations are at the layer `aleph`, above the lock's waiting at
`ω`.

## Main statements
`main_spec`, `pre_of_spec`, `main_pre`, `clientSig`, `ticketLockClient_adequacy`,
`ticketLockClient_safety_adequacy`, `ticketLockClient_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Client
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock2 (TicketLockName isFairLock aleph fairLockTrSpec
  fairLock_starvationFree)
open Lantana.HeapLang.TicketLock (IntMap starvationFree)
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- `λ _, let l := init (); acquire l; release l; 42`. -/
def main : Val :=
  hl_val(λ _,
    let l := v(&TicketLock2.init) #();
    v(&TicketLock2.acquire) l;
    v(&TicketLock2.release) l;
    #42)

/-- The value `42`. -/
abbrev v42 : Val := hl_val(#42)

/-- The namespace of the main thread's commitment to return. -/
abbrev returnN : Namespace := nroot.@"tl_client_ret"

/-- The namespace of the main thread's commitment to make a fair lock. -/
abbrev lockN : Namespace := nroot.@"tl_client_lock"

/-! ## The specification -/

section Spec
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- What the main thread commits to: a fair lock exists. -/
abbrev someFairLock : S.Code := code(∃ (tl : Val) (γ : TicketLockName), isFairLock tl γ code(True))

/-- `main` returns `42` and keeps the commitment `kc` to make a fair lock. Its steps are paid by
the bill `{kr, kc}` of the thread, whose children they are, with the fuel `μ` of each at the layer
`aleph`; `kr` stays a child of the thread. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g aleph μ) ∗
        thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI 2 lockN kc 1 someFairLock }}
      hl(v(&main) #()) @ i
    l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }} := by
  obtain ⟨μi, hinit⟩ := TicketLock2.init_spec (S := S)
  obtain ⟨μa, hacq⟩ := TicketLock2.acquire_spec (S := S)
  obtain ⟨μr, hrel⟩ := TicketLock2.release_spec (S := S)
  refine ⟨4 + μi + μa + (4 + μr), fun i kr kc => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HK, %hne, Hkc, Hfc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsr⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsa⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fsi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsi with Fsi
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsr with Fsr
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0 +ₕ aleph) _ (by rw [Ordinals.Ordinal.zero_nadd]) $$ Fsa
    with Fsa
  unfold main
  lwp_pures
  lwp_apply hinit 0 i {kr, kc} G $$ [$HD $Fsi] with %tl %γ ⟨HT, HD, CF, Hmk⟩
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
  ihave HF := Obl.fuels_subset _ hsub $$ HF
  ihave Fsa := BigSepS.bigSepS_subseteq hsub $$ Fsa
  ihave Fsr := BigSepS.bigSepS_subseteq hsub $$ Fsr
  lwp_pures
  lwp_apply hacq (4 + μr) i {kr} tl γ (.own 1) 0 code(True) G $$ [$HD $Fsa $HK $CF $IFL] with
    %κu ⟨HT, %hκu, HD, HK, Kk, Fk, -, Tk, HR⟩
  imod Obl.fuel_layer_mono κu (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fk with Fk
  ihave Fsr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 (4 + μr)) hκu).2 $$ [Fk Fsr]
  · iframe Fk Fsr
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fsr with ⟨HF, Fsr⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  lwp_pures
  lwp_apply hrel i (({kr} : OblIds).insert κu) (.thread i) (({kr} : OblIds).insert κu) tl γ κu
    code(True) G $$ [$HD $Fsr $HK $Kk $Tk $HR $IFL] with ⟨HT, HD, HK⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  ihave HF := Obl.fuels_erase κu _ _ $$ HF
  lwp_pures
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
finallys, with its bill, their fuel `μ` and its children. -/
def mainRes (i : ThreadId) (μ : Measure) : S.iProp :=
  iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v42 @ i) ∗
    finallyI 2 lockN kc 1 someFairLock ∗
    (thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g aleph μ) ∗
      thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅))

end Spec

/-! ## The runs and the guarantee -/

/-- The main thread `i` returns `42`, and a ticket lock is made that is starvation free. -/
def clientSpec (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v42)) ∧ₜ
    ◇ₜ (∃ₜ (next : Loc) (curr : Loc), starvationFree next curr)

/-- What the commitments guarantee: eventually the main thread has returned `42`, and eventually
a fair lock exists; the obligations and the resources do not show. -/
def gMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v42)) ∧ₜ ◇ₜ (∃ₜ tl : Val, fairLockTrSpec tl) ∧ₜ
    ⌜True⌝ₜ

/-- The lock's guarantee gives its starvation freedom. -/
theorem gMain_external_subset (i : ThreadId) : gMain i ⊆ clientSpec i := by
  rintro τ ⟨hr, ⟨m, hm, ⟨tl, htl⟩, hb⟩, -⟩
  obtain ⟨next, curr, -, hsf⟩ := fairLock_starvationFree tl _ htl
  exact ⟨hr, m, hm, ⟨next, curr, hsf⟩, hb⟩

section Guarantee
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- Checked at the level above the finallys, the lock's guarantee at the level of the content of
its finally. -/
theorem guar_mainRes (i : ThreadId) (μ : Measure) : ⊢ mainRes (S := S) i μ ⊨ₜ[3] gMain i := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

section Main
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The premise of the main thread at the initial state, for a program `e` with the
specification of `main`: the commitments are allocated as finallys, their resource guarantees the
property of the runs, and from it the main thread runs `e`, keeps both commitments and terminates
with `42`. -/
theorem pre_of_spec {e : Exp} (h : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g aleph μ) ∗
        thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI 2 lockN kc 1 someFairLock }}
      e @ i
    l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }}) :
    threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] clientSpec 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP e @ 0 {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }}) := by
  obtain ⟨μ, hmain⟩ := h
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ aleph μ $$ [] HK HD with
    ⟨%kc, -, HK, HD, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %2 %lockN %someFairLock with Hfc
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ aleph μ $$ [] HK HD with
    ⟨%kr, %hkr, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v42 @ 0) with Hfr
  have hne : kr ≠ kc := fun h => hkr (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists 3, mainRes 0 μ
  isplitr
  · iapply guarAt_weaken (gMain_external_subset 0)
    iapply guar_mainRes
  unfold mainRes
  isplitl [Hfr Hfc HD Fkc Fkr HK Hkr Hkc]
  · iexists kr, kc
    iframe Hfr Hfc HD HK Hkr Hkc
    isplitl
    · iapply (OblIds.bigSepS_insert hkr).2
      iframe Fkr
      iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g aleph μ)).2 $$ Fkc
    ipureintro
    exact hne
  iintro ⟨%kr, %kc, Hfr, Hfc, HD, HF, HK, %hne, Hkr, Hkc⟩
  imodintro
  iapply Sig.glwp_mupd
  iapply hmain 0 kr kc [] $$ [$HT $HD $HF $HK $Hkc $Hfc]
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

/-! ## The closing signature -/

/-- The signature of the lock: the maps of the tickets' obligations and acknowledgements, over
data in `Type`, go in `ExtRes`, and the level of the lock, over layers, in `ExtRes₁`. -/
abbrev clientSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int OblId IntMap) × GenMap (GhostMapR Int Bool IntMap))
    (ExtRes₁ := GenMap LockLevelR)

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

end Lantana.HeapLang.Examples.TicketLock2Client

end
