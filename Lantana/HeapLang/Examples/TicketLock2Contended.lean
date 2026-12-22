/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2Client

/-! # A contended client of the starvation-free ticket lock

The program `main`: the main thread makes a ticket lock, forks a worker that takes and releases
it, takes and releases it itself, and returns `42`; it commits to making a fair lock, as in
`TicketLock2Client`, whose commitments, guarantee and closing signature it shares. Whichever
thread calls `acquire` second waits inside the operation for the other's `release`: the obligation
it waits on, the holder's unlock obligation, does not occur in the client. The main thread lends
the worker the handle and the level of the lock, persisted (`lockLevel_persist`).

## Main statements
`worker_spec`, `main_spec`, `main_pre`, `contendedClient_adequacy`,
`contendedClient_safety_adequacy`, `contendedClient_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2Contended
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock2 (TicketLockName isFairLock aleph)
open Lantana.HeapLang.TicketLock (IntMap)
open Lantana.HeapLang.Examples.TicketLock2Client (v42 lockN someFairLock clientSpec σ0 clientSig
  pre_of_spec)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- The forked thread at the lock `tl`: `acquire tl; release tl`. -/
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

/-! ## The specifications -/

section Spec
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The worker, with the lock's handle and its persisted level: its bill is empty before
`acquire`, and the unlock obligation pays the rest. -/
theorem worker_spec : ∀ (j : ThreadId) (tl : Val) (γ : TicketLockName) (ℓ : Layer),
    l{{ thCarriers j ∅ ∗ thKids j ∅ ∗ lockLevel γ.γc .discard ℓ ∗ isFairLock tl γ code(True) }}
      (worker tl) @ j
    l{{ RET hl_val(#()); thCarriers j ∅ ∗ thKids j ∅ }} := by
  obtain ⟨μa, hacq⟩ := TicketLock2.acquire_spec (S := S)
  obtain ⟨μr, hrel⟩ := TicketLock2.release_spec (S := S)
  intro j tl γ ℓ
  lwp_start
  iintro ⟨HD, HK, #CF, #IFL⟩ HΦ
  unfold worker
  lwp_apply hacq (4 + μr) j ∅ tl γ .discard ℓ code(True) G $$ [$HD $HK $CF $IFL] with
    %κu ⟨HT, %hκu, HD, HK, Kk, Fk, -, Tk, HR⟩
  · iapply BigSepS.bigSepS_empty.2
  imod Obl.fuel_layer_mono κu (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fk with Fk
  ihave Fsr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 (4 + μr)) hκu).2 $$ [Fk]
  · iframe Fk
    iapply BigSepS.bigSepS_empty.2
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fsr with ⟨HF, Fsr⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  lwp_pures
  lwp_apply hrel j ((∅ : OblIds).insert κu) (.thread j) ((∅ : OblIds).insert κu) tl γ κu
    code(True) G $$ [$HD $Fsr $HK $Kk $Tk $HR $IFL] with ⟨HT, HD, HK⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  have hD : ∀ z, z ∈ ((∅ : OblIds).insert κu).erase κu ↔ z ∈ (∅ : OblIds) := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => absurd hz Iris.Std.LawfulSet.mem_empty⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  iframe HT HD HK

/-- `main` returns `42` and keeps the commitment `kc` to make a fair lock, as in
`TicketLock2Client.main_spec`; the forked worker terminates. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g aleph μ) ∗
        thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI 2 lockN kc 1 someFairLock }}
      hl(v(&main) #()) @ i
    l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }} := by
  obtain ⟨μi, hinit⟩ := TicketLock2.init_spec (S := S)
  obtain ⟨μa, hacq⟩ := TicketLock2.acquire_spec (S := S)
  obtain ⟨μr, hrel⟩ := TicketLock2.release_spec (S := S)
  refine ⟨8 + μi + μa + (4 + μr), fun i kr kc => ?_⟩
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
  ihave HF := Obl.fuels_subset _ hsub $$ HF
  ihave Fsa := BigSepS.bigSepS_subseteq hsub $$ Fsa
  ihave Fsr := BigSepS.bigSepS_subseteq hsub $$ Fsr
  lwp_pures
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
  lwp_pures
  lwp_apply hacq (4 + μr) i {kr} tl γ .discard 0 code(True) G $$ [$HD $Fsa $HK $CF $IFL] with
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

end Spec

/-! ## Adequacy -/

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

section Main
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The premise of the main thread at the initial state, from `main_spec`, with the commitments
of `TicketLock2Client`. -/
theorem main_pre :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] clientSpec 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }}) :=
  pre_of_spec main_spec

end Main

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
    safetyIris 0 (fun _ w => w = v42) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- In every fair behavior from the initial configuration, the main thread returns `42`, a ticket
lock is made that is starvation free, no thread is ever stuck, and the main thread, once it has
terminated, has returned `42`. -/
theorem contendedClient_liveness_safety (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    clientSpec 0 τ ∧ safetyIris 0 (fun _ w => w = v42) τ :=
  Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

end Lantana.HeapLang.Examples.TicketLock2Contended

end
