/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.TicketLockMono
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the ticket lock with a monotone `next`, paid by units

* at a variable signature that has the resources of `TicketLock` and the monotone integers: a
  client with a depth of its own above those of the functions it calls, which makes a lock, takes
  and releases it, takes it again and deletes it, from `TicketLockMono.Budgeted.init_spec`,
  `acquire_spec`, `release_spec` and `delete_spec`; its calls are paid by `gas_unit` and applied
  by `lwp_apply`, and each unlock obligation carries a unit of the client's depth whose gas joins
  the thread's to pay `release` or `delete`;
* the library closed: a signature that gives the six resources, and the client at it. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.TicketLockMono
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLockMono
open Lantana.HeapLang.TicketLock (IntMap TicketInfo init acquire release delete)
open Lantana.HeapLang.TicketLock.Budgeted (initDepth acquireDepth releaseDepth deleteDepth)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-! ## A client -/

/-- A client that makes a lock, takes and releases it, takes it again and deletes it. -/
def monoClient : Val := hl_val(λ _,
  let tl := v(&init) #();
  v(&acquire) tl;
  v(&release) tl;
  v(&acquire) tl;
  v(&delete) tl)

/-- The depth of `monoClient`, above those of `init`, `acquire`, `release` and `delete`. -/
abbrev monoClientDepth : Depth := Depth.above [initDepth, acquireDepth, releaseDepth, deleteDepth]

section Client
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap MonoNat) S.Base]

/-- The client, paid by a unit of its depth at a layer `L` above the level `ℓ` that it chooses for
the lock, for the code `R` of the resource the thread holds, which comes back when the lock is
deleted: each unlock obligation carries a unit of the client's depth, whose gas joins the
thread's to pay `release` or `delete` at `ℓ`. -/
theorem monoClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (h : ℓ < L)
    (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L monoClientDepth ∗ thKids i D ∗ P G }}
      hl(v(&monoClient) #()) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ P G }} := by
  lwp_start
  iintro ⟨HD, HB, HK, HR⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold monoClient
  gas_pures
  gas_unit HB : initDepth
  lwp_apply Budgeted.init_spec L ℓ i D G $$ [$HD $HB] with %tl %γ ⟨HT, HD, AL, CF, Hmk⟩
  imod Hmk $$ %⊤ %R [HR] with #IFL
  · rw [Code.Means.pred_eq]
    iexact HR
  gas_pures
  gas_unit HB : acquireDepth
  lwp_apply Budgeted.acquire_spec L monoClientDepth i D tl γ (.own 1) (.own 1) ℓ h R G $$
    [$HD $HB $HK $AL $CF $IFL] with %κu ⟨HT, %hκu, HD, HK, Kk, HBk, AL, CF, Tk, HR⟩
  imod Budget.enter $$ HBk with HGk
  gas_pures
  gas_unit HB : releaseDepth at ℓ
  lwp_apply Budgeted.release_spec ℓ i (D.insert κu) (.thread i) (D.insert κu) tl γ (.own 1) κu R
    G $$ [$HD $HB $HK $Kk $Tk $HR $AL $IFL] with ⟨HT, HD, HK, AL⟩
  · ipureintro
    simp
  have hD : ∀ z, z ∈ (D.insert κu).erase κu ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu (h ▸ hz), .inr hz⟩⟩
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  gas_pures
  gas_unit HB : acquireDepth
  lwp_apply Budgeted.acquire_spec L monoClientDepth i D tl γ (.own 1) (.own 1) ℓ h R G $$
    [$HD $HB $HK $AL $CF $IFL] with %κu' ⟨HT, %hκu', HD, HK, Kk, HBk, AL, -, Tk, HR⟩
  imod Budget.enter $$ HBk with HGk'
  gas_pures
  gas_unit HB : deleteDepth at ℓ
  lwp_apply Budgeted.delete_spec ℓ i (D.insert κu') (.thread i) (D.insert κu') tl γ κu' R G $$
    [$HD $HB $HK $Kk $Tk $HR $AL $IFL] with ⟨HT, HD, HK, HR⟩
  · ipureintro
    simp
  have hD' : ∀ z, z ∈ (D.insert κu').erase κu' ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu' (h ▸ hz), .inr hz⟩⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD' $$ HD
  ihave HK := Par.kids_congr hD' $$ HK
  iframe HT HD HK HR

end Client

/-! ## The library closed -/

/-- The signature of the lock: that of `TicketLock`, with the monotone natural numbers, over data
in `Type`, in `ExtRes`. -/
abbrev tlmSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int (Option OblId) IntMap) × GenMap (GhostVarR Int) ×
      GenMap (GhostVarR Unit) × GenMap MonoNat)
    (ExtRes₁ := GenMap (GhostMapR Int TicketInfo IntMap) × GenMap LockLevelR)

/-- The client at the closed signature: an instance of its specification. -/
example := monoClient_spec (S := tlmSig)

end LantanaTest.Budget.HeapLang.Lib.TicketLockMono
