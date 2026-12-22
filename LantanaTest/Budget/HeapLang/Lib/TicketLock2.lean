/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.TicketLock2
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the starvation-free ticket lock paid by units

* at a variable signature that has the library's three resources: a client with a depth of its
  own above those of the functions it calls, which makes a lock for the resource it holds, takes
  and releases it, from `TicketLock2.Budgeted.init_spec`, `acquire_spec` and `release_spec`; its
  calls are paid by `gas_unit` and applied by `lwp_apply`, and the unlock obligation carries a
  unit of the client's depth whose gas joins the thread's to pay `release`;
* the library closed: a signature that gives the three resources, and the client at it. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.TicketLock2
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock2
open Lantana.HeapLang.TicketLock (IntMap)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Ordinals.Ordinal

/-! ## A client -/

/-- A client that makes a lock, takes it and releases it, and returns `42`. -/
def lockClient : Val := hl_val(λ _,
  let l := v(&init) #();
  v(&acquire) l;
  v(&release) l;
  #42)

/-- The depth of `lockClient`, above those of `init`, `acquire` and `release`. -/
abbrev lockClientDepth : Depth :=
  Depth.above [Budgeted.initDepth, Budgeted.acquireDepth, Budgeted.releaseDepth]

section Client
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The client, from `TicketLock2.Budgeted.init_spec`, `acquire_spec` and `release_spec`, paid by
a unit of its depth at a layer `L` at or above `ℓ + ω` for the level `ℓ` that it chooses for the
lock, for the code `R` of the resource it holds: the unlock obligation carries a unit of the
client's depth, whose gas joins the thread's to pay `release` at `ℓ`. The thread gets its
children and bill back. -/
theorem lockClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (h : ℓ +ₕ ω ≤ L)
    (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L lockClientDepth ∗ thKids i D ∗ P G }}
      hl(v(&lockClient) #()) @ G ; i ; ⊤
    l{{ RET hl_val(#42); thCarriers i D ∗ thKids i D }} := by
  have hℓ : ℓ ≤ L := Ordinal.le_trans (Ordinal.le_self_nadd ℓ ω) h
  lwp_start
  iintro ⟨HD, HB, HK, HR⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold lockClient
  gas_pures
  gas_unit HB : Budgeted.initDepth
  lwp_apply Budgeted.init_spec L ℓ i D G $$ [$HD $HB] with %tl %γ ⟨HT, HD, CF, Hmk⟩
  imod Hmk $$ %⊤ %R [HR] with #IFL
  · rw [Code.Means.pred_eq]
    iexact HR
  gas_pures
  gas_unit HB : Budgeted.acquireDepth
  lwp_apply Budgeted.acquire_spec L lockClientDepth i D tl γ (.own 1) ℓ h R G $$
    [$HD $HB $HK $CF $IFL] with %κu ⟨HT, %hκu, HD, HK, Kk, HBk, CF, Tk, HR⟩
  imod Budget.enter $$ HBk with HGk
  gas_pures
  gas_unit HB : Budgeted.releaseDepth at ℓ
  lwp_apply Budgeted.release_spec ℓ i (D.insert κu) (.thread i) (D.insert κu) tl γ κu R G $$
    [$HD $HB $HK $Kk $Tk $HR $IFL] with ⟨HT, HD, HK⟩
  · ipureintro
    simp
  gas_pures
  lwp_value
  imodintro
  have hD : ∀ z, z ∈ (D.insert κu).erase κu ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu (h ▸ hz), .inr hz⟩⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  iframe HT HD HK

end Client

/-! ## The library closed -/

/-- The signature of the lock: the maps of the tickets' obligations and acknowledgements, over
data in `Type`, go in `ExtRes`, and the level of the lock, over layers, in `ExtRes₁`. -/
abbrev tl2Sig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int OblId IntMap) × GenMap (GhostMapR Int Bool IntMap))
    (ExtRes₁ := GenMap LockLevelR)

/-- The client at the closed signature: an instance of its specification. -/
example := lockClient_spec (S := tl2Sig)

end LantanaTest.Budget.HeapLang.Lib.TicketLock2
