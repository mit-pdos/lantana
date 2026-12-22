/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.TicketLock
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the ticket lock paid by units

* the programs `acquire` and `delete`;
* at a variable signature that has the library's five resources, clients each with a depth of its
  own above those of the functions it calls, whose calls are paid by `gas_unit` and applied by
  `lwp_apply`: a client that takes and releases the lock, from `TicketLock.Budgeted.acquire_spec`
  and `TicketLock.Budgeted.release_spec`, where the unlock obligation carries a unit of the
  client's depth whose gas joins the thread's to pay `release`; a client that makes the lock
  first, from `TicketLock.Budgeted.init_spec`; the codes of a handle, of a lock that cannot be
  deleted and of a lock that protects another lock; the guarantees of formulas that hold locks;
* the library closed: a signature that gives the five resources, and the clients at it;
* starvation freedom, from release progress and a monotone `next`. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.TicketLock
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-- `acquire` takes a ticket and spins on `curr`. -/
example : acquire = hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
    let my := faa(next, #1); (rec loop _ := if !curr = my then #() else loop #()) #()) := rfl

/-- `delete` increments `curr` as `release` does, then frees both cells. -/
example : delete = hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
    curr ← !curr + #1; free(next); free(curr)) := rfl

/-! ## Clients -/

/-- A client that takes the lock and releases it. -/
def lockClient : Val := hl_val(λ tl, v(&acquire) tl; v(&release) tl)

/-- The depth of `lockClient`, above those of `acquire` and `release`. -/
abbrev lockClientDepth : Depth := Depth.above [Budgeted.acquireDepth, Budgeted.releaseDepth]

/-- A client that makes a lock for the resource it holds, then takes and releases it. -/
def newLockClient : Val := hl_val(λ _, let tl := v(&init) #(); v(&lockClient) tl)

/-- The depth of `newLockClient`, above those of `init` and `lockClient`. -/
abbrev newLockClientDepth : Depth := Depth.above [Budgeted.initDepth, lockClientDepth]

section Client
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]

/-- The client, from `TicketLock.Budgeted.acquire_spec` and `TicketLock.Budgeted.release_spec`,
paid by a unit of its depth at a layer `L` above the lock's level `ℓ`: the unlock obligation
carries a unit of the client's depth, whose gas joins the thread's to pay `release` from the bill
that holds it, at `ℓ`. The thread gets its children and bill back. -/
theorem lockClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L lockClientDepth ∗ thKids i D ∗
        (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗ isFairLock tl γ R }}
      hl(v(&lockClient) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ }} := by
  lwp_start
  iintro ⟨HD, HB, HK, AL, CF, #IFL⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold lockClient
  gas_pures
  gas_unit HB : Budgeted.acquireDepth
  lwp_apply Budgeted.acquire_spec L lockClientDepth i D tl γ dq₁ dq₂ ℓ h R G $$
    [$HD $HB $HK $AL $CF $IFL] with %κu ⟨HT, %hκu, HD, HK, Kk, HBk, AL, CF, Tk, HR⟩
  imod Budget.enter $$ HBk with HGk
  gas_pures
  gas_unit HB : Budgeted.releaseDepth at ℓ
  lwp_apply Budgeted.release_spec ℓ i (D.insert κu) (.thread i) (D.insert κu) tl γ dq₁ κu R G $$
    [$HD $HB $HK $Kk $Tk $HR $AL $IFL] with ⟨HT, HD, HK, AL⟩
  · ipureintro
    simp
  have hD : ∀ z, z ∈ (D.insert κu).erase κu ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu (h ▸ hz), .inr hz⟩⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  iframe HT HD HK AL CF

/-- The client, from `TicketLock.Budgeted.init_spec` and `lockClient_spec`, paid by a unit of its
depth at a layer `L` above the level `ℓ` that it chooses for the lock, for the code `R` of the
resource. -/
theorem newLockClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (h : ℓ < L)
    (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L newLockClientDepth ∗ thKids i D ∗ P G }}
      hl(v(&newLockClient) #()) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D }} := by
  lwp_start
  iintro ⟨HD, HB, HK, HR⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold newLockClient
  gas_pures
  gas_unit HB : Budgeted.initDepth
  lwp_apply Budgeted.init_spec L ℓ i D G $$ [$HD $HB] with %tl %γ ⟨HT, HD, AL, CF, Hmk⟩
  imod Hmk $$ %⊤ %R [HR] with #IFL
  · rw [Code.Means.pred_eq]
    iexact HR
  gas_pures
  gas_unit HB : lockClientDepth
  lwp_apply lockClient_spec L i D tl γ (.own 1) (.own 1) ℓ h R G $$
    [$HD $HB $HK $AL $CF $IFL] with ⟨HT, HD, HK, -, -⟩
  iapply HΦ
  iframe HT HD HK

/-! ## Codes and guarantees -/

/-- A handle is a code. -/
example (tl : Val) (γ : TicketLockName) (R : S.Code) :
    HasCode S.level (isFairLock tl γ R) :=
  inferInstance

/-- A lock that protects another lock. -/
example (tl tl' : Val) (γ γ' : TicketLockName) (R : S.Code) :
    HasCode S.level (isFairLock tl γ code(isFairLock tl' γ' R)) :=
  inferInstance

/-- The handle of a lock that cannot be deleted, protecting a cell. -/
example (tl : Val) (γ : TicketLockName) (l : Loc) (v : Val) :
    HasCode S.level (isFairLockAlive tl γ code(l ↦ v)) :=
  inferInstance

/-- Two locks: the guarantee of each handle, inferred through the separating conjunction. -/
example (tl tl' : Val) (γ γ' : TicketLockName) (R R' : S.Code) :
    ⊢ iprop(isFairLock tl γ R ∗ isFairLock tl' γ' R') ⊨ₜ[2]
      (fairLockTrSpec tl ∧ₜ fairLockTrSpec tl') :=
  IntoGuarAt.into_guar

/-- A lock in an invariant: its guarantee holds at every time. -/
example (N : Namespace) (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ S.alwaysI 2 N code(isFairLock tl γ R) ⊨ₜ[3] □ₜ fairLockTrSpec tl :=
  GuarOfAt.guar_of

end Client

/-! ## The library closed -/

/-- The signature of the ticket lock: the components over data in `Type 1` (`TicketInfo` holds
a layer and a measure, `LockLevelR` is over layers) go in `ExtRes₁`. -/
abbrev tlSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int (Option OblId) IntMap) × GenMap (GhostVarR Int) ×
      GenMap (GhostVarR Unit))
    (ExtRes₁ := GenMap (GhostMapR Int TicketInfo IntMap) × GenMap LockLevelR)

example : GhostMapIn Int TicketInfo IntMap tlSig.Base := inferInstance
example : GhostMapIn Int (Option OblId) IntMap tlSig.Base := inferInstance
example : Component (GenMap (GhostVarR Int)) tlSig.Base := inferInstance
example : Component (GenMap LockLevelR) tlSig.Base := inferInstance
example : Component (GenMap (GhostVarR Unit)) tlSig.Base := inferInstance

/-- The clients at the closed signature: instances of their specifications. -/
example := lockClient_spec (S := tlSig)
example := newLockClient_spec (S := tlSig)

/-! ## Starvation freedom -/

/-- A lock that cannot be deleted makes progress, and with a monotone `next` every pending
ticket is served. -/
example (tl : Val) (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ)
    (hmon : ∀ next curr : Loc, tl = vLock next curr → nextMonotone next τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ starvationFree next curr τ := by
  obtain ⟨next, curr, htl, hrp⟩ := aliveFairLock_releaseProgress tl τ h
  exact ⟨next, curr, htl, releaseProgress_starvationFree next curr τ hrp (hmon next curr htl)⟩

end LantanaTest.Budget.HeapLang.Lib.TicketLock
