/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock2
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the starvation-free ticket lock

* the program `release`;
* at a variable signature that has the library's three resources: a client that makes a lock for
  the resource it holds, takes and releases it, from `init_spec`, `acquire_spec` and
  `release_spec`; the codes of the handles and of a lock that protects another lock; the
  guarantees of formulas that hold locks and tokens, inferred from the instances of the handles;
* the library closed: a signature that gives the three resources, and the client at it;
* starvation freedom, from the guarantee of a lock. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.TicketLock2
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock2
open Lantana.HeapLang.TicketLock (IntMap starvationFree vLock)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `release` increments the ticket being served. -/
example : release = hl_val(λ lnc, let curr := snd(lnc); curr ← !curr + #1) := rfl

/-! ## A client -/

/-- A client that makes a lock, takes it and releases it, and returns `42`. -/
def lockClient : Val := hl_val(λ _,
  let l := v(&init) #();
  v(&acquire) l;
  v(&release) l;
  #42)

section Client
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The client, from `init_spec`, `acquire_spec` and `release_spec`: the lock is made at the
level `ℓ` the client chooses, for the code `R` of the resource it holds; the thread gets its
children and bill back. Its own steps are paid by `4` more units of fuel for each obligation of
the bill, before `acquire` and after it, where the bill holds the unlock obligation too. -/
theorem lockClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer)
    (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g (ℓ +ₕ aleph) μ) ∗ thKids i D ∗ P G }}
      hl(v(&lockClient) #()) @ G ; i ; ⊤
    l{{ RET hl_val(#42); thCarriers i D ∗ thKids i D }} := by
  obtain ⟨μi, hinit⟩ := init_spec (S := S)
  obtain ⟨μa, hacq⟩ := acquire_spec (S := S)
  obtain ⟨μr, hrel⟩ := release_spec (S := S)
  refine ⟨4 + μi + μa + (4 + μr), fun i D ℓ R P _ G => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HK, HR⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsr⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsa⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fsi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsi with Fsi
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsr with Fsr
  unfold lockClient
  lwp_pures
  lwp_apply hinit ℓ i D G $$ [$HD $Fsi] with %tl %γ ⟨HT, HD, CF, Hmk⟩
  imod Hmk $$ %⊤ %R [HR] with #IFL
  · rw [Code.Means.pred_eq]
    iexact HR
  lwp_pures
  lwp_apply hacq (4 + μr) i D tl γ (.own 1) ℓ R G $$ [$HD $Fsa $HK $CF $IFL] with
    %κu ⟨HT, %hκu, HD, HK, Kk, Fk, CF, Tk, HR⟩
  imod Obl.fuel_layer_mono κu (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fk with Fk
  ihave Fs := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 (4 + μr)) hκu).2 $$ [Fk Fsr]
  · iframe Fk Fsr
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fsr⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  lwp_pures
  lwp_apply hrel i (D.insert κu) (.thread i) (D.insert κu) tl γ κu R G $$
    [$HD $Fsr $HK $Kk $Tk $HR $IFL] with ⟨HT, HD, HK⟩
  · ipureintro
    simp
  ihave HF := Obl.fuels_erase κu _ _ $$ HF
  lwp_pures
  lwp_value
  imodintro
  have hD : ∀ z, z ∈ (D.insert κu).erase κu ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu (h ▸ hz), .inr hz⟩⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  iframe HT HD HK

/-! ## Codes and guarantees -/

/-- A handle is a code. -/
example (tl : Val) (γ : TicketLockName) (R : S.Code) : HasCode S.level (isFairLock tl γ R) :=
  inferInstance

/-- A lock token is a code. -/
example (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) :
    HasCode S.level (lockToken tl γ κu R) :=
  inferInstance

/-- A lock that protects a points-to. -/
example (tl : Val) (γ : TicketLockName) (l : Loc) (v : Val) :
    HasCode S.level (isFairLock tl γ code(l ↦ v)) :=
  inferInstance

/-- A lock that protects another lock. -/
example (tl tl' : Val) (γ γ' : TicketLockName) (R : S.Code) :
    HasCode S.level (isFairLock tl γ code(isFairLock tl' γ' R)) :=
  inferInstance

/-- Two locks: the guarantee of each handle, inferred through the separating conjunction. -/
example (tl tl' : Val) (γ γ' : TicketLockName) (R R' : S.Code) :
    ⊢ iprop(isFairLock tl γ R ∗ isFairLock tl' γ' R') ⊨ₜ[2]
      (fairLockTrSpec tl ∧ₜ fairLockTrSpec tl') :=
  GuarOfAt.guar_of

/-- A lock in an invariant: its guarantee holds at every time. -/
example (N : Namespace) (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ S.alwaysI 2 N code(isFairLock tl γ R) ⊨ₜ[3] □ₜ fairLockTrSpec tl :=
  GuarOfAt.guar_of

/-- A lock and the token of its holder. -/
example (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) :
    ⊢ iprop(isFairLock tl γ R ∗ lockToken tl γ κu R) ⊨ₜ[2]
      (fairLockTrSpec tl ∧ₜ lockTokenTrSpec tl) :=
  GuarOfAt.guar_of

end Client

/-! ## The library closed -/

/-- The signature of the lock: the maps of the tickets' obligations and acknowledgements, over
data in `Type`, go in `ExtRes`, and the level of the lock, over layers, in `ExtRes₁`. -/
abbrev tl2Sig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int OblId IntMap) × GenMap (GhostMapR Int Bool IntMap))
    (ExtRes₁ := GenMap LockLevelR)

example : GhostMapIn Int OblId IntMap tl2Sig.Base := inferInstance
example : GhostMapIn Int Bool IntMap tl2Sig.Base := inferInstance
example : Component (GenMap LockLevelR) tl2Sig.Base := inferInstance

/-- The client at the closed signature: an instance of its specification. -/
example := lockClient_spec (S := tl2Sig)

/-! ## Starvation freedom -/

/-- From the guarantee of a lock: every pending ticket is served. -/
example (tl : Val) (τ : Trace (EventCfg Exp State Empty)) (h : fairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ starvationFree next curr τ := by
  obtain ⟨next, curr, htl, h⟩ := fairLock_starvationFree tl τ h
  exact ⟨next, curr, htl, h⟩

/-- From the guarantee of a token: its holder releases the lock. -/
example (tl : Val) (τ : Trace (EventCfg Exp State Empty)) (h : lockTokenTrSpec tl τ) :
    lockTokenTr tl τ :=
  lockToken_releases tl τ h

end LantanaTest.HeapLang.Lib.TicketLock2
