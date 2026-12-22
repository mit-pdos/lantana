/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLockMono
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the ticket lock with a monotone `next`

* the ghost names, which extend those of `TicketLock`;
* at a variable signature that has the resources of `TicketLock` and the monotone integers: a
  client that makes a lock, takes and releases it, takes it again and deletes it, from
  `init_spec`, `acquire_spec`, `release_spec` and `delete_spec`; a registration of the mono cell
  held across `acquire`; the codes of the registration and of the handles; the guarantees of the
  registration and of the handles;
* the library closed: a signature that gives the six resources, and the client at it;
* starvation freedom of a lock that cannot be deleted, with no hypothesis about `next`. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.TicketLockMono
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLockMono
open Lantana.HeapLang.TicketLock (IntMap TicketInfo vLock init acquire release delete lockToken
  starvationFree)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-- The ghost names extend those of `TicketLock`, whose ghost state is reused through the
coercion. -/
example (γ : TicketLockName) : (γ : TicketLock.TicketLockName).γa = γ.γa := rfl

/-! ## A client -/

/-- A client that makes a lock, takes and releases it, takes it again and deletes it. -/
def monoClient : Val := hl_val(λ _,
  let tl := v(&init) #();
  v(&acquire) tl;
  v(&release) tl;
  v(&acquire) tl;
  v(&delete) tl)

section Client
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap MonoNat) S.Base]

/-- The client: the lock is made at the level `ℓ` for the code `R` of the resource the thread
holds, which comes back when the lock is deleted. -/
theorem monoClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer)
    (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ thKids i D ∗ P G }}
      hl(v(&monoClient) #()) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ P G }} := by
  obtain ⟨μi, hinit⟩ := init_spec (S := S)
  obtain ⟨μa, hacq⟩ := acquire_spec (S := S)
  obtain ⟨μr, hrel⟩ := release_spec (S := S)
  obtain ⟨μd, hdel⟩ := delete_spec (S := S)
  refine ⟨4 + μi + μa + μa + (8 + μr) + (4 + μd), fun i D ℓ R P _ G => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HK, HR⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsd⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsr⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsa'⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fsa⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fsi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsi with Fsi
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsr with Fsr
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fsd with Fsd
  unfold monoClient
  lwp_pures
  lwp_apply hinit ℓ i D G $$ [$HD $Fsi] with %tl %γ ⟨HT, HD, AL, CF, Hmk⟩
  imod Hmk $$ %⊤ %R [HR] with #IFL
  · rw [Code.Means.pred_eq]
    iexact HR
  lwp_pures
  lwp_apply hacq (8 + μr) i D tl γ (.own 1) (.own 1) ℓ R G $$ [$HD $Fsa $HK $AL $CF $IFL] with
    %κu ⟨HT, %hκu, HD, HK, Kk, Fk, AL, CF, Tk, HR⟩
  imod Obl.fuel_layer_mono κu (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fk with Fk
  ihave Fsr := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 (8 + μr)) hκu).2 $$ [Fk Fsr]
  · iframe Fk Fsr
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fsr with ⟨HF, Fsr⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  lwp_pures
  lwp_apply hrel i (D.insert κu) (.thread i) (D.insert κu) tl γ (.own 1) κu R G $$
    [$HD $Fsr $HK $Kk $Tk $HR $AL $IFL] with ⟨HT, HD, HK, AL⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  have hD : ∀ z, z ∈ (D.insert κu).erase κu ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu (h ▸ hz), .inr hz⟩⟩
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  ihave HF := Obl.fuels_erase κu _ _ $$ HF
  ihave HF := Obl.fuels_subset _ (fun z hz => (hD z).2 hz) $$ HF
  lwp_pures
  lwp_apply hacq (4 + μd) i D tl γ (.own 1) (.own 1) ℓ R G $$ [$HD $Fsa' $HK $AL $CF $IFL]
    with %κu' ⟨HT, %hκu', HD, HK, Kk, Fk, AL, -, Tk, HR⟩
  imod Obl.fuel_layer_mono κu' (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fk with Fk
  ihave Fsd := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 (4 + μd)) hκu').2 $$ [Fk Fsd]
  · iframe Fk Fsd
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fsd with ⟨HF, Fsd⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  lwp_pures
  lwp_apply hdel i (D.insert κu') (.thread i) (D.insert κu') tl γ κu' R G $$
    [$HD $Fsd $HK $Kk $Tk $HR $AL $IFL] with ⟨HT, HD, HK, HR⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  have hD' : ∀ z, z ∈ (D.insert κu').erase κu' ↔ z ∈ D := fun z => by
    rw [OblIds.mem_erase, OblIds.mem_insert]
    exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hκu' (h ▸ hz), .inr hz⟩⟩
  iapply HΦ
  ihave HD := Th.carriers_congr hD' $$ HD
  ihave HK := Par.kids_congr hD' $$ HK
  iframe HT HD HK HR

/-- A registration of the mono cell held across `acquire`: it is persistent. -/
example : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (tl : Val) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know)
    (next : Loc) (v : Int),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ thKids i D ∗
        (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗ isFairLock tl γ R ∗ nextGe γ.γm next v }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); lockToken γ κu ∗ P G ∗ nextGe γ.γm next v }} := by
  obtain ⟨μa, hacq⟩ := acquire_spec (S := S)
  refine ⟨μa, fun i D tl γ dq₁ dq₂ ℓ R P _ G next v => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HK, AL, CF, IFL, #NG⟩ HΦ
  lwp_apply hacq 0 i D tl γ dq₁ dq₂ ℓ R G $$ [$HD $Fs $HK $AL $CF $IFL] with
    %κu ⟨HT, -, -, -, -, -, -, -, Tk, HR⟩
  iapply HΦ $$ %κu
  iframe HT Tk HR NG

/-! ## Codes and guarantees -/

/-- The registration of the mono cell is a code. -/
example (γm : GName) (next : Loc) (v : Int) : HasCode S.level (nextGe (S := S) γm next v) :=
  inferInstance

/-- A lock that cannot be deleted, protecting a points-to, is a code. -/
example (tl : Val) (γ : TicketLockName) (l : Loc) (v : Val) :
    HasCode S.level (isFairLockAlive (S := S) tl γ code(l ↦ v)) :=
  inferInstance

/-- The registration guarantees its reading from then on, at the level above the cell. -/
example (γm : GName) (next : Loc) (v : Int) :
    ⊢ nextGe (S := S) γm next v ⊨ₜ[1] □ₜ nextGeTrSpec next v :=
  GuarOfAt.guar_of

/-- A lock and a registration of its mono cell: the guarantee of each, inferred through the
separating conjunction. -/
example (tl : Val) (γ : TicketLockName) (R : S.Code) (next : Loc) (v : Int) :
    ⊢ iprop(isFairLockAlive tl γ R ∗ nextGe γ.γm next v) ⊨ₜ[2]
      (aliveFairLockTrSpec tl ∧ₜ □ₜ nextGeTrSpec next v) :=
  IntoGuarAt.into_guar

/-- A lock in an invariant: its guarantee holds at every time. -/
example (N : Namespace) (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ S.alwaysI 2 N code(isFairLock tl γ R) ⊨ₜ[3] □ₜ fairLockTrSpec tl :=
  GuarOfAt.guar_of

end Client

/-! ## The library closed -/

/-- The signature of the lock: that of `TicketLock`, with the monotone natural numbers, over data
in `Type`, in `ExtRes`. -/
abbrev tlmSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int (Option OblId) IntMap) × GenMap (GhostVarR Int) ×
      GenMap (GhostVarR Unit) × GenMap MonoNat)
    (ExtRes₁ := GenMap (GhostMapR Int TicketInfo IntMap) × GenMap LockLevelR)

example : GhostMapIn Int TicketInfo IntMap tlmSig.Base := inferInstance
example : GhostMapIn Int (Option OblId) IntMap tlmSig.Base := inferInstance
example : Component (GenMap (GhostVarR Int)) tlmSig.Base := inferInstance
example : Component (GenMap LockLevelR) tlmSig.Base := inferInstance
example : Component (GenMap (GhostVarR Unit)) tlmSig.Base := inferInstance
example : Component (GenMap MonoNat) tlmSig.Base := inferInstance

/-- The client at the closed signature: an instance of its specification. -/
example := monoClient_spec (S := tlmSig)

/-! ## Starvation freedom -/

/-- A lock that cannot be deleted is starvation free, with no hypothesis about `next`. -/
example (tl : Val) (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ starvationFree next curr τ :=
  aliveFairLock_starvationFree tl τ h

end LantanaTest.HeapLang.Lib.TicketLockMono
