/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagSpec

/-! # Tests of the specification of a flag

* a client of `set` and a client of `wait`, proved once over any `F : FlagSpec S flagTr tokenTr`
  and instantiated at the flag and at the stable flag, where they read as clients of each;
* the guarantee of the handle over any flag, at the level above the handle's;
* the fields of the two values that a reader would want to see. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.FlagSpec
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-- A client that calls `set` and returns its result. -/
def setClient : Val := hl_val(λ x, let v := v(&Flag.set) x; v)

/-- A client that calls `wait` and returns its result. -/
def waitClient : Val := hl_val(λ x, let v := v(&Flag.wait) x; v)

section Clients
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  (F : FlagSpec S flagTr tokenTr)

/-- The client of `set` over any flag. -/
theorem setClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        F.flagTk l k ∗ F.isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hset⟩ := F.set_spec
  refine ⟨4 + μ, fun i D l k ℓ p K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold setClient
  lwp_pures
  lwp_apply hset i D l k ℓ p K $$ [$HD $Hfs $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

/-- The client of `wait` over any flag. -/
theorem waitClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ F.isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} := by
  obtain ⟨μ, hwait⟩ := F.wait_spec
  refine ⟨4 + μ, fun i D l k ℓ => ?_⟩
  lwp_start
  iintro ⟨HD, HF, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfw⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold waitClient
  lwp_pures
  lwp_apply hwait i D l k ℓ $$ [$HD $Hfw $Hflag] with ⟨HT, HD, #Hd⟩
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hd

/-- The handle of any flag guarantees its trace property above the handle's level. -/
example (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢ F.isFlag l k ℓ ⊨ₜ[Rank.succ F.level] flagTr l :=
  GuarOfAt.guar_of

end Clients

section Values
variable {S : Sig}

/-- The client of `set` at the flag. -/
example : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        Flag.flagTk l k ∗ Flag.isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} :=
  setClient_spec (Flag.spec (S := S))

/-- The client of `set` at the stable flag. -/
example : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        FlagStable.flagTk l k ∗ FlagStable.isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} :=
  setClient_spec (FlagStable.spec (S := S))

/-- The client of `wait` at the flag. -/
example : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ Flag.isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} :=
  waitClient_spec (Flag.spec (S := S))

/-- The client of `wait` at the stable flag. -/
example : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ FlagStable.isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} :=
  waitClient_spec (FlagStable.spec (S := S))

/-- The handle of the flag is at level `1`, that of the stable flag at level `2`. -/
example : (Flag.spec (S := S)).level = 1 ∧ (FlagStable.spec (S := S)).level = 2 :=
  ⟨rfl, rfl⟩

/-- The handles and tokens of the two values are those of the libraries. -/
example : (Flag.spec (S := S)).isFlag = Flag.isFlag ∧ (Flag.spec (S := S)).flagTk = Flag.flagTk ∧
    (FlagStable.spec (S := S)).isFlag = FlagStable.isFlag ∧
    (FlagStable.spec (S := S)).flagTk = FlagStable.flagTk :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The guarantee of the stable flag's token, at the level of its handle, is found through the
value. -/
example (G : S.Know) (l : Loc) (k : OblId) :
    GuarOfAt S.bound (S.level.dec G) 2 ((FlagStable.spec (S := S)).flagTk l k)
      (FlagStable.tokenTrSpec l) :=
  inferInstance

end Values

end LantanaTest.HeapLang.Lib.FlagSpec
