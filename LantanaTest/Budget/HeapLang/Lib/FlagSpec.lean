/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.FlagSpec

/-! # Tests of the specification of a flag paid by units

* a client of `set` and a client of `wait`, each with a depth of its own above the depth of the
  function it calls, proved once over any `F : FlagSpec S flagTr tokenTr` with
  `FB : FlagSpec.Budgeted F` and instantiated at the flag and at the stable flag, where they read
  as clients of each;
* the client of `set` from the claim that `FB` gives, at a generated knowledge. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.FlagSpec
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag.Budgeted (setDepth waitDepth)
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-- A client that calls `set` and returns its result. -/
def setClient : Val := hl_val(λ x, let v := v(&Flag.set) x; v)

/-- The depth of `setClient`, above that of `set`. -/
abbrev setClientDepth : Depth := Depth.above [setDepth]

/-- A client that calls `wait` and returns its result. -/
def waitClient : Val := hl_val(λ x, let v := v(&Flag.wait) x; v)

/-- The depth of `waitClient`, above that of `wait`. -/
abbrev waitClientDepth : Depth := Depth.above [waitDepth]

section Clients
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  {F : FlagSpec S flagTr tokenTr} (FB : FlagSpec.Budgeted F)

include FB in
/-- The client of `set` over any flag. -/
theorem setClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        F.flagTk l k ∗ F.isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold setClient
  gas_pures
  gas_unit HB : setDepth
  lwp_apply FB.set_spec L i D l k ℓ p K $$ [$HD $HB $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

include FB in
/-- The client of `set` over any flag from the claim that `FB` gives, at a generated knowledge. -/
theorem setClient_spec_generated (G : S.Know) [S.Generated G] (L : Layer) (i : ThreadId)
    (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ F.flagTk l k ∗ F.isFlag l k ℓ }}
      hl(v(&setClient) #l) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave Hset := FB.set_known L D l k ℓ p K
  imod Budget.enter $$ HB with HGas
  unfold setClient
  gas_pures
  gas_unit HB : setDepth
  lwp_apply Hset $$ [$HD $HB $HK $Hkk $HU $Hflag] with %v ⟨HT, %hv, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  subst hv
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

include FB in
/-- The client of `wait` over any flag. -/
theorem waitClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (h : ℓ < L) :
    l{{ thCarriers i D ∗ Budget.unit D L waitClientDepth ∗ F.isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold waitClient
  gas_pures
  gas_unit HB : waitDepth
  lwp_apply FB.wait_spec L i D l k ℓ h $$ [$HD $HB $Hflag] with ⟨HT, HD, #Hd⟩
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hd

end Clients

section Values
variable {S : Sig}

/-- The client of `set` at the flag. -/
example (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        Flag.flagTk l k ∗ Flag.isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} :=
  setClient_spec (Flag.Budgeted.spec (S := S)) L i D l k ℓ p K

/-- The client of `set` at the stable flag. -/
example (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        FlagStable.flagTk l k ∗ FlagStable.isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} :=
  setClient_spec (FlagStable.Budgeted.spec (S := S)) L i D l k ℓ p K

/-- The client of `wait` at the flag. -/
example (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (h : ℓ < L) :
    l{{ thCarriers i D ∗ Budget.unit D L waitClientDepth ∗ Flag.isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} :=
  waitClient_spec (Flag.Budgeted.spec (S := S)) L i D l k ℓ h

/-- The client of `wait` at the stable flag. -/
example (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (h : ℓ < L) :
    l{{ thCarriers i D ∗ Budget.unit D L waitClientDepth ∗ FlagStable.isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} :=
  waitClient_spec (FlagStable.Budgeted.spec (S := S)) L i D l k ℓ h

end Values

end LantanaTest.Budget.HeapLang.Lib.FlagSpec
