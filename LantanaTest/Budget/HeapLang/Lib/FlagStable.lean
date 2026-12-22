/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.FlagStable

/-! # Tests of the stable flag paid by units

Clients of the stable flag, each with a depth of its own above those of the functions it calls,
whose calls are paid by `gas_unit` and applied by `lwp_apply`, at a variable signature:
* a client of `set`, from `FlagStable.Budgeted.set_spec` and from the claim that the library gives
  (`FlagStable.Budgeted.set_known`);
* a client that makes a flag and sets it, the new obligation paid by a unit of the client's depth;
* a client of `wait`, its units at a layer above the flag's. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.FlagStable
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.FlagStable (flagTk isFlag)
open Lantana.HeapLang.Flag.Budgeted (initDepth setDepth waitDepth)
open scoped Lantana.HeapLang.Sig

/-- A client that calls `set` and returns its result. -/
def setClient : Val := hl_val(λ x, let v := v(&Flag.set) x; v)

/-- The depth of `setClient`, above that of `set`. -/
abbrev setClientDepth : Depth := Depth.above [setDepth]

/-- A client that makes a flag and sets it. -/
def initSet : Val := hl_val(λ _, let x := v(&Flag.init) #(); v(&Flag.set) x)

/-- The depth of `initSet`, above those of `init` and `set`. -/
abbrev initSetDepth : Depth := Depth.above [initDepth, setDepth]

/-- A client that calls `wait` and returns its result. -/
def waitClient : Val := hl_val(λ x, let v := v(&Flag.wait) x; v)

/-- The depth of `waitClient`, above that of `wait`. -/
abbrev waitClientDepth : Depth := Depth.above [waitDepth]

section Specs
variable {S : Sig}

/-- The client from `FlagStable.Budgeted.set_spec`, paid by a unit of its depth. -/
theorem setClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold setClient
  gas_pures
  gas_unit HB : setDepth
  lwp_apply FlagStable.Budgeted.set_spec L i D l k ℓ p K $$ [$HD $HB $HK $Hkk $HU $Hflag] with
    ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

/-- The client from the claim of `set` that the library gives (`FlagStable.Budgeted.set_known`),
at a generated knowledge: the claim is applied as a triple, paid by a unit of `setDepth`. -/
theorem setClient_spec_generated (G : S.Know) [S.Generated G] (L : Layer) (i : ThreadId)
    (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave Hset := FlagStable.Budgeted.set_known (S := S) L D l k ℓ p K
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

/-- The client that makes a stable flag at the layer `ℓ` and sets it: the new obligation carries
a unit of `initSetDepth`, whose gas joins the thread's to pay the call of `set`. -/
theorem initSet_spec (L : Layer) (i : ThreadId) (D : OblIds) (ℓ : Layer) (h : ℓ ≤ L)
    (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L initSetDepth ∗ thKids i K }}
      hl(v(&initSet) #()) @ i
    l{{ (k : OblId), RET hl_val(#()); thCarriers i (D.insert k) ∗ thKids i K ∗
        Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold initSet
  gas_pures
  gas_unit HB : initDepth
  lwp_apply FlagStable.Budgeted.init_thread_spec L i D ℓ initSetDepth K $$ [$HD $HB $HK] with
    %l %k ⟨HT, HD, %hk, HK, Hkk, HBk, HU, #Hflag⟩
  imod Budget.enter $$ HBk with HGk
  gas_pures
  gas_unit HB : setDepth at ℓ
  lwp_apply FlagStable.Budgeted.set_spec ℓ i (D.insert k) l k ℓ (.thread i) (K.insert k) $$
    [$HD $HB $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  iapply HΦ $$ %k
  iframe HT HD Hd
  iapply Par.kids_congr _ $$ HK
  intro z
  simp only [OblIds.mem_erase, OblIds.mem_insert]
  grind

/-- The client from `FlagStable.Budgeted.wait_spec`, paid by a unit of its depth at a layer `L`
above the flag's `ℓ`. -/
theorem waitClient_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (h : ℓ < L) :
    l{{ thCarriers i D ∗ Budget.unit D L waitClientDepth ∗ isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold waitClient
  gas_pures
  gas_unit HB : waitDepth
  lwp_apply FlagStable.Budgeted.wait_spec L i D l k ℓ h $$ [$HD $HB $Hflag] with ⟨HT, HD, #Hd⟩
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hd

end Specs

end LantanaTest.Budget.HeapLang.Lib.FlagStable
