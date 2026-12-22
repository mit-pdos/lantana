/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.Flag

/-! # Tests of the flag paid by units

Clients of the flag, each with a depth of its own above those of the functions it calls, whose
calls are paid by `gas_unit` and applied by `lwp_apply`, at a variable signature:
* a client of `set` from `Flag.Budgeted.set_spec`;
* the same client from a known triple of `set` under its quantifiers, a hypothesis at a named
  knowledge, and from the claim that the library gives (`Flag.Budgeted.set_known`);
* a client that makes a flag and sets it: the new obligation carries a unit of the client's depth,
  whose gas pays, with the thread's, the call of `set` from the bill that holds it;
* a client of `wait`, its units at a layer above the flag's. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.Flag
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagTk isFlag)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.HeapLang.Sig

/-- A client that calls `set` and returns its result. -/
def setClient : Val := hl_val(λ x, let v := v(&Flag.set) x; v)

/-- The depth of `setClient`, above that of `set`. -/
abbrev setClientDepth : Depth := Depth.above [Flag.Budgeted.setDepth]

/-- A client that makes a flag and sets it. -/
def initSet : Val := hl_val(λ _, let x := v(&Flag.init) #(); v(&Flag.set) x)

/-- The depth of `initSet`, above those of `init` and `set`. -/
abbrev initSetDepth : Depth := Depth.above [Flag.Budgeted.initDepth, Flag.Budgeted.setDepth]

/-- A client that calls `wait` and returns its result. -/
def waitClient : Val := hl_val(λ x, let v := v(&Flag.wait) x; v)

/-- The depth of `waitClient`, above that of `wait`. -/
abbrev waitClientDepth : Depth := Depth.above [Flag.Budgeted.waitDepth]

section Specs
variable {S : Sig}

/-- The client from `Flag.Budgeted.set_spec`, paid by a unit of its depth. -/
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
  gas_unit HB : Flag.Budgeted.setDepth
  lwp_apply Flag.Budgeted.set_spec L i D l k ℓ p K $$ [$HD $HB $HK $Hkk $HU $Hflag] with
    ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

/-- The client from a known triple of `set`, paid by a unit of `setDepth`, for every location,
bill, flag, parent and children, held by the knowledge `G`. -/
theorem setClient_spec_known (G : S.Know) (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc)
    (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) :
    l{{ (∀ (l' : Loc) (D' : OblIds) (k' : OblId) (ℓ' : Layer) (p' : Parent) (K' : OblIds),
          known[G](l{{ thCarriers j D' ∗ Budget.unit D' L Flag.Budgeted.setDepth ∗
              Par.kids p' K' ∗ ⌜k' ∈ K'⌝ ∗ oblKids k' ∅ ∗ flagTk l' k' ∗ isFlag l' k' ℓ' }}
            hl(v(&Flag.set) #l') @ j ; ⊤
          l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D' ∗ Par.kids p' (K'.erase k') ∗
              Obl.discharged k' }})) ∗
        thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨Hset, HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold setClient
  gas_pures
  gas_unit HB : Flag.Budgeted.setDepth
  lwp_apply Hset $$ %l %D %k %ℓ %p %K [$HD $HB $HK $Hkk $HU $Hflag] with
    %v ⟨HT, %hv, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  subst hv
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

/-- The client from the claim of `set` that the library gives (`Flag.Budgeted.set_known`), at a
generated knowledge. -/
theorem setClient_spec_generated (G : S.Know) [S.Generated G] (L : Layer) (i : ThreadId)
    (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setClientDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  lwp_apply setClient_spec_known G L i D l k ℓ p K $$ [$HD $HB $HK $Hkk $HU $Hflag]
  · isplitl
    · iintro %l' %D' %k' %ℓ' %p' %K'
      iapply Flag.Budgeted.set_known L D' l' k' ℓ' p' K'
    ipureintro
    exact hk
  iexact HΦ

/-- The client that makes a flag at the layer `ℓ` and sets it: the new obligation carries a unit
of `initSetDepth`, whose gas joins the thread's to pay the call of `set` from the bill
`D.insert k`, at the layer `ℓ` below the thread's `L`. -/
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
  gas_unit HB : Flag.Budgeted.initDepth
  lwp_apply Flag.Budgeted.init_thread_spec L i D ℓ initSetDepth K $$ [$HD $HB $HK] with
    %l %k ⟨HT, HD, %hk, HK, Hkk, HBk, HU, #Hflag⟩
  imod Budget.enter $$ HBk with HGk
  gas_pures
  gas_unit HB : Flag.Budgeted.setDepth at ℓ
  lwp_apply Flag.Budgeted.set_spec ℓ i (D.insert k) l k ℓ (.thread i) (K.insert k) $$
    [$HD $HB $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  iapply HΦ $$ %k
  iframe HT HD Hd
  iapply Par.kids_congr _ $$ HK
  intro z
  simp only [OblIds.mem_erase, OblIds.mem_insert]
  grind

/-- The client from `Flag.Budgeted.wait_spec`, paid by a unit of its depth at a layer `L` above
the flag's `ℓ`. -/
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
  gas_unit HB : Flag.Budgeted.waitDepth
  lwp_apply Flag.Budgeted.wait_spec L i D l k ℓ h $$ [$HD $HB $Hflag] with ⟨HT, HD, #Hd⟩
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hd

end Specs

end LantanaTest.Budget.HeapLang.Lib.Flag
