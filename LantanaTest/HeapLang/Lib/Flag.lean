/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Flag

/-! # Tests of the flag

A client of `set`, at a variable signature:
* from `Flag.set_spec`, applied by `lwp_apply`;
* from a known triple of `set` under its quantifiers, a hypothesis at a named knowledge, applied by
  `lwp_apply H $$ %…`;
* the triple claim of `set`, known from its β-step (`Sig.known_intro_pure_step_triple`): after the
  step the store is proved again, since `Flag.set_spec` is of `set #l` and not of the reduct;
* the triple claim of a function that calls `set`: after its β-step, `Flag.set_spec` applies;
* the client from the known claim, at a generated knowledge. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.Flag
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagTk isFlag)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig

/-- A client that calls `set` and returns its result. -/
def setClient : Val := hl_val(λ x, let v := v(&Flag.set) x; v)

section Specs
variable {S : Sig}

/-- The client from `Flag.set_spec`: its own steps are paid by `4` more units of fuel for each
obligation of the bill. -/
theorem setClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hset⟩ := Flag.set_spec (S := S)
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

/-- The client from a known triple of `set` at the measure `μ`, for every location, bill, flag,
parent and children, held by the knowledge `G`. -/
theorem setClient_spec_known (G : S.Know) (μ : Measure) (i : ThreadId) (D : OblIds) (l : Loc)
    (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) :
    l{{ (∀ (l' : Loc) (D' : OblIds) (k' : OblId) (ℓ' : Layer) (p' : Parent) (K' : OblIds),
          known[G](l{{ thCarriers j D' ∗ ([∗set] g ∈ D', Obl.fuel g 0 μ) ∗ Par.kids p' K' ∗
              ⌜k' ∈ K'⌝ ∗ oblKids k' ∅ ∗ flagTk l' k' ∗ isFlag l' k' ℓ' }}
            hl(v(&Flag.set) #l') @ j ; ⊤
          l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D' ∗ Par.kids p' (K'.erase k') ∗
              Obl.discharged k' }})) ∗
        thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 (4 + μ)) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨Hset, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold setClient
  lwp_pures
  lwp_apply Hset $$ %l %D %k %ℓ %p %K [$HD $Hfs $HK $Hkk $HU $Hflag] with
    %v ⟨HT, %hv, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  subst hv
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

/-- The triple claim of `set` at the measure `2`, known at every context: from its β-step, and
after it the store. -/
theorem set_known (l : Loc) (D : OblIds) (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) :
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 2) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  unfold Flag.set
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF1, HF⟩
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  unfold isFlag flagTk
  icases Hflag with ⟨#Wk, #HA⟩
  iinv HA with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply Level.untilI_discharged_false $$ HU Hd
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  imod Level.untilI_discharge (G := G) (E := ⊤ \ ↑Flag.alwaysN) $$ HU with ⟨Hl, Hdis⟩
  lwp_store
  lwp_value
  imod Hdis $$ %p %K %hk HK Hkk Hl %_ with H
  imodintro
  imod H with ⟨Hl, HK, #Hd⟩
  imodintro
  isplitl [Hl]
  · iright
    iframe Hl
    iexact Hd
  iapply HΦ
  iframe HT HD HK Hd
  ipureintro
  rfl

/-- A function that calls `set`, as a client stores it. -/
def setFn : Val := hl_val(λ x, v(&Flag.set) x)

/-- The triple claim of a function that calls `set`, from `Flag.set_spec`: its β-step, then the
specification. -/
theorem setFn_known : ∃ μ : Measure, ∀ (l : Loc) (D : OblIds) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setFn) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  obtain ⟨μ, hset⟩ := Flag.set_spec (S := S)
  refine ⟨1 + μ, fun l D k ℓ p K => ?_⟩
  unfold setFn
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Obl.fuels_init D 1 0 $$ HF1
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  lwp_apply hset i D l k ℓ p K $$ [$HD $HF $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd
  ipureintro
  rfl

/-- The client from the known claim of `set`, at a generated knowledge. -/
theorem setClient_spec_generated (G : S.Know) [S.Generated G] (i : ThreadId) (D : OblIds)
    (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 (4 + 2)) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  lwp_apply setClient_spec_known G 2 i D l k ℓ p K $$ [$HD $HF $HK $Hkk $HU $Hflag]
  · isplitl
    · iintro %l' %D' %k' %ℓ' %p' %K'
      iapply set_known l' D' k' ℓ' p' K'
    ipureintro
    exact hk
  iexact HΦ

end Specs

end LantanaTest.HeapLang.Lib.Flag
