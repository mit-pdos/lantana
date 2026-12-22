/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagStable

/-! # Tests of the stable flag

* the run `Flag.flagRun` separates the guarantees of the flag and of the stable flag, and both
  flags respond;
* a client of `set` and a client of `wait`, at a variable signature, from
  `FlagStable.set_spec` and `FlagStable.wait_spec`, applied by `lwp_apply`;
* the guarantees of the handle and of a finally that holds a stable flag, inferred. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.FlagStable
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.FlagStable (flagTk isFlag)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-! ## The runs -/

/-- The run `0, 1, 0, 1, 1, …` separates the guarantees of the two flags. -/
example (l : Loc) : ∃ τ : Trace (EventCfg Exp State Empty),
    Flag.flagTrSpec l τ ∧ ¬ FlagStable.flagTrSpec l τ :=
  ⟨_, Flag.flagRun_satisfies_guarantee l, FlagStable.flagRun_violates_guarantee l⟩

/-- Both flags respond: a `0` is eventually followed by a `1`. -/
example (l : Loc) : FlagStable.flagTrSpec l ⊆ Flag.flagResponse l :=
  fun τ h m hm h₀ => TrProp.eventually_mono TrProp.always_elim _
    (FlagStable.flagTrSpec_flagResponse l τ h m hm h₀)

/-- The flag is `1` at the positions `1`, `3`, `4`, … of the run. -/
example (l : Loc) : (pointsToTr l hl_val(#1)) ⟨3, Flag.flagRun l⟩ :=
  (Flag.flagRun_at l 3 _).mpr rfl

/-! ## Clients -/

/-- A client that calls `set` and returns its result. -/
def setClient : Val := hl_val(λ x, let v := v(&Flag.set) x; v)

/-- A client that calls `wait` and returns its result. -/
def waitClient : Val := hl_val(λ x, let v := v(&Flag.wait) x; v)

section Specs
variable {S : Sig}

/-- The client of `set` from `FlagStable.set_spec`: its own steps are paid by `4` more units of
fuel for each obligation of the bill. -/
theorem setClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hset⟩ := FlagStable.set_spec (S := S)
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

/-- The client of `wait` from `FlagStable.wait_spec`: its own steps are paid by `4` more units of
fuel at the layer above the flag's for each obligation of the bill. -/
theorem waitClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}
      hl(v(&waitClient) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} := by
  obtain ⟨μ, hwait⟩ := FlagStable.wait_spec (S := S)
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

end Specs

/-! ## Guarantees -/

section Guarantees
variable {S : Sig}

/-- The handle guarantees its trace property at every level above `2`. -/
example (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢ isFlag (S := S) l k ℓ ⊨ₜ[5] FlagStable.flagTrSpec l :=
  GuarOfAt.guar_of

/-- A finally at level `3` whose content is a stable flag guarantees, at level `4`, that
eventually some location is a stable flag. -/
example (N : Namespace) (k : OblId) :
    ⊢ (finallyI 3 N k 1 code(∃ (x : Loc) (k' : OblId) (ℓ : Layer), isFlag x k' ℓ) : S.iProp)
      ⊨ₜ[4] ◇ₜ (∃ₜ x : Loc, FlagStable.flagTrSpec x) :=
  GuarOfAt.guar_of

end Guarantees

end LantanaTest.HeapLang.Lib.FlagStable
