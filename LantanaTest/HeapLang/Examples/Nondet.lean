/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Nondet

/-! # Tests of the nested waits

The program `nondet`, a client of `nest_spec` at a variable signature, applied by `lwp_apply`,
and the closed theorems of `Lantana.HeapLang.Examples.Nondet`, which depend on the standard axioms
only. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Examples.Nondet
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.Nondet
open Lantana.HeapLang.Flag (flagTk isFlag)
open scoped Lantana.HeapLang.Sig

/-- `nondet` forks `nest` on the flag it creates and waits for it. -/
example : nondet = hl_val(λ _,
    let n := chooseNat();
    let x := v(&Flag.init) #();
    fork(v(&nest) x n);
    v(&Flag.wait) x) := rfl

/-- A client that sets the flag `x` after waits nested `n` deep, and returns the result. -/
def nestClient : Val := hl_val(λ x n, let v := v(&nest) x n; v)

section Client
variable {S : Sig}

/-- The client from `nest_spec`: its own steps are paid by `5` more units of fuel for each
obligation of the bill, at the layer `n` of the nested waits. -/
theorem nestClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (x : Loc) (n : Int)
    (k : OblId),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g (n.toNat : Layer) μ) ∗ thKids i D ∗ ⌜k ∈ D⌝ ∗
        oblKids k ∅ ∗ flagTk x k ∗ isFlag x k (n.toNat : Layer) }}
      hl(v(&nestClient) #x #n) @ i
    l{{ RET hl_val(#()); thCarriers i (D.erase k) ∗ thKids i (D.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hnest⟩ := nest_spec (S := S)
  refine ⟨5 + μ, fun i D x n k => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, Htk, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfn⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold nestClient
  lwp_pures
  lwp_apply hnest i D x n k $$ [$HD $Hfn $HK $Hkk $Htk $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  ihave HF := Obl.fuels_erase k _ _ $$ HF
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd

end Client

/--
info: 'Lantana.HeapLang.Examples.Nondet.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.Nondet.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

end LantanaTest.HeapLang.Examples.Nondet

end
