/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang

/-! # Tests of HeapLang's rules for `chooseNat` under a declaration of fair choices

A declaration with one fair choice (thread `0`'s `chooseNat`) and HeapLang's rules under it.
See `Lantana/HeapLang/PrimitiveLaws.lean`. -/

namespace LantanaTest.HeapLang.Fairness

open Iris Iris.BI Lantana Lantana.HeapLang
open Iris.ProgramLogic (Language fill)

/-- Thread `0`'s `chooseNat`, granted when the result is `0`. -/
local instance zeroGranted : FairChoices Unit := ⟨fun _ => ⟨0, (· = 0)⟩⟩

/-! ## HeapLang's rules under the declaration

A load and a pure step as without a declaration; `chooseNat` by a thread with no fair choice, and
by thread `0` with the count of its choice and a witness, or with the count alone. -/

section Rules

variable {GF : WorldSig} [InvGS GF]
  [ModelGS Unit GF] [HeapGS GF] [TemporalInterp Exp State Empty GF]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem} {G R : OblIds}

example (l : Loc) (dq : DFrac) (v : Val) :
    ⊢@{IProp GF} l{{{ threadExpr i C (.load (.val (.lit (.loc l)))) ∗ stepPre i G R ∗
          l ↦{dq} some v }}}
        (Exp.load (.val (.lit (.loc l)))) @ s; i; E
      l{{{ RET v; threadExpr i C (.val v) ∗ stepPost i G R ∗ l ↦{dq} some v }}} :=
  lwp_load l dq v

example (Φ : Val → IProp GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i G ∗
      Obl.fuels G ((1 : Nat) : Measure) ∗ Wit.layers R ∗
      (threadExpr i C hl(#1) -∗ thCarriers i G -∗ Wit.creds R -∗
        |={E}=>m lWP hl(#1) @ s; i; E {{ Φ }})
      ⊢ lWP hl(if #true then #1 else #2) @ s; i; E {{ Φ }} :=
  lwp_pure_step 1 _ _ _ Φ trivial (by omega)

example (hi : i ≠ 0) :
    ⊢@{IProp GF} l{{{ threadExpr i C .chooseNat ∗ stepPre i G R }}} Exp.chooseNat @ s; i; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr i C (.val (.lit (.int n))) ∗
        stepPost i G R }}} :=
  lwp_chooseNat fun _ h => hi h.symm

example {e : Nat} {k : FairWitId} :
    ⊢@{IProp GF} l{{{ threadExpr 0 C .chooseNat ∗ stepPre 0 G R ∗ Fair.count () e ∗
          Fair.wit k () e }}}
        Exp.chooseNat @ s; 0; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr 0 C (.val (.lit (.int n))) ∗
        stepPost 0 G R ∗
        (⌜n = 0⌝ ∗ Fair.count () (e + 1) ∨ ⌜n ≠ 0⌝ ∗ Fair.count () e ∗ Fair.cred k 1) }}} :=
  lwp_chooseNat_fair rfl fun _ _ => rfl

example {e : Nat} :
    ⊢@{IProp GF} l{{{ threadExpr 0 C .chooseNat ∗ stepPre 0 G R ∗ Fair.count () e }}}
        Exp.chooseNat @ s; 0; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr 0 C (.val (.lit (.int n))) ∗
        stepPost 0 G R ∗ (⌜n = 0⌝ ∗ Fair.count () (e + 1) ∨ ⌜n ≠ 0⌝ ∗ Fair.count () e) }}} :=
  lwp_chooseNat_count rfl fun _ _ => rfl

end Rules

end LantanaTest.HeapLang.Fairness
