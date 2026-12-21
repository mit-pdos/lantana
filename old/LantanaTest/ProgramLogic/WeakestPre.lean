-- Ported (lane F1): the proof-mode tests of the judgment went to
-- `LantanaTest/ProgramLogic/WeakestPre/WeakestPre.lean`; the test of `lwp_stuck_weaken` was
-- dropped with stuckness. Left here: the pure-step example (lifting).
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic

/-! # Tests of the liveness weakest precondition

The proof-mode instances of `lWP`, its structural rules and the pure-step lifting lemmas, over an
arbitrary language.
See `Lantana/ProgramLogic/WeakestPre.lean`. -/

namespace LantanaTest.ProgramLogic.WeakestPre

open Iris Iris.BI Iris.ProofMode Lantana Ordinals Ordinal
open NoStepIndex (HasRank)
open Iris.ProgramLogic (toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)

section

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {s : Stuckness} {i : ThreadId} {E E₂ : CoPset} {e : Expr} {Φ : Val → IProp GF}
  {P Q : IProp GF}

/-! ## Two pure steps paid at once, each keeping the crashed threads and granting nothing -/

example [Inhabited State] (ς : ThreadId → Expr → IProp GF) [PureExecSI ς i] {e₁ e₂ : Expr}
    [Language.PureExec True 2 e₁ e₂] (G R : OblIds)
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' →
      NeverGranted (Ectx := Ectx) (Idx := Idx) i e) :
    ς i e₁ ∗ thCarriers i G ∗ Obl.fuels G ((2 : Nat) : Measure) ∗ Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i G -∗
        ([∗set] r ∈ R, Wit.cred r ((2 : Nat) : Fuel) ∨ Obl.discharged r) -∗
        |={E}=>m lWP e₂ @ s; i; E {{ Φ }})
      ⊢ lWP e₁ @ s; i; E {{ Φ }} :=
  lwp_pure_step_simple 2 (by omega) G R trivial hkeep hng

end

end LantanaTest.ProgramLogic.WeakestPre
