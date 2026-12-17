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

/-! ## Updates in front of `lWP` at the same mask -/

example : (|={E}=> P) ∗ (P -∗ lWP e @ s; i; E {{ Φ }}) ⊢ lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example : (|==> P) ∗ (P -∗ lWP e @ s; i; E {{ Φ }}) ⊢ lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example : (|={E}=>m P) ∗ (P -∗ lWP e @ s; i; E {{ Φ }}) ⊢ lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

/-! ## Mask-changing updates in front of an atomic expression -/

example [Language.Atomic ↑s e] :
    (|={E,E₂}=> P) ∗ (P -∗ lWP e @ s; i; E₂ {{ v, |={E₂,E}=> Φ v }}) ⊢
      lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example [Language.Atomic ↑s e] :
    (|={E,E₂}=>m P) ∗ (P -∗ lWP e @ s; i; E₂ {{ v, |={E₂,E}=>m Φ v }}) ⊢
      lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

/-! ## Opening an invariant around an atomic expression -/

example (N : Namespace) [Language.Atomic ↑s e] (hN : ↑N ⊆ E) {t : GF.I}
    [HasRank P t] :
    inv N P ∗ (P -∗ lWP e @ s; i; (E \ ↑N) {{ v, |={E \ ↑N}=> P ∗ Φ v }}) ⊢
      lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨#Hinv, H⟩
  iinv Hinv with HP
  iapply H $$ HP

/-! ## Framing, wands, values -/

example : P ∗ lWP e @ s; i; E {{ _v, Q }} ⊢ lWP e @ s; i; E {{ _v, P ∗ Q }} := by
  iintro ⟨HP, H⟩
  iframe HP
  iexact H

example : lWP e @ s; i; E {{ Φ }} ⊢ lWP e @ i; E ?{{ Φ }} := lwp_stuck_weaken

example (v : Val) : Φ v ⊢ lWP (v : Expr) @ s; i; E {{ Φ }} := lwp_value'

example (h : E ⊆ E₂) : lWP e @ s; i; E {{ Φ }} ⊢ lWP e @ s; i; E₂ {{ Φ }} := lwp_mask_mono h

/-! ## Bind: a context around an expression -/

example (K₁ K₂ : Ectx) [Language.Context (fill (Expr := Expr) K₁)]
    [Language.Context (fill (Expr := Expr) K₂)] :
    lWP e @ s; i; E {{ fun v : Val =>
        lWP (fill K₁ (fill K₂ (v : Expr))) @ s; i; E {{ Φ }} }} ⊢
      lWP (fill K₁ (fill K₂ e)) @ s; i; E {{ Φ }} := by
  iintro H
  rw [EvContext.fill_comp]
  iapply lwp_bind (EvContextOps.comp K₁ K₂)
  isimp only [← EvContext.fill_comp]
  iexact H

/-! ## The empty context -/

example : lWP e @ s; i; E {{ Φ }} ⊢ lWP (fill (EvContextOps.empty : Ectx) e) @ s; i; E {{ Φ }} := by
  rw [EvContext.fill_empty]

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
