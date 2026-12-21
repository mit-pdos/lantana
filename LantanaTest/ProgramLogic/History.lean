/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the history of configurations

At the base of `LantanaTest/ProgramLogic/TraceCells.lean`: the snapshots of the authoritative
history, a step of the history interpretation, and the snapshot of a configuration before the
step read back after it. See `Lantana/ProgramLogic/History.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.History
open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.HeapLang
open LantanaTest.ProgramLogic.TraceCells (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-! ## The authoritative history -/

/-- An appended entry is read back from a snapshot. -/
example (h : List (HistEntry Exp State Empty)) (st : HistEntry Exp State Empty) :
    histAuth h ⊢@{iProp Base GF} |==> (histAuth (h ++ [st]) ∗ histEvent h.length st) := by
  iintro Ha
  imod histAuth_append h [st] $$ Ha with Ha
  ihave #He := histAuth_event (n := h.length) (st := st) (by simp) $$ Ha
  imodintro
  iframe Ha He

/-- A snapshot of a prefix stays a prefix as the history grows. -/
example (h h' : List (HistEntry Exp State Empty)) :
    histAuth h ⊢@{iProp Base GF} |==> ⌜h <+: h ++ h'⌝ := by
  iintro Ha
  ihave #Hl := histAuth_lb h $$ Ha
  imod histAuth_append h h' $$ Ha with Ha
  imodintro
  iapply histAuth_lb_prefix
  iframe Ha Hl

/-! ## The history interpretation -/

variable [LProgramG Base GF Exp State Empty Val]

/-- A step of the history interpretation, given back the state interpretation after the step: the
configuration before the step keeps its entry `n`, and the one after is the entry `n + 1`. -/
example (h : List (HistEntry Exp State Empty)) (n : Nat) (σ₁ σ₂ : State)
    (tp₁ tp₂ : ThreadPool Exp) :
    historyInterp h n σ₁ tp₁ ⊢@{iProp Base GF}
      (stateInterp σ₁ (histEvents h) tp₁ -∗ stateInterp σ₂ (histEvents h) tp₂) -∗
      |==> (historyInterp (h ++ [(σ₂, tp₂, [])]) (n + 1) σ₂ tp₂ ∗
        ⌜∃ es, (h ++ [(σ₂, tp₂, [])])[n]? = some (σ₁, tp₁, es)⌝) := by
  iintro HI Hf
  ihave ⟨%es, #Hnow⟩ := historyInterp_histEvent_now h n σ₁ tp₁ $$ HI
  icases historyInterp_step h n σ₁ σ₂ tp₁ tp₂ [] $$ HI with ⟨Hs, Hk⟩
  imod Hk $$ [Hs Hf] with HI
  · rw [List.append_nil]
    iapply Hf $$ Hs
  icases historyInterp_histEvent_lookup _ _ _ _ n (σ₁, tp₁, es) $$ [HI Hnow] with %hn
  · iframe HI Hnow
  imodintro
  iframe HI
  ipureintro
  exact ⟨es, hn⟩

end LantanaTest.ProgramLogic.History
