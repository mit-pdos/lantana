/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Fairness
public import Lantana.HeapLang.State
public import Lantana.ProgramLogic.WeakestPre.EctxLifting

/-! # HeapLang: the primitive laws

The primitive laws of HeapLang for `glwp`, at every bound, decoder, call specification and
hypotheses. A step of thread `i` reads its redex through the token `threadExpr i C e` and writes
the result back; it takes the thread's bill `D` with one unit of fuel for each of its
obligations and the witnesses `R`, and gives back the bill and the witnesses' credits. A pure
step updates the token with the pool (`threadExpr_pureExecSI`), so the pure-step rules of the
judgment apply to HeapLang at the token (`glwp_pure_step`).
See `docs/program-logic.md`, §4.

## Main statements
`threadExpr_pureExecSI`, `glwp_pure_step` -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana.Model
open Iris.ProgramLogic (toVal)
open Iris.ProgramLogic.Language (PureExec)
open Lantana.HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B] [TraceIn Exp State Empty B]

/-! ## The token along a pure step -/

/-- A pure step of thread `i` updates its token and its expression in the pool together. -/
instance threadExpr_pureExecSI (C : List ECtxItem) (i : ThreadId) :
    PureExecSI (fun i e => (threadExpr i C e : iProp B GF)) i where
  pureExecSI {K e₁ e₂ σ es es' tp} _ hi hstep := by
    rw [stateInterp_eq, stateInterp_eq]
    iintro ⟨Hf, Hh, Ha⟩
    ihave %hC := threadExpr_ctx tp i C K e₁ hi hstep $$ [Ha Hf]
    · iframe
    subst hC
    imod threadMapAuth_update tp i C e₁ e₂ $$ [Ha Hf] with ⟨Ha, Hf⟩
    · iframe
    imodintro
    iframe

/-! ## Pure steps -/

variable {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val} {r g : LConf B GF Exp Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {D R : OblIds} {Φ : Val → iProp B GF}

/-- `n > 0` pure steps of thread `i` at its token, paid with `n` units of fuel of its bill `D`:
the witnesses `R` get their credits, and the reduct continues at the guarded hypotheses. -/
theorem glwp_pure_step (n : Nat) (hn : 0 < n) {φ : Prop} {e₁ e₂ : Exp} [PureExec φ n e₁ e₂]
    (hφ : φ) :
    threadExpr i C e₁ ∗ thCarriers i D ∗ Obl.fuels D (n : Measure) ∗ Wit.layers R ∗
      (threadExpr i C e₂ -∗ thCarriers i D -∗ Wit.creds R -∗
        mupd β d E E (glwp β d J g g i E e₂ Φ))
      ⊢ glwp β d J r g i E e₁ Φ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  iintro ⟨HT, HD, HF, HR, H⟩
  iapply Lantana.glwp_pure_step_simple (ς := fun i e => threadExpr i C e) (m + 1) hn D R hφ
    (fun _ _ _ => keepsCrashed i _) (fun _ _ h => neverGranted_of_purePrimStep h)
  iframe HT HD HF HR
  iintro HT HD HW
  iapply H $$ HT HD [HW]
  iapply Wit.creds_of_nat
  iexact HW

end Lantana.HeapLang

end
