/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.IProp
public import Lantana.Prelude.Ids
public import Lantana.ProgramLogic.Configuration

/-! # The parameters of a program

What the weakest precondition `lwp` of a language takes from the program besides its code: the
interpretation of the state, which sees the events so far and the thread pool, and the
postcondition of forked threads (`LProgramG`); the rank at which both fit (`LProgramRank`), which
the fitting of the temporal interpretation and of a weakest precondition asks; and the
configurations of which a weakest precondition is a family (`LConf`): a thread, a mask, an
expression and a postcondition.

## Main statements
`LProgramG`, `LProgramRank`, `LConf` -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex
open Ordinals (Ordinal)

/-- The state interpretation and the postcondition of forked threads. -/
class LProgramG (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr State : Type) (Event Val : outParam Type) where
  /-- The interpretation of the state `σ` after the events `es` of the run so far, with the
  thread pool `tp`. -/
  stateInterp : State → List Event → ThreadPool Expr → iProp B GF
  /-- The postcondition of the forked thread `i` at the value `v` it returns. -/
  forkPost : ThreadId → Val → iProp B GF

export LProgramG (stateInterp forkPost)

/-- The program parameters, the state interpretation and the postcondition of forked threads,
fit at rank `s`, found by instance search. -/
class LProgramRank (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr State Event Val : Type) [LProgramG B GF Expr State Event Val]
    (s : outParam Ordinal.{2}) : Prop where
  /-- The state interpretation fits at `s`. -/
  fits_stateInterp : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    Fits s (stateInterp (B := B) (GF := GF) σ es tp)
  /-- The postcondition of forked threads fits at `s`. -/
  fits_forkPost : ∀ (i : ThreadId) (v : Val),
    Fits s (forkPost (B := B) (GF := GF) (Expr := Expr) (State := State) i v)

theorem LProgramRank.mono {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
    {Expr State Event Val : Type} [LProgramG B GF Expr State Event Val] {s t : Ordinal.{2}}
    (hP : LProgramRank B GF Expr State Event Val s) (h : s ≤ t) :
    LProgramRank B GF Expr State Event Val t :=
  ⟨fun σ es tp => (hP.fits_stateInterp σ es tp).mono h, fun i v => (hP.fits_forkPost i v).mono h⟩

/-- A configuration: a thread, a mask, an expression and a postcondition. The weakest
preconditions are families of configurations. -/
abbrev LConf (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr Val : Type) : Type 3 :=
  ThreadId × NSet Name × Expr × (Val → iProp B GF)

end Lantana

end
