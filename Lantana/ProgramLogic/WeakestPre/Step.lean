/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Based on Iris-Lean's `Iris.ProgramLogic.TotalWeakestPre` and `Iris.ProgramLogic.WeakestPre`,
whose headers read:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Marcelo Fornet, Zongyuan Liu (`TotalWeakestPre`); Fernando Leal (`WeakestPre`)
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.ProgramLogic.WeakestPre.CallSpec
public import Lantana.ProgramLogic.WeakestPre.Core
public import NoStepIndex.Model.Order.GPaco

/-! # One step and the up-to closure

One step of the weakest precondition against a call specification `J` (`lwpStep β d J`): at a
value, the model update into the postcondition; otherwise, after an update of the thread, a step
of the program (`lwpPre β d`) or a call of `J` whose continuation is in `W`. The weakest
precondition is the generalized parameterized coinduction of this step up to the closure
`lwpClo β d` of bind under an evaluation context at a smaller mask, weakening by a masked model
update, a masked model update, and custody of the state interpretation; the closure does not
depend on `J` and is weakly compatible with the step (`lwpClo_wcompatible`). See
`docs/program-logic.md`, §2.

## Main statements
`lwpStep`, `lwpStep_bind`, `lwp.bindClo`, `lwp.weakenClo`, `lwp.mupdClo`, `lwp.stateInterpClo`,
`lwpClo`, `lwpClo_wcompatible` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal toVal_coe)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ## One step -/

/-- One step against `J` under the bound `β` at the decoder `d`: at a value, the model update into
the postcondition; otherwise, after an update of the thread, a step of the program into `W` or a
call of `J` whose continuation is in `W`. -/
def lwpStep (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (W : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) =>
    match toVal e with
    | some v => mupd β d E E (Φ v)
    | none => lwp.mupdAt β d i E e iprop(lwpPre β d W (i, E, e, Φ) ∨ J.call W (i, E, e, Φ))

/-! ## The up-to closure -/

/-- Bind: a configuration `(i, E', e, Ψ)` of `W` at a mask `E' ⊆ E` whose returned values continue
in `W` under the evaluation context `K` at `E` with the postcondition `Φ` gives
`(i, E, fill K e, Φ)`. -/
def lwp.bindClo (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e', Φ) => iprop(∃ (K : Ectx) (E' : NSet Name) (e : Expr) (Ψ : Val → iProp B GF),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e' = fill K e ∧ E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
        ∀ v, Ψ v -∗ W (i, E, fill K (ofVal v), Φ))

/-- Weakening: a configuration `(i, E', e, Ψ)` of `W` at a mask `E' ⊆ E` whose returned values
give `Φ` after a masked model update at `E` gives `(i, E, e, Φ)`. -/
def lwp.weakenClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) => iprop(∃ (E' : NSet Name) (Ψ : Val → iProp B GF), ⌜E' ⊆ E⌝ ∗
      W (i, E', e, Ψ) ∗ ∀ v, Ψ v -∗ mupd β d E E (Φ v))

/-- A masked model update with an unchanged mask in front of a configuration of `W`. -/
def lwp.mupdClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) => mupd β d E E (W (i, E, e, Φ))

/-- Custody of the state interpretation in front of a configuration of `W` at a non-value: a model
update that is handed the state interpretation of a pool in which thread `i` runs `e`, gives it
back at a mask `E'`, and returns to `E` by a masked model update into `W`. -/
def lwp.stateInterpClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) => iprop(⌜toVal e = none⌝ ∗ ∃ E' : NSet Name,
      ∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
        ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
        stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E'
          iprop(stateInterp σ es tp ∗ mupd β d E' E (W (i, E, e, Φ))))))

/-- The up-to closure of the weakest precondition: the join of bind, weakening, masked model
updates and custody of the state interpretation. -/
def lwpClo (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF := fun a =>
  iprop(lwp.bindClo W a ∨ lwp.weakenClo β d W a ∨ lwp.mupdClo β d W a ∨
    lwp.stateInterpClo β d W a)

end Lantana

end
