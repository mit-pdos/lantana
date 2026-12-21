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

public import Lantana.ProgramLogic.WeakestPre.Step

/-! # The weakest precondition

`glwp β d J r g i E e Φ` is the weakest precondition of thread `i` under the bound `β` at the
decoder `d` against the call specification `J`, with no step index and no later: the generalized
parameterized coinduction (`Lattice.gpaco`) of one step `lwpStep β d J` up to the closure
`lwpClo β d`. The hypothesis `r` is usable at once, `g` after a step; `plwp β d J g` is `glwp` at
`r = ⊥`. See `docs/program-logic.md`, §2.

## Main statements
`glwp`, `plwp` -/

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

/-! ## The empty hypothesis -/

/-- The empty coinduction hypothesis. An `abbrev` rather than `Lattice.bot`, so that the proof mode
sees `False`. -/
abbrev noHyp : LConf B GF Expr Val → iProp B GF := fun _ => iprop(False)

theorem noHyp_eq_bot : (noHyp : LConf B GF Expr Val → iProp B GF) = Lattice.bot :=
  Lattice.pi_bot_eq.symm

/-- `⊥`, the empty coinduction hypothesis (`noHyp`). -/
scoped notation "⊥" => noHyp

/-! ## The weakest precondition -/

/-- The weakest precondition of thread `i` under the bound `β` at the decoder `d`, against `J`,
with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step. Its `g` is
that of `Lattice.gpaco`: generalized parameterized coinduction. -/
def glwp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (r g : LConf B GF Expr Val → iProp B GF) (i : ThreadId)
    (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  Lattice.gpaco (lwpStep β d J) (lwpClo β d) r g (i, E, e, Φ)

/-- The weakest precondition with the coinduction hypothesis `g`, usable after a step, and none
usable at once. Its `p` is that of `Lattice.pgfp`: parameterized coinduction. -/
abbrev plwp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (g : LConf B GF Expr Val → iProp B GF) (i : ThreadId)
    (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  glwp β d J ⊥ g i E e Φ

/-- `glwp` as a family of configurations. -/
abbrev glwpConf (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (r g : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF :=
  fun a => glwp β d J r g a.1 a.2.1 a.2.2.1 a.2.2.2

/-- `plwp` as a family of configurations. -/
abbrev plwpConf (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (g : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF :=
  glwpConf β d J ⊥ g

end Lantana

end
