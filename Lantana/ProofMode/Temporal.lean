/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.TemporalRules
public import NoStepIndex.ProofMode.Codes

/-! # The proof mode of the temporal formulas over codes

Iris-Lean's `iinv` opens an always of a code, `L.alwaysI s N p`, and an always registered with a
trace property, `L.alwaysIAs s N p T`, with what the code means at the knowledge of the goal
(`Code.Means`) as body, as the package's `intoAcc_handle` opens the handle of a code; and the
invariant of an obligation, `L.oblInv N k p p'`, with the variant of the meanings of its codes as
body.

- `iinv N with …` finds the formula of the namespace `N` among the hypotheses.
- The accessor goes from the mask `E` to `E \ ↑N` at the knowledge `G` of the goal; `↑N ⊆ E` is
  closed by `solve_ndisj`. The masked update and the weakest precondition at an atomic expression
  eliminate it, and fix `G` and `E`.

## Main statements
`intoAcc_alwaysIAs`, `intoAcc_alwaysI`, `intoAcc_oblInv` -/

@[expose] public section

namespace NoStepIndex
namespace Formula

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- `iinv N with …` opens the always registered with a trace property of the namespace `N`. -/
instance intoInv_alwaysIAs (s : Ordinal.{0}) (N : Namespace) (p : Code L)
    (T : TrProp (EventCfg Expr State Event)) : IntoInv (L.alwaysIAs s N p T) N := {}

set_option synthInstance.checkSynthOrder false in
/-- The accessor of an always registered with a trace property: the meaning of its code at the
knowledge of the goal. -/
instance intoAcc_alwaysIAs (s : Ordinal.{0}) (N : Namespace) (p : Code L)
    (T : TrProp (EventCfg Expr State Event)) {P : L.PredK} [p.Means P] {E : NSet Name}
    {G : L.Know} :
    IntoAcc (X := Unit) (L.alwaysIAs s N p T) (↑N ⊆ E) iprop(True)
      (L.fupdAt G E (E \ ↑N)) (L.fupdAt G (E \ ↑N) E)
      (fun _ => P G) (fun _ => P G) (fun _ => none) where
  into_acc hNE := by
    dsimp only [accessor, Option.getD]
    iintro #H -
    imod Level.alwaysIAs_acc hNE $$ H with ⟨HP, Hclose⟩
    imodintro
    iexists ()
    iframe HP
    iexact Hclose

/-- `iinv N with …` opens the always of the namespace `N`. -/
instance intoInv_alwaysI (s : Ordinal.{0}) (N : Namespace) (p : Code L) :
    IntoInv (L.alwaysI s N p) N := {}

set_option synthInstance.checkSynthOrder false in
/-- The accessor of an always: the meaning of its code at the knowledge of the goal. -/
instance intoAcc_alwaysI (s : Ordinal.{0}) (N : Namespace) (p : Code L) {P : L.PredK}
    [p.Means P] {E : NSet Name} {G : L.Know} :
    IntoAcc (X := Unit) (L.alwaysI s N p) (↑N ⊆ E) iprop(True)
      (L.fupdAt G E (E \ ↑N)) (L.fupdAt G (E \ ↑N) E)
      (fun _ => P G) (fun _ => P G) (fun _ => none) := by
  rw [Level.alwaysI_eq]; exact intoAcc_alwaysIAs s N p _

section OblInv
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- `iinv N with …` opens the invariant of an obligation of the namespace `N`. -/
instance intoInv_oblInv (N : Namespace) (k : OblId) (p p' : Code L) :
    IntoInv (L.oblInv N k p p') N := {}

set_option synthInstance.checkSynthOrder false in
/-- The accessor of the invariant of an obligation: the variant of the meanings of its codes at
the knowledge of the goal. -/
instance intoAcc_oblInv (N : Namespace) (k : OblId) (p p' : Code L) {P Q : L.PredK}
    [p.Means P] [p'.Means Q] {E : NSet Name} {G : L.Know} :
    IntoAcc (X := Unit) (L.oblInv N k p p') (↑N ⊆ E) iprop(True)
      (L.fupdAt G E (E \ ↑N)) (L.fupdAt G (E \ ↑N) E)
      (fun _ => Obl.variant k (P G) (Q G)) (fun _ => Obl.variant k (P G) (Q G))
      (fun _ => none) where
  into_acc hNE := by
    dsimp only [accessor, Option.getD]
    iintro #H -
    imod Level.oblInv_acc hNE $$ H with ⟨HV, Hclose⟩
    imodintro
    iexists ()
    iframe HV
    iexact Hclose

end OblInv

end Formula
end NoStepIndex
