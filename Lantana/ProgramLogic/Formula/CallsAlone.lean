/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Formula.Single
public import Lantana.ProgramLogic.Formula.Calls

/-! # The live calls alone

The theory of the validity of the live calls alone (`callsTheory`). In it the local call claims
carry a family of claims (`callsView`) that knows what the theory knows (`callsView_known`), so a
library written over a family of claims runs on the live calls alone. See
`docs/two-foundations.md` §5.

## Main statements
`callsTheory`, `callsView_known` -/

@[expose] public noncomputable section

namespace Lantana
namespace Formula
open Iris Iris.BI ORA NoStepIndex NoStepIndex.Formula
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)

/-- The ask signature whose one slot holds the live calls. -/
abbrev callsOnly (Expr Val : Type) : Signature.{3} :=
  Signature.single (liveCalls Expr Val)

/-! ## The theory of the live calls alone -/

section CallsOnly
variable {Expr Val : Type} {S : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}} [InvIn GF (Form S (callsOnly Expr Val))] {Idx : Type}
  [ModelIn Idx B] {State Event Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]
  (L : Level S (callsOnly Expr Val) B GF r) (J : LCallSpec B GF Expr Val)

/-- The theory whose one validity is that of the live calls against `J`; it preserves fitting by
the instances of the sums when `J` does. -/
abbrev callsTheory : Theory L :=
  (Validities.single (callsValidity L J)).theory

/-- The live calls are installed in the theory of the live calls alone. -/
instance callsTheory_calls : LiveCalls (callsTheory L J) J :=
  ⟨inferInstance⟩

end CallsOnly

/-! ## The live calls as a family of claims -/

section View
variable {Expr Val : Type} {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}}

variable (L : Level S A B GF r) [FragmentIn (liveCalls Expr Val) A] [Subsingleton A.Slot]

/-- The call claims of an ask signature that holds the live calls alone, as a family of claims
over the local call claims, read at the extension of its knowledge. Reducible, as
`callsClaims`. -/
abbrev callsView : LClaims B GF (Form S A) Expr Val (L.Local (liveCalls Expr Val)) where
  dec H := L.dec (extendLocal H)
  mask a := callMask a
  expr a := callExpr a
  pre H a i := L.eval (extendLocal H) (callPre a i)
  post H a i v := L.eval (extendLocal H) (callPost a i v)

variable {State Event : Type} [Language Expr State Event Val] [InvIn GF (Form S A)] {Idx : Type}
  [ModelIn Idx B] {Ectx : Type} [EvContext Expr Ectx] [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]

theorem callsView_valid (J : LCallSpec B GF Expr Val) :
    (callsView L).valid L.bound J = (callsValidity L J).onLocal :=
  funext fun H => funext fun a =>
    congrArg (fun H' => (callsClaims L (extendLocal H)).valid L.bound J H' a)
      (restrictLocal_extendLocal H).symm

variable {L} in
/-- The family of the live calls alone knows what the theory knows. -/
theorem callsView_known (T : Theory L) {J : LCallSpec B GF Expr Val} [LiveCalls T J] :
    (callsView L).known L.bound J = restrictLocal T.known := by
  rw [T.restrictLocal_known (callsValidity L J)]
  exact congrArg Lattice.known (callsView_valid L J)

end View

end Formula
end Lantana

end
