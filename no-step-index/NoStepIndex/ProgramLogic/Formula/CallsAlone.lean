module

public import NoStepIndex.Model.Formula.Single
public import NoStepIndex.ProgramLogic.Formula.Calls

/-! # The calls alone

The theory of the validity of the calls alone (`callsTheory`). In it the local call claims carry a
family of claims (`callsView`) that knows what the theory knows (`callsView_known`), so a library
written over a family of claims runs on the calls alone. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

/-- The ask signature whose one slot holds the calls. -/
abbrev callsOnly (Expr Val : Type) : Signature.{1} :=
  Signature.single (calls Expr Val)

/-! ## The theory of the calls alone -/

section CallsOnly
variable {Expr Val : Type} {S : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}} [InvIn GF (Form S (callsOnly Expr Val))]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  (L : Level S (callsOnly Expr Val) B GF r) (J : CallSpec B GF Expr Val)

/-- The theory whose one validity is that of the calls against `J`; it preserves fitting by the
instances of the sums when `J` does. -/
abbrev callsTheory : Theory L :=
  (Validities.single (callsValidity L J)).theory

instance callsTheory_calls : Calls (callsTheory L J) J :=
  ⟨inferInstance⟩

end CallsOnly

/-! ## The calls as a family of claims -/

section View
variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}}

variable (L : Level S A B GF r) [FragmentIn (calls Expr Val) A] [Subsingleton A.Slot]

/-- The call claims of an ask signature that holds the calls alone, as a family of claims over the
local call claims, read at the extension of its knowledge. Reducible, as `callsClaims`. -/
abbrev callsView : Claims B GF (Form S A) Expr Val (L.Local (calls Expr Val)) where
  dec H := L.dec (extendLocal H)
  mask a := callMask a
  expr a := callExpr a
  pre H a := L.eval (extendLocal H) (callPre a)
  post H a v := L.eval (extendLocal H) (callPost a v)

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  [InvIn GF (Form S A)]

theorem callsView_valid (J : CallSpec B GF Expr Val) :
    (callsView L).valid L.bound J = (callsValidity L J).onLocal :=
  funext fun H => funext fun a =>
    congrArg (fun H' => (callsClaims L (extendLocal H)).valid L.bound J H' a)
      (restrictLocal_extendLocal H).symm

variable {L} in
theorem callsView_known (T : Theory L) {J : CallSpec B GF Expr Val} [Calls T J] :
    (callsView L).known L.bound J = restrictLocal T.known := by
  rw [T.restrictLocal_known (callsValidity L J)]
  exact congrArg Lattice.known (callsView_valid L J)

end View

end Formula
end NoStepIndex

end
