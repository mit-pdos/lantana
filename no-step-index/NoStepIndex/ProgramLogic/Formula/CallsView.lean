module

public import NoStepIndex.ProgramLogic.Formula.Calls

/-! # The calls alone, as a family of claims

In a theory whose ask signature has one slot, holding the calls, the local call claims carry a
family of claims of `ProgramLogic/Knowledge/Claims.lean` (`callsView`) whose decoder and
postconditions are read at the extension of its knowledge (`extendLocal`,
`Model/Formula/Single.lean`). Its validity is that of the calls on the local claims
(`callsView_valid`), so what it knows is the restriction of what the theory knows
(`Theory.restrictLocal_known`): a library over a family of claims runs on the calls of the
theory, with no formula, reading or weakest precondition of its own. See
`docs/two-foundations.md` §5.

## Main statements

`callsView_valid` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

section View
variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

variable (L : Level S A B GF r) (masks : MaskMap r M) [FragmentIn (calls M Expr Val) A]
  [Subsingleton A.Slot]

/-- The call claims of an ask signature that holds the calls alone, as a family of claims over the
local call claims: the decoder and the postconditions at the extension of its knowledge, the
masks and the expressions of `callsClaims`. Reducible, as `callsClaims`. -/
abbrev callsView : Claims (IProp I B GF) (IName I) (Label I B GF (Form S A)) Expr Val
    (Local (calls M Expr Val)) where
  dec H := L.dec (extendLocal H)
  mask a := masks.read (callMask a)
  expr a := callExpr a
  post H a v := L.eval (extendLocal H) (callPost a v)

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [InvIn GF (Form S A)]

/-- The validity of the view is the validity of the calls on the local claims. -/
theorem callsView_valid (J : CallSpec (IProp I B GF) (IName I) Expr Val) :
    (callsView L masks).valid L.domain J = (callsValidity L masks J).onLocal :=
  funext fun H => funext fun a =>
    congrArg (fun H' => (callsClaims L masks (extendLocal H)).valid L.domain J H' a)
      (restrictLocal_extendLocal H).symm

end View

end Formula
end NoStepIndex

end
