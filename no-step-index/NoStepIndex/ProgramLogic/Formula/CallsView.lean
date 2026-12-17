import NoStepIndex.ProgramLogic.Formula.Calls

/-! # The calls alone, as a family of claims

In an assembly whose ask signature has one slot, holding the calls, a knowledge on the keys and a
family on the local call claims are the same: the restriction along the injection
(`restrictLocal`) and the extension along its inverse (`extendLocal`), of
`Model/Formula/Syntax.lean`, are inverse to each other.
The local call claims then carry a family of claims of `ProgramLogic/Knowledge/Claims.lean`
(`callsView`) whose decoder and postconditions are read at the extension of its knowledge. The
two maps carry the validity of the theory to that of the family and back, so they carry the
global knowledges, and what the family knows is the restriction of what the theory knows. The
family is a view of the theory, with no formula, reading or weakest precondition of its own: a
library over a family of claims runs on it, and what the library proves at what the family knows
holds at what the theory knows (`Theory.extendLocal_known`). See `docs/two-foundations.md` §5.

## Main statements

`Theory.restrictLocal_valid`, `Theory.generated_restrictLocal`, `Theory.generated_extendLocal`,
`Theory.restrictLocal_known`, `Theory.extendLocal_known` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

/-! ## The view -/

section View
variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

section Family
variable (L : Level S A B GF r) (masks : MaskMap r M) [FragmentIn (calls M Expr Val) A]
  [Subsingleton A.Slot]

/-- The call claims of an assembly whose asks are the calls alone, as a family of claims over the
local call claims: the decoder and the postconditions at the extension of its knowledge, the
masks and the expressions of `callsClaims`. Reducible, as `callsClaims`. -/
abbrev callsView : Claims (IProp I B GF) (IName I) (Label I B GF (Form S A)) Expr Val
    (Local (calls M Expr Val)) where
  dec H := L.dec (extendLocal H)
  mask a := masks.read (callMask a)
  expr a := callExpr a
  post H a w := L.eval (extendLocal H) (callPost a w)

theorem callsView_dec (H : Local (calls M Expr Val) → IProp I B GF) :
    (callsView (Expr := Expr) (Val := Val) L masks).dec H = L.dec (extendLocal H) :=
  rfl

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [InvIn GF (Form S A)]

theorem callsView_valid (J : CallSpec (IProp I B GF) (IName I) Expr Val)
    (H : Local (calls M Expr Val) → IProp I B GF) (a : Local (calls M Expr Val)) :
    (callsView L masks).valid L.domain J H a =
      (callsClaims L masks (extendLocal H)).valid L.domain J H a :=
  rfl

end Family

/-! ## The view of a theory -/

section Installed
variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [InvIn GF (Form S A)] [Subsingleton A.Slot] {L : Level S A B GF r} (masks : MaskMap r M)
  (T : Theory L) (J : CallSpec (IProp I B GF) (IName I) Expr Val) [FragmentIn (calls M Expr Val) A]
  [Calls T masks J]

/-- The restriction of the validity of the theory at `G` is the validity of the view at the
restriction of `G`. -/
theorem Theory.restrictLocal_valid (G : Know) :
    restrictLocal (T.valid G) = (callsView L masks).valid L.domain J (restrictLocal G) :=
  funext fun a => by
    show T.valid G (Claim.inject a) = _
    rw [T.valid_call masks J, callsView_valid, extendLocal_restrictLocal]

theorem Theory.extendLocal_valid (H : Local (calls M Expr Val) → IProp I B GF) :
    extendLocal ((callsView L masks).valid L.domain J H) = T.valid (extendLocal H) := by
  have e := congrArg extendLocal (T.restrictLocal_valid masks J (extendLocal H))
  rw [restrictLocal_extendLocal, extendLocal_restrictLocal] at e
  exact e.symm

/-- The restriction of a global knowledge of the theory is a global knowledge of the view. -/
theorem Theory.generated_restrictLocal {G : Know} (hG : T.Generated G) :
    (callsView L masks).Generated L.domain J (restrictLocal G) :=
  Lattice.Generated.comp Claim.inject (T.restrictLocal_valid masks J) hG

/-- The extension of a global knowledge of the view is a global knowledge of the theory. -/
theorem Theory.generated_extendLocal {H : Local (calls M Expr Val) → IProp I B GF}
    (hH : (callsView L masks).Generated L.domain J H) : T.Generated (extendLocal H) :=
  Lattice.Generated.comp Claim.project (T.extendLocal_valid masks J) hH

/-- What the view knows is the restriction of what the theory knows. -/
theorem Theory.restrictLocal_known :
    restrictLocal T.known = (callsView L masks).known L.domain J :=
  Lattice.le_antisymm
    (Lattice.le_trans
      (fun a => (T.generated_extendLocal masks J Claims.generated_known).known_le (Claim.inject a))
      (Lattice.le_of_eq (restrictLocal_extendLocal _)))
    (Lattice.Generated.known_le (T.generated_restrictLocal masks J T.generated_known))

/-- The extension of what the view knows is what the theory knows. -/
theorem Theory.extendLocal_known :
    extendLocal ((callsView L masks).known L.domain J) = T.known := by
  rw [← T.restrictLocal_known masks J, extendLocal_restrictLocal]

end Installed

end View

end Formula
end NoStepIndex

end
