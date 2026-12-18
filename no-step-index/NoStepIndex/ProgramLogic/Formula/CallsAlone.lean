module

public import NoStepIndex.Model.Formula.Single
public import NoStepIndex.ProgramLogic.Formula.Calls

/-! # The calls alone

The ask signature whose one slot holds the calls (`callsOnly`) and the theory of their validity
alone (`callsTheory`), with its installation and preservation of fitting found by instance search.
In such a theory the local call claims carry a family of claims of
`ProgramLogic/Knowledge/Claims.lean` (`callsView`) whose decoder and postconditions are read at
the extension of its knowledge (`extendLocal`, `Model/Formula/Single.lean`); what it knows is the
restriction of what the theory knows (`callsView_known`), so a library written over a family of
claims runs on the calls alone. See `docs/two-foundations.md` §5. -/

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
  (L : Level S (callsOnly Expr Val) B GF r)
  (J : CallSpec B GF Expr Val)

/-- The theory whose one validity is that of the calls against `J`. -/
abbrev callsTheory : Theory L :=
  Theory.single (callsValidity L J)

instance callsTheory_calls : Calls (callsTheory L J) J :=
  ⟨inferInstance⟩

instance callsTheory_preservesFits {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] [J.PreservesFits (Rank.succ r)] :
    (callsTheory L J).PreservesFits :=
  Theory.single_preservesFits (callsValidity_preservesFits L J _)

end CallsOnly

/-! ## The calls as a family of claims -/

section View
variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}}

open Formula.Notation

variable (L : Level S A B GF r) [FragmentIn (calls Expr Val) A] [Subsingleton A.Slot]

/-- The call claims of an ask signature that holds the calls alone, as a family of claims over the
local call claims: the decoder and the postconditions at the extension of its knowledge, the
masks and the expressions of `callsClaims`. Reducible, as `callsClaims`. -/
abbrev callsView : Claims B GF (Form S A) Expr Val
    (Local (calls Expr Val)) where
  dec H := L.dec (extendLocal H)
  mask a := callMask a
  expr a := callExpr a
  post H a v := L.eval (extendLocal H) (callPost a v)

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  [InvIn GF (Form S A)]

/-- The validity of the view is the validity of the calls on the local claims. -/
theorem callsView_valid (J : CallSpec B GF Expr Val) :
    (callsView L).valid L.bound J = (callsValidity L J).onLocal :=
  funext fun H => funext fun a =>
    congrArg (fun H' => (callsClaims L (extendLocal H)).valid L.bound J H' a)
      (restrictLocal_extendLocal H).symm

variable {L} in
/-- What the view knows is the restriction of what a theory with the calls installed knows. -/
theorem callsView_known (T : Theory L) {J : CallSpec B GF Expr Val} [Calls T J] :
    (callsView L).known L.bound J = restrictLocal T.known := by
  rw [T.restrictLocal_known (callsValidity L J)]
  exact congrArg Lattice.known (callsView_valid L J)

end View

end Formula
end NoStepIndex

end
