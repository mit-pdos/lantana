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

/-- The ask signature whose one slot holds the calls. Its universe comes first, as that of
`calls`. -/
abbrev callsOnly.{m, l} (Expr Val : Type l) : Signature.{max m l} :=
  Signature.single (calls.{m} Expr Val)

universe u v l

/-! ## The theory of the calls alone -/

section CallsOnly
variable {I : Type u} [Rank I] {Expr Val : Type l}
  {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I} [InvIn GF (Form S (callsOnly.{max u v} Expr Val))]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  (L : Level S (callsOnly.{max u v} Expr Val) B GF r)
  (J : CallSpec (IProp I B GF) Name Expr Val)

/-- The theory whose one validity is that of the calls against `J`. -/
abbrev callsTheory : Theory L :=
  Theory.single (callsValidity L J)

instance callsTheory_calls : Calls (callsTheory L J) J :=
  ⟨inferInstance⟩

instance callsTheory_preservesFits {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] [J.PreservesFits (Rank.succ r)] :
    (callsTheory L J).PreservesFits :=
  Theory.single_preservesFits (callsValidity_preservesFits L J _)

end CallsOnly

/-! ## The calls as a family of claims -/

section View
variable {I : Type u} [Rank I] {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

variable (L : Level S A B GF r) [FragmentIn (calls.{max u v} Expr Val) A] [Subsingleton A.Slot]

/-- The call claims of an ask signature that holds the calls alone, as a family of claims over the
local call claims: the decoder and the postconditions at the extension of its knowledge, the
masks and the expressions of `callsClaims`. Reducible, as `callsClaims`. -/
abbrev callsView : Claims (IProp I B GF) Name (Label I B GF (Form S A)) Expr Val
    (Local (calls.{max u v} Expr Val)) where
  dec H := L.dec (extendLocal H)
  mask a := callMask a
  expr a := callExpr a
  post H a v := L.eval (extendLocal H) (callPost a v)

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [InvIn GF (Form S A)]

/-- The validity of the view is the validity of the calls on the local claims. -/
theorem callsView_valid (J : CallSpec (IProp I B GF) Name Expr Val) :
    (callsView L).valid L.domain J = (callsValidity L J).onLocal :=
  funext fun H => funext fun a =>
    congrArg (fun H' => (callsClaims L (extendLocal H)).valid L.domain J H' a)
      (restrictLocal_extendLocal H).symm

variable {L} in
/-- What the view knows is the restriction of what a theory with the calls installed knows. -/
theorem callsView_known (T : Theory L) {J : CallSpec (IProp I B GF) Name Expr Val} [Calls T J] :
    (callsView L).known L.domain J = restrictLocal T.known := by
  rw [T.restrictLocal_known (callsValidity L J)]
  exact congrArg Lattice.known (callsView_valid L J)

end View

end Formula
end NoStepIndex

end
