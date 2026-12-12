module

public import NoStepIndex.ProgramLogic.Judgment.Licence
public import NoStepIndex.Model.Tokens.InvFam

/-! # A table of tokens is a consistent knowledge

The tokens of a registry are a knowledge that grows at run time: `tok γ h` says that the
instance `h` is in it, a new instance is added by a ghost update (`invFam_register`,
`NoStepIndex/Model/Tokens/InvFam.lean`), and nothing is ever removed. It is not what is known
for a validity (`known`, `NoStepIndex/Model/Knowledge/BIKnowledge.lean`): that is one proposition,
fixed before the program runs, and a token is allocated for an instance chosen at run time.

What the two have in common is the licence and its closing. The licence of the tokens is the
family over them of the calls of each instance (`CallSpec.family (tok γ) C`,
`NoStepIndex/ProgramLogic/Judgment/Licence.lean`). The knowledge is *consistent* when what each
token promises is kept: here, when an invariant family holds a persistent handle `P h` for every
registered `h`, and the handle of `h` implements the calls of `h`. Then the invariant family
implements the licence (`CallSpec.Implements.invFam`), and linking removes it
(`CallSpec.pwpAt_link_names`, `NoStepIndex/ProgramLogic/Level/Level.lean`). Compare
`Claims.Consistent.impl` (`NoStepIndex/ProgramLogic/Knowledge/Claims.lean`), the same statement for a
knowledge of claims.

`NoStepIndex/Examples/ProgramLogic/Static/TaskQueueStatic.lean` uses the theorem as it is. A table whose
bodies are not the handles themselves (a body that decodes its index,
`NoStepIndex/Examples/ProgramLogic/Static/LockStatic.lean`; entries that are used once,
`NoStepIndex/Examples/ProgramLogic/Tokens/Closures.lean`) gives its own lookup to
`CallSpec.Implements.family`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v w

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {H : Type w}
  [TokenG (IProp I B GF) H]
  [∀ γ (hs : List H), HasRank (TokenG.tokAuth γ hs : IProp I B GF) Rank.zero]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {S T₀ : NSet (IName I)}
  {N : Name → Prop} {γ : Nat} {P : H → IProp I B GF} {r : I} [∀ h, HasRank (P h) r]
  {J J' : Iface (IProp I B GF) (IName I) Expr Val}

/-- **A table of tokens is consistent.** An invariant family of persistent handles implements
the family, over its tokens, of the calls that each handle implements, with any names `T₀` that
contain the names of the family: the lookup of `CallSpec.Implements.family` is
`invFam_lookup`. -/
theorem CallSpec.Implements.invFam {C : H → CallSpec (IProp I B GF) (IName I) Expr Val}
    [∀ h, Persistent (P h)] (himpl : ∀ h, (C h).Implements S (dec D) J T₀ (P h) J')
    (hN : NSet.Subset (nspace r N) T₀) :
    (CallSpec.family (TokenG.tok γ) C).Implements S (dec D) J T₀ (invFam N γ P) J' :=
  CallSpec.Implements.family himpl fun _ _ _ hT hE =>
    invFam_lookup
      (NSet.Subset.trans (NSet.Subset.trans hN hT) (NSet.subset_union_right _ _))
      (NSet.Subset.trans (NSet.Subset.trans hN hT) hE)

end

end NoStepIndex

end
