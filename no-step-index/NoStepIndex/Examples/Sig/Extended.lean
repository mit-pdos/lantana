module

public import NoStepIndex.Examples.Sig.Mailbox
public import NoStepIndex.Examples.Sig.Var
public import NoStepIndex.Examples.Model.Formula.Sums
public import Iris.Algebra.Numbers

/-! # The core at every signature; a signature with a user's node, ghost constructor and
first-order resources

Instance search finds every part of the standard core at a variable signature, with no binder.

The user of the mailboxes (`Examples/Sig/Mailbox.lean`) and of the variables
(`Examples/Sig/Var.lean`) names them, and nothing else: `mailSig := heapSig (GF := GNamed VarF)
(nodes := .single mailboxes)`. Instance search finds the membership of the node and its
installation (from the algebra that its library declares), the variables in the ghost
constructor, and the standard core; the clients proved at a variable signature are adequate at
this one from every state (`mailClient_adequate`, `varClient_adequate`).

A user's ask is named in the same way, `heapSig (asks := .single facts)`, its validity found
from the declaration of its library (`factSig`). A first-order resource beside the heap is the
base's: `heapSig (Res := A)`, whose base
`HeapBase A` contains `A` (`Component A S.base`); a library at a variable signature asks
`[Component A S.Res]`, from which `Component A S.base` is found.

## Main statements
`mailSig`, `mailClient_adequate`, `varClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.Extended
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open Ordinals Ordinals.Ordinal
open Mailbox Var

/-! ## The core at a variable signature

Every part of the standard core is found at a variable signature, with no binder. -/

section Variable
variable {S : NoStepIndex.Sig}

/-- The invariants of the formulas are in the ghost constructor. -/
example : InvIn S.GF (Form S.nodes S.asks) := inferInstance

/-- The saved propositions of the formulas are in the ghost constructor. -/
example : GhostIn (GNamed (Over (Form S.nodes S.asks) SavedF)) S.GF := inferInstance

/-- The connectives are installed. -/
example : Connectives S.level NoStepIndex.Sig.El := inferInstance

/-- The handles, the calls against no call specification, the total calls and the stored updates
are installed, the theory preserves fitting, the bound contains `ω`, every finite rank and the
rank of the signature, and the interpretation at what is known is stratified. -/
example : Handles S.level ∧ Calls S.theory (∅ : CallSpec S.base S.GF Exp Val) ∧
    TotalCalls S.theory Exp ∧ Updates S.theory ∧ S.theory.PreservesFits ∧
    RankIn ω S.bound ∧ RankIn 3 S.bound ∧ RankIn S.rank S.bound ∧
    Stratified (S.level.interp S.known) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end Variable

/-! ## The signature -/

/-- The signature of a user of the mailboxes and the variables. -/
abbrev mailSig : NoStepIndex.Sig := heapSig (GF := GNamed VarF) (nodes := .single mailboxes)

/-- The node is a node of the signature. -/
example : FragmentIn mailboxes mailSig.nodes := inferInstance

/-- Its algebra is installed, from the declaration of its library. -/
example : Mailboxes mailSig.level := inferInstance

/-- The variables are in the ghost constructor. -/
example : GhostIn (GNamed VarF) mailSig.GF := inferInstance

/-- The connectives are installed. -/
example : Connectives mailSig.level NoStepIndex.Sig.El := inferInstance

/-- The handles, the calls against no call specification, the total calls and the stored updates
are installed, the theory preserves fitting, and the bound contains the rank `3`. -/
example : Handles mailSig.level ∧
    Calls mailSig.theory (∅ : CallSpec mailSig.base mailSig.GF Exp Val) ∧
    TotalCalls mailSig.theory Exp ∧ Updates mailSig.theory ∧ mailSig.theory.PreservesFits ∧
    RankIn 3 mailSig.bound :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ## The clients, closed -/

/-- The client of the mailboxes is safe from every state and returns an injection. -/
theorem mailClient_adequate (σ : State) :
    Adequate mailClient σ (fun v => v = hl_val(injl(#())) ∨ ∃ m, v = hl_val(injr(&m))) := by
  refine NoStepIndex.Sig.wp_adequacy (S := mailSig) ?_ σ
  iapply pwp_wand
  isplitl []
  · iapply mailClient_wp (S := mailSig)
  iintro %v (%h | ⟨%m, %h, -⟩)
  · ipureintro; exact Or.inl h
  · ipureintro; exact Or.inr ⟨m, h⟩

/-- The client of the variables is safe from every state and returns `1`. -/
theorem varClient_adequate (σ : State) : Adequate varClient σ (fun v => v = hl_val(#1)) :=
  NoStepIndex.Sig.wp_adequacy (S := mailSig) varClient_wp σ

/-! ## A user's ask -/

/-- The signature of a user of the facts of `Examples/Model/Formula/Sums.lean`, an ask whose
validity its library declares. -/
abbrev factSig : NoStepIndex.Sig := heapSig (asks := .single Formula.Sums.facts)

/-- The ask is an ask of the signature. -/
example : FragmentIn Formula.Sums.facts factSig.asks := inferInstance

/-- Its validity is installed in the theory, from the declaration of its library. -/
example : ValidityIn factSig.theory (Formula.Sums.factsValidity factSig.level) := inferInstance

/-! ## First-order resources -/

/-- The first-order resources of `heapSig (Res := MaxNat)` are in its base. -/
example : Component MaxNat (heapSig (Res := MaxNat)).base := inferInstance

/-- At a variable signature, a component of the first-order resources is one of the base. -/
example {S : NoStepIndex.Sig} [Component MaxNat S.Res] : Component MaxNat S.base := inferInstance

end Examples.Sig.Extended
end NoStepIndex

end
