module

public import NoStepIndex.Examples.Sig.Mailbox
public import NoStepIndex.Examples.Sig.Var
public import NoStepIndex.Examples.Sig.Counter
public import NoStepIndex.Examples.Model.Formula.Sums

/-! # The core at every signature; signatures with a user's node, ghost constructor, first-order
resources, ask and rank

Instance search finds every part of the standard core at a variable signature, with no binder.

The user of the mailboxes (`Examples/Sig/Mailbox.lean`), the variables (`Examples/Sig/Var.lean`)
and the counter (`Examples/Sig/Counter.lean`) names them, and nothing else: `mailSig := heapSig
(ExtRes := GenMap MonoNat) (ExtGF := GNamed VarF) (extNodes := .single mailboxes)`. Instance
search finds the membership of the node and its installation (from the algebra that its library
declares), the variables in the ghost constructor, the monotone numbers in the base, and the
standard core; the clients proved at a variable signature are adequate at this one from every
state (`mailClient_adequate`, `varClient_adequate`, `counterClient_adequate`).

A first-order resource of the user's is in the base of the signature (`Sig.BaseOf.component`),
where a library asks it: `[Component A S.Base]`. The base is a definition, so that the heap of
the signature and the user's resources are found in one step each, and the heap is the
signature's even when the user's resources are a heap of the same type (`Sig.BaseOf.heapIn`).

A user's ask is named in the same way, `heapSig (extAsks := .single facts)`, its validity found
from the declaration of its library (`factSig`); a client at every signature with it stores the
claim of a fact in an invariant and uses it (`evenClient_wp`, `evenClient_adequate`).

A signature of a rank above `ω`, `heapSig (rank := Rank.succ ω)`, stores the propositions of the
rank `ω`: the client of the variables at that rank is adequate there (`varClient_omega_adequate`).

## Main statements
`mailSig`, `mailClient_adequate`, `varClient_adequate`, `counterClient_adequate`, `factSig`,
`evenClient_wp`, `evenClient_adequate`, `omegaSig`, `varClient_omega_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Extended
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open Ordinals Ordinals.Ordinal
open Mailbox Var Counter

/-! ## The core at a variable signature

Every part of the standard core is found at a variable signature, with no binder. -/

section Variable
variable {S : Sig}

/-- The invariants of the formulas are in the ghost constructor. -/
example : InvIn S.GF (Form S.nodes S.asks) := inferInstance

/-- The saved propositions of the formulas are in the ghost constructor. -/
example : GhostIn (GNamed (Over (Form S.nodes S.asks) SavedF)) S.GF := inferInstance

/-- The connectives are installed. -/
example : Connectives S.level Sig.El := inferInstance

/-- The handles, the calls against no call specification, the total calls and the stored updates
are installed, the theory preserves fitting, the bound contains `ω`, every finite rank and the
rank of the signature, and the interpretation at what is known is stratified. -/
example : Handles S.level ∧ Calls S.theory (∅ : CallSpec S.Base S.GF Exp Val) ∧
    TotalCalls S.theory Exp ∧ Updates S.theory ∧ S.theory.PreservesFits ∧
    RankIn ω S.bound ∧ RankIn 3 S.bound ∧ RankIn S.rank S.bound ∧
    Stratified (S.level.interp S.known) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end Variable

/-! ## The signature -/

/-- The signature of a user of the mailboxes, the variables and the counter. -/
abbrev mailSig : Sig :=
  heapSig (ExtRes := GenMap MonoNat) (ExtGF := GNamed VarF) (extNodes := .single mailboxes)

/-- The node is a node of the signature. -/
example : FragmentIn mailboxes mailSig.nodes := inferInstance

/-- Its algebra is installed, from the declaration of its library. -/
example : Mailboxes mailSig.level := inferInstance

/-- The variables are in the ghost constructor. -/
example : GhostIn (GNamed VarF) mailSig.GF := inferInstance

/-- The monotone numbers are in the base. -/
example : Component (GenMap MonoNat) mailSig.Base := inferInstance

/-- The connectives are installed. -/
example : Connectives mailSig.level Sig.El := inferInstance

/-- The handles, the calls against no call specification, the total calls and the stored updates
are installed, the theory preserves fitting, and the bound contains the rank `3`. -/
example : Handles mailSig.level ∧
    Calls mailSig.theory (∅ : CallSpec mailSig.Base mailSig.GF Exp Val) ∧
    TotalCalls mailSig.theory Exp ∧ Updates mailSig.theory ∧ mailSig.theory.PreservesFits ∧
    RankIn 3 mailSig.bound :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ## The clients, closed -/

/-- The client of the mailboxes is safe from every state and returns an injection. -/
theorem mailClient_adequate (σ : State) :
    Adequate mailClient σ (fun v => v = hl_val(injl(#())) ∨ ∃ m, v = hl_val(injr(&m))) := by
  refine Sig.wp_adequacy (S := mailSig) ?_ σ
  iapply pwp_wand
  isplitl []
  · iapply mailClient_wp (S := mailSig)
  iintro %v (%h | ⟨%m, %h, -⟩)
  · ipureintro; exact Or.inl h
  · ipureintro; exact Or.inr ⟨m, h⟩

/-- The client of the variables is safe from every state and returns `1`. -/
theorem varClient_adequate (σ : State) : Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := mailSig) varClient_wp σ

/-- The client of the counter is safe from every state and returns a number at least `1`. -/
theorem counterClient_adequate (σ : State) :
    Adequate counterClient σ (fun v => ∃ n : Nat, v = hl_val(#(n : Int)) ∧ 1 ≤ n) := by
  refine Sig.wp_adequacy (S := mailSig) ?_ σ
  iapply pwp_wand
  isplitl []
  · iapply counterClient_wp (S := mailSig)
  iintro %v %h
  ipureintro; exact h

/-! ## A user's ask -/

/-- The signature of a user of the facts of `Examples/Model/Formula/Sums.lean`, an ask whose
validity its library declares. -/
abbrev factSig : Sig := heapSig (extAsks := .single Formula.Sums.facts)

/-- The ask is an ask of the signature. -/
example : FragmentIn Formula.Sums.facts factSig.asks := inferInstance

/-- Its validity is installed in the theory, from the declaration of its library. -/
example : ValidityIn factSig.theory (Formula.Sums.factsValidity factSig.level) := inferInstance

section Ask
variable {S : Sig} [FragmentIn Formula.Sums.facts S.asks]
  [ValidityIn S.theory (Formula.Sums.factsValidity S.level)]

/-- The claim that the fact `φ` holds. -/
abbrev factClaim (φ : Prop) : S.Claim := Claim.inject (F := Formula.Sums.facts) ⟨⟨φ⟩, nofun⟩

/-- A fact that holds is known. -/
theorem known_fact {φ : Prop} (h : φ) : ⊢ S.known (factClaim φ) :=
  S.theory.known_inject_intro (Formula.Sums.factsValidity S.level) fun _ _ => pure_intro h

/-- A known fact holds. -/
theorem fact_of_known (φ : Prop) : S.known (factClaim φ) ⊢ ⌜φ⌝ :=
  S.theory.known_inject_elim (Formula.Sums.factsValidity S.level) _

/-- The namespace of the cell of even numbers. -/
abbrev evenN : Namespace := nroot.@"even"

/-- The cell `l` holds a number with the known fact that it is even. -/
abbrev evenCell (l : Loc) : S.Code :=
  Code.existsData.{0} fun n : Int =>
    Code.sep ↑(l ↦ hl_val(#n)) (Code.box known(factClaim (n % 2 = 0)))

/-- The client: it stores `0` and then `2` in a cell, and reads it. -/
def evenClient : Exp := hl(let l := ref(#0); l ← #2; !l)

/-- At every signature with the facts, the client reads an even number: the invariant of the
cell holds the known fact that its number is even, which the store renews and the load uses. -/
theorem evenClient_wp : ⊢ WP evenClient {{ v, ∃ n : Int, ⌜v = hl_val(#n) ∧ n % 2 = 0⌝ }} := by
  unfold evenClient
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc evenN (evenCell (S := S) l) $$ [Hl] with #Hinv
  · iexists 0
    iframe Hl
    imodintro
    iapply known_fact (by decide)
  wp_bind
  iinv Hinv with ⟨%n, Hl, -⟩ Hclose
  wp_store
  imod Hclose $$ [Hl]
  · iexists 2
    iframe Hl
    imodintro
    iapply known_fact (by decide)
  imodintro
  wp_pures
  iinv Hinv with ⟨%n, Hl, #Hf⟩ Hclose
  ihave %h := fact_of_known _ $$ Hf
  wp_load
  imod Hclose $$ [Hl]
  · iexists n
    iframe Hl Hf
  imodintro
  ipureintro
  exact ⟨n, rfl, h⟩

end Ask

/-- The client of the facts is safe at their signature from every state and reads an even
number. -/
theorem evenClient_adequate (σ : State) :
    Adequate evenClient σ (fun v => ∃ n : Int, v = hl_val(#n) ∧ n % 2 = 0) := by
  refine Sig.wp_adequacy (S := factSig) ?_ σ
  iapply pwp_wand
  isplitl []
  · iapply evenClient_wp (S := factSig)
  iintro %v %h
  ipureintro; exact h

/-! ## A rank above `ω` -/

/-- The signature of the rank above `ω`, with the variables. -/
abbrev omegaSig : Sig := heapSig (ExtGF := GNamed VarF) (rank := Rank.succ ω)

/-- Its bound contains the rank above `ω`. -/
example : RankIn (Rank.succ ω) omegaSig.bound := inferInstance

/-- The client of the variables, with a variable of the rank `ω`, is safe at it from every state
and returns `1`. -/
theorem varClient_omega_adequate (σ : State) :
    Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (varClient_wpAt (S := omegaSig) ω) σ

/-! ## The base: the user's resources and the heap -/

/-- At a variable signature, the library of the counter asks the monotone numbers in the base. -/
example {S : Sig} [Component (GenMap MonoNat) S.Base] : S.iProp :=
  monoNatLb (B := S.Base) 0 0

/-- A component of the user's resources is one of the base. -/
example {S : Sig} [Component (GenMap MonoNat) S.ExtRes] : Component (GenMap MonoNat) S.Base :=
  inferInstance

-- A signature with no resources of the user's has no monotone numbers in its base.
/--
error: failed to synthesize
  Component (GenMap MonoNat) factSig.Base

Hint: Additional diagnostic information may be available using the `set_option diagnostics true`
command.
-/
#guard_msgs (whitespace := lax) in
#synth Component (GenMap MonoNat) factSig.Base

-- The heap of a signature is the signature's, even when the user's resources are a heap of the
-- same type: the base is a definition, whose instance gives the heap in one step.
/-- info: Sig.BaseOf.heapIn -/
#guard_msgs in
#synth HeapIn Loc (Option Val) (heapSig (ExtRes := HeapCam Loc (Option Val))).Base

end Examples.Interface.Extended
end NoStepIndex

end
