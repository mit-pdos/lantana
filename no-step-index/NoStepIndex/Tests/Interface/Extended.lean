module

public import NoStepIndex.Examples.RecursiveMailbox
public import NoStepIndex.Tests.Interface.Var
public import NoStepIndex.Examples.CounterClient
public import NoStepIndex.Tests.Model.Formula.Sums

/-! # The core at every signature, and signatures with a user's extensions

Instance search finds the standard core at a variable signature, and the user's node, ghost
constructor, first-order resources, ask and rank at signatures that name them (`mailSig`,
`factSig`, `omegaSig`), whose clients are adequate from every state. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Extended
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open Ordinals Ordinals.Ordinal
open Examples.RecursiveMailbox Var
open Tests.Model.Formula.Sums (facts factsValidity)

/-! ## The core at a variable signature -/

section Variable
variable {S : Sig}

example : InvIn S.GF (Form S.nodes S.asks) := inferInstance

example : GhostIn (GNamed (Over (Form S.nodes S.asks) SavedF)) S.GF := inferInstance

example : Connectives S.level Sig.El := inferInstance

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

example : FragmentIn mailboxes mailSig.nodes := inferInstance

/-- The node's algebra is installed, from the declaration of its library. -/
example : AlgebraIn mailSig.level mailboxAlgebra := inferInstance

example : GhostIn (GNamed VarF) mailSig.GF := inferInstance

example : Component (GenMap MonoNat) mailSig.Base := inferInstance

example : Connectives mailSig.level Sig.El := inferInstance

example : Handles mailSig.level ∧
    Calls mailSig.theory (∅ : CallSpec mailSig.Base mailSig.GF Exp Val) ∧
    TotalCalls mailSig.theory Exp ∧ Updates mailSig.theory ∧ mailSig.theory.PreservesFits ∧
    RankIn 3 mailSig.bound :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ## The clients, closed -/

theorem varClient_adequate (σ : State) : Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := mailSig) varClient_wp σ

example (σ : State) :
    Adequate Examples.CounterClient.counterClient σ
      (fun v => ∃ n : Nat, v = hl_val(#n) ∧ 2 ≤ n) :=
  Sig.triple_adequacy (S := mailSig) Examples.CounterClient.counterClient_spec σ

/-! ## A user's ask -/

/-- The signature of a user of the facts of `Tests/Model/Formula/Sums.lean`, an ask. -/
abbrev factSig : Sig := heapSig (extAsks := .single facts)

example : FragmentIn facts factSig.asks := inferInstance

/-- The ask's validity is installed in the theory, from the declaration of its library. -/
example : ValidityIn factSig.theory (factsValidity factSig.level) := inferInstance

section Ask
variable {S : Sig} [FragmentIn facts S.asks]
  [ValidityIn S.theory (factsValidity S.level)]

/-- The claim that the fact `φ` holds. -/
abbrev factClaim (φ : Prop) : S.Claim := Claim.inject (F := facts) ⟨⟨φ⟩, nofun⟩

theorem known_fact {φ : Prop} (h : φ) : ⊢ S.known (factClaim φ) :=
  S.theory.known_inject_intro (factsValidity S.level) fun _ _ => pure_intro h

theorem fact_of_known (φ : Prop) : S.known (factClaim φ) ⊢ ⌜φ⌝ :=
  S.theory.known_inject_elim (factsValidity S.level) _

/-- The namespace of the cell of even numbers. -/
abbrev evenN : Namespace := nroot.@"even"

/-- The cell `l` holds a number with the known fact that it is even. -/
abbrev evenCell (l : Loc) : S.Code :=
  Code.existsData.{0} fun n : Int =>
    Code.sep ↑(l ↦ hl_val(#n)) (Code.box known(factClaim (n % 2 = 0)))

/-- The client: it stores `0` and then `2` in a cell, and reads it. -/
def evenClient : Exp := hl(let l := ref(#0); l ← #2; !l)

/-- The invariant holds the known fact that its number is even; the store renews it. -/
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

example : RankIn (Rank.succ ω) omegaSig.bound := inferInstance

/-- The client of the variables with a variable of the rank `ω`. -/
theorem varClient_omega_wp : ⊢@{omegaSig.iProp} WP varClient {{ v, ⌜v = hl_val(#1)⌝ }} :=
  varClient_wpAt ω

/-! ## The base: the user's resources and the heap -/

/-- The library of the counter asks the monotone numbers in the base. -/
example {S : Sig} [Component (GenMap MonoNat) S.Base] : S.iProp :=
  monoNatLb (B := S.Base) 0 0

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

-- The heap is the signature's even when the user's resources are a heap of the same type.
/-- info: Sig.BaseOf.heapIn -/
#guard_msgs in
#synth HeapLangIn (heapSig (ExtRes := HeapR Loc (Option Val) HeapLang.HeapF)).Base

end Tests.Interface.Extended
end NoStepIndex

end
