import NoStepIndex.ProgramLogic.Judgment.Link
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # A client linked with a library it does not see

The library is a counter: its cell holds a natural number, kept in a private invariant of the
least rank in the namespace of the even names (`counterInv`), whose handle is persistent. Its two
operations are specified without the cell (`counterSpec`, a union): `incrV c` returns `#()` and
`readV c` returns a natural number. The client calls `incrV` twice and `readV` once against the
specification alone, over any names (`client_spec`). From the handle, each call takes its β-step
and then opens the invariant around its atomic accesses (`counter_step`). `CallSpec.pwp_link`
links the client, over the names outside the library's, with the counter allocated before it
(`main_closed`), and adequacy applies (`main_safe`). -/

noncomputable section

namespace NoStepIndex
namespace Knowledge.HiddenLibrary
open Iris BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The specification and the client -/

/-- The increment: `λ c, c ← !c + #1`. -/
def incrV : Val := hl_val(λ c, c ← !c + #1)

/-- The read: `λ c, !c`. -/
def readV : Val := hl_val(λ c, !c)

/-- The client: two increments and one read of the counter it is given. -/
def clientV : Val := hl_val(λ c, v(&incrV) c; v(&incrV) c; v(&readV) c)

section client

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]

/-- The increments of `c`: `incrV c` returns `#()`. -/
abbrev incrSpec (c : Val) : CallSpec PROP Nm Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&incrV) v(&c))⌝ ∗ Q hl_val(#()))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, HQ⟩, HQ'⟩
    isplitr
    · ipureintro; exact he
    · iapply HQ'
      iexact HQ
  not_value _ _ _ _ := by
    iintro ⟨%he, -⟩
    ipureintro; subst he; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The reads of `c`: `readV c` returns a natural number. -/
abbrev readSpec (c : Val) : CallSpec PROP Nm Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&readV) v(&c))⌝ ∗ ∀ n : Nat, Q hl_val(#(n : Int)))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, HQ⟩, HQ'⟩
    isplitr
    · ipureintro; exact he
    · iintro %n
      iapply HQ'
      iapply HQ
  not_value _ _ _ _ := by
    iintro ⟨%he, -⟩
    ipureintro; subst he; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The specification of the counter `c`: its two operations. -/
abbrev counterSpec (c : Val) : CallSpec PROP Nm Exp Val := incrSpec c ∪ readSpec c

/-- The client against the specification alone, over any names: it returns a natural number. -/
theorem client_spec {S E : NSet Nm} {d : K → PROP} (c : Val) :
    ⊢ pwp S d (counterSpec c) ⊥ E hl(v(&clientV) v(&c))
      (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) := by
  hl_rec
  iapply pwp_seq
  iapply CallSpec.gwp_call_le CallSpec.le_union_left
  isplitr
  · ipureintro; rfl
  hl_pures
  iapply pwp_seq
  iapply CallSpec.gwp_call_le CallSpec.le_union_left
  isplitr
  · ipureintro; rfl
  hl_pures
  iapply CallSpec.gwp_call_le CallSpec.le_union_right
  isplitr
  · ipureintro; rfl
  iintro %n
  ipureintro
  exact ⟨n, rfl⟩

end client

/-! ## The library -/

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions: the tower at the natural ranks, with no names. -/
abbrev HProp : Type := IProp Nat Base (Over NoNames RegF)

/-- The names of the library: the even local names of the least rank. -/
abbrev libNames : NSet (IName Nat) := nspace Rank.zero fun i => i % 2 = 0

/-- The names of the client: all the others. -/
abbrev clientNames : NSet (IName Nat) := NSet.diff NSet.univ libNames

/-- The body of the invariant of the counter at the cell `l`: it holds a natural number. -/
abbrev counterBody (l : Loc) : HProp := iprop(∃ n : Nat, l ↦# (n : Int))

/-- The private invariant of the counter, of the least rank, in the library's names. -/
abbrev counterInv (l : Loc) : HProp := invP (fun i => i % 2 = 0) (counterBody l) (r := Rank.zero)

variable {D : (r : Nat) → NoNames (Carrier Base (Over NoNames RegF) r) → HProp}

/-- The implementation of the counter `#l`, from the handle: each call, at a mask that contains
the library's names, takes its β-step, then opens the invariant around its atomic accesses, over
any domain that contains those names and into a judgment against any specification. -/
theorem counter_step {S E : NSet (IName Nat)} {J : CallSpec HProp (IName Nat) Exp Val}
    (hS : NSet.Subset libNames S) (hE : NSet.Subset libNames E) (l : Loc)
    (W : NSet (IName Nat) × Exp × (Val → HProp) → HProp) (e : Exp) (Q : Val → HProp) :
    counterInv l ∗ (counterSpec hl_val(#l)).spec W E e Q ⊢
      wpStep S (dec D) ∅ (fun a => pwp S (dec D) J ⊥ a.1 a.2.1 a.2.2) (E, e, Q) := by
  show iprop(_ ∗ ((⌜e = _⌝ ∗ Q _) ∨ (⌜e = _⌝ ∗ ∀ n : Nat, Q _))) ⊢ _
  iintro ⟨#HI, ⟨%he, HQ⟩ | ⟨%he, HQ⟩⟩
  · subst he
    iapply wpPre_wpStep
    iapply wpPre_pure_step (e₂ := hl(#l ← !#l + #1))
      (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    hl_bind
    imod invP_acc hS hE $$ HI with ⟨⟨%n, Hl⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists n
      iexact Hl
    imodintro
    hl_pures
    imod invP_acc hS hE $$ HI with ⟨⟨%m, Hl⟩, Hclose⟩
    iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists n + 1
      rw [Int.natCast_add, Int.natCast_one]
      iexact Hl
    imodintro
    iexact HQ
  · subst he
    iapply wpPre_wpStep
    iapply wpPre_pure_step (e₂ := hl(!#l))
      (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    imod invP_acc hS hE $$ HI with ⟨⟨%n, Hl⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists n
      iexact Hl
    imodintro
    iapply HQ

/-! ## The link -/

/-- The program: allocate the cell of the counter, then run the client on it. -/
def main : Exp := hl(let c := ref(#0); v(&clientV) c)

/-- The program, closed: allocate the cell and the invariant, then link the client, over the
names outside the library's, with the counter (`CallSpec.pwp_link`); the residual specification
is empty. -/
theorem main_closed :
    ⊢ pwp NSet.univ (dec D) ∅ ⊥ NSet.univ main
      (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) := by
  have hu : ∀ X : NSet (IName Nat), NSet.Subset X NSet.univ := fun _ _ _ => trivial
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod invP_alloc (P := counterBody l) (D := D) (E := NSet.univ) NSet.infinite_even (hu _) $$ [Hl]
    with #HI
  · iexists 0
    iexact Hl
  iapply (gwp_mono_domain (hu _)).trans (gwp_mask_mono (hu _))
  iapply CallSpec.pwp_link (S := clientNames) (E := clientNames) CallSpec.Frames.empty
    fun E e Q hE => counter_step (fun _ => Or.inr) hE l _ e Q
  isplitr
  · iexact HI
  · iapply gwp_mono_iface CallSpec.le_union_left
    iapply client_spec hl_val(#l)

/-- The closed statement: from the empty heap no thread of the program is ever stuck, and if
the main thread returns, it returns a natural number (`pwp_adequacy_heap`, at the natural ranks
with no names). -/
theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → ∃ n : Nat, v = hl_val(#(n : Int))) :=
  pwp_adequacy_heap (I := Nat) (G := Unit) (GF := Over NoNames RegF) (S := NSet.univ)
    (d := dec noNamesDec) main_closed es' σ' hsteps

end Knowledge.HiddenLibrary
end NoStepIndex

end
