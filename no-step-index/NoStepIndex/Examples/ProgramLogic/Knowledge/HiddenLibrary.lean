module

public import NoStepIndex.ProgramLogic.WeakestPre.Link
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # A client linked with a library it does not see

The library is a counter whose cell is kept in a private invariant of the least rank
(`counterInv`); its two operations are specified without the cell (`counterSpec`). The client is
proved against the specification alone, over any names (`client_spec`), and `CallSpec.pwp_link`
links it, over the names outside the library's, with the counter allocated before it
(`main_closed`, `docs/two-foundations.md` §3); adequacy applies (`main_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.HiddenLibrary
open Iris BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The specification and the client -/

/-- The increment: `λ c, c ← !c + #1`. -/
def incr : Val := hl_val(λ c, c ← !c + #1)

/-- The read: `λ c, !c`. -/
def read : Val := hl_val(λ c, !c)

/-- The client: two increments and one read of the counter it is given. -/
def client : Val := hl_val(λ c, v(&incr) c; v(&incr) c; v(&read) c)

section client

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]

/-- The increments of `c`: `incr c` returns `#()`. -/
abbrev incrSpec (c : Val) : CallSpec PROP Nm Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&incr) v(&c))⌝ ∗ Q hl_val(#()))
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

/-- The reads of `c`: `read c` returns a natural number. -/
abbrev readSpec (c : Val) : CallSpec PROP Nm Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&read) v(&c))⌝ ∗ ∀ n : Nat, Q hl_val(#(n : Int)))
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

theorem client_spec {S E : NSet Nm} {d : K → PROP} (c : Val) :
    ⊢ pwp S d (counterSpec c) ⊥ E hl(v(&client) v(&c))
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

/-- The propositions: the tower at the natural ranks, with native labels only. -/
abbrev WProp : Type := IProp Nat (HeapBase Unit) (Over NativeOnly RegF)

/-- The names of the library: the even local names of the least rank. -/
abbrev libNames : NSet (IName Nat) := nspace Rank.zero fun i => i % 2 = 0

/-- The names of the client: all the others. -/
abbrev clientNames : NSet (IName Nat) := NSet.diff NSet.univ libNames

/-- The body of the invariant of the counter at the cell `l`: it holds a natural number. -/
abbrev counterBody (l : Loc) : WProp := iprop(∃ n : Nat, l ↦# (n : Int))

/-- The private invariant of the counter, of the least rank, in the library's names. -/
abbrev counterInv (l : Loc) : WProp := invP (fun i => i % 2 = 0) (counterBody l) (r := Rank.zero)

/-- The implementation of the counter `#l`, from the handle: each call takes its β-step, then
opens the invariant around its atomic accesses, over any domain and into a weakest precondition
against any specification. -/
theorem counter_step {S E : NSet (IName Nat)} {J : CallSpec WProp (IName Nat) Exp Val}
    (hS : NSet.Subset libNames S) (hE : NSet.Subset libNames E) (l : Loc)
    (W : Conf WProp (IName Nat) Exp Val → WProp) (e : Exp) (Q : Val → WProp) :
    counterInv l ∗ (counterSpec hl_val(#l)).spec W E e Q ⊢
      wpStep S (dec nativeOnlyInterp) ∅ (pwpConf S (dec nativeOnlyInterp) J ⊥)
        (E, e, Q) := by
  change iprop(_ ∗ ((⌜e = _⌝ ∗ Q _) ∨ (⌜e = _⌝ ∗ ∀ n : Nat, Q _))) ⊢ _
  iintro ⟨#HI, ⟨%he, HQ⟩ | ⟨%he, HQ⟩⟩
  · subst he
    iapply wpPre_wpStep
    iapply wpPre_pure_step (e₂ := hl(#l ← !#l + #1))
      purePrimStep_beta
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
      purePrimStep_beta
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
def main : Exp := hl(let c := ref(#0); v(&client) c)

/-- The program, closed: link the client, over the names outside the library's, with the
counter (`CallSpec.pwp_link`); the residual specification is empty. -/
theorem main_closed :
    ⊢ (pwp NSet.univ (dec nativeOnlyInterp) ∅ ⊥ NSet.univ main
      (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) : WProp) := by
  have hu : ∀ E : NSet (IName Nat), NSet.Subset E NSet.univ := fun _ _ _ => trivial
  unfold main
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod invP_alloc (P := counterBody l) (E := NSet.univ) NSet.infinite_even
    (hu _) $$ [Hl] with #HI
  · iexists 0
    iexact Hl
  iapply (gwp_mono_domain (hu _)).trans (gwp_mask_mono (hu _))
  iapply CallSpec.pwp_link (S := clientNames) (E := clientNames) CallSpec.Frames.empty
    fun E e Q hE => counter_step (fun _ => Or.inr) hE l _ e Q
  isplitr
  · iexact HI
  · iapply gwp_mono_callSpec CallSpec.le_union_left
    iapply client_spec hl_val(#l)

/-- From the empty heap no thread of the program is stuck, and if the main thread returns, it
returns a natural number (`pwp_adequacy_nativeOnly`). -/
theorem main_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → ∃ n : Nat, v = hl_val(#(n : Int))) :=
  pwp_adequacy_nativeOnly (I := Nat) main_closed es' σ' hsteps

end Knowledge.HiddenLibrary
end NoStepIndex

end
