module

public import NoStepIndex.ProgramLogic.WeakestPre.Link
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Inv.Invariants

/-! # A client linked with a library it does not see

A test of linking by call specifications (`CallSpec.pwp_link`, `ProgramLogic/WeakestPre/Link.lean`):
a client proved against the specification of a library is linked with its implementation, which it
does not see. The library is a counter whose cell is kept in a private invariant of the least rank
in the namespace of the library, the even names (`counterInv`, `libNames`); its two operations are
specified without the cell (`counterSpec`). The client is proved against the specification alone,
under every bound, at every decoder and mask (`client_spec`). Two things are hidden from it: the
handle of the invariant, and its namespace. The client runs at the mask of the other names
(`clientNames`), and `CallSpec.pwp_link` links it with the counter allocated before it, under the
same bound, at that mask enlarged by the library's namespace: the full mask (`main_closed`,
`docs/two-foundations.md` §3). The program is proved under every bound that contains the least rank,
and adequacy applies under the top (`main_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.WeakestPre.HiddenLibrary
open Iris BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals

/-! ## The specification and the client -/

/-- The increment: `λ c, c ← !c + #1`. -/
def incr : Val := hl_val(λ c, c ← !c + #1)

/-- The read: `λ c, !c`. -/
def read : Val := hl_val(λ c, !c)

/-- The client: two increments and one read of the counter it is given. -/
def client : Val := hl_val(λ c, v(&incr) c; v(&incr) c; v(&read) c)

section client

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapIn Loc (Option Val) B]

/-- The increments of `c`: `incr c` returns `#()`. -/
abbrev incrSpec (c : Val) : CallSpec B GF Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&incr) v(&c))⌝ ∗ Q hl_val(#()))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, HQ⟩, HQ'⟩
    iframe %he
    iapply HQ' $$ HQ
  not_value _ _ _ _ := by
    iintro ⟨%he, -⟩
    ipureintro; subst he; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The reads of `c`: `read c` returns a natural number. -/
abbrev readSpec (c : Val) : CallSpec B GF Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&read) v(&c))⌝ ∗ ∀ n : Nat, Q hl_val(#(n : Int)))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, HQ⟩, HQ'⟩
    iframe %he
    iintro %n
    iapply HQ'
    iapply HQ
  not_value _ _ _ _ := by
    iintro ⟨%he, -⟩
    ipureintro; subst he; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The specification of the counter `c`: its two operations. -/
abbrev counterSpec (c : Val) : CallSpec B GF Exp Val := incrSpec c ∪ readSpec c

theorem client_spec {β : Bound Ordinal.{0}} {E : NSet Name}
    {d : Label Ordinal.{0} B GF U → iProp B GF} (c : Val) :
    ⊢ pwp β d (counterSpec c) ⊥ E hl(v(&client) v(&c))
      (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) := by
  wp_rec
  wp_bind
  iapply CallSpec.gwp_call_le CallSpec.le_union_left
  isplitr
  · ipureintro; rfl
  wp_pures
  wp_bind
  iapply CallSpec.gwp_call_le CallSpec.le_union_left
  isplitr
  · ipureintro; rfl
  wp_pures
  iapply CallSpec.gwp_call_le CallSpec.le_union_right
  isplitr
  · ipureintro; rfl
  iintro %n
  ipureintro
  exact ⟨n, rfl⟩

end client

/-! ## The library -/

/-- The propositions: the tower at the ordinal ranks, with native labels only. -/
abbrev WProp : Type 1 := iProp (HeapBase Unit) (Over NativeOnly RegF)

/-- The namespace of the library: the even names. -/
abbrev libNames : NSet Name := fun i => i % 2 = 0

/-- The mask of the client: the other names. -/
abbrev clientNames : NSet Name := NSet.univ \ libNames

/-- The namespace of the library is infinite: the double of a name that is not the half of one in
a list is not in the list. -/
instance libNames_infiniteNames : InfiniteNames libNames := ⟨fun xs =>
  let ⟨m, _, hm⟩ := PredInfinite.true (xs.map (· / 2))
  ⟨2 * m, Nat.mul_mod_right 2 m,
    fun h => hm (List.mem_map.2 ⟨_, h, Nat.mul_div_cancel_left m Nat.two_pos⟩)⟩⟩

/-- The body of the invariant of the counter at the cell `l`: it holds a natural number. -/
abbrev counterBody (l : Loc) : WProp := iprop(∃ n : Nat, l ↦# (n : Int))

/-- The private invariant of the counter, of the least rank, in the library's namespace. -/
abbrev counterInv (l : Loc) : WProp := invP libNames (counterBody l)

variable {β : Bound Ordinal.{0}} [RankIn Rank.zero β]

/-- The implementation of the counter `#l`, from the handle: each call takes its β-step, then
opens the invariant around its atomic accesses, at every mask that contains the library's
namespace, under every bound that contains the least rank, and into a weakest precondition
against any specification. -/
theorem counter_step {E : NSet Name}
    {J : CallSpec (HeapBase Unit) (Over NativeOnly RegF) Exp Val} (hE : libNames ⊆ E) (l : Loc)
    (W : Conf (HeapBase Unit) (Over NativeOnly RegF) Exp Val → WProp) (e : Exp) (Q : Val → WProp) :
    counterInv l ∗ (counterSpec hl_val(#l)).spec W E e Q ⊢
      wpStep β (dec nativeOnlyInterp) ∅ (pwpConf β (dec nativeOnlyInterp) J ⊥)
        (E, e, Q) := by
  rw [CallSpec.union_spec]
  iintro ⟨#HI, ⟨%he, HQ⟩ | ⟨%he, HQ⟩⟩
  · subst he
    iapply wpPre_wpStep
    iapply wpPre_pure_step (e₂ := hl(#l ← !#l + #1)) purePrimStep_beta
    wp_bind (!_)
    iinv HI with ⟨%n, Hl⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists n
      iexact Hl
    imodintro
    wp_pures
    iinv HI with ⟨%m, Hl⟩ Hclose
    wp_store
    imod Hclose $$ [Hl]
    · iexists n + 1
      rw [Int.natCast_add, Int.natCast_one]
      iexact Hl
    imodintro
    iexact HQ
  · subst he
    iapply wpPre_wpStep
    iapply wpPre_pure_step (e₂ := hl(!#l)) purePrimStep_beta
    iinv HI with ⟨%n, Hl⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists n
      iexact Hl
    imodintro
    iapply HQ

/-! ## The link -/

/-- The program: allocate the cell of the counter, then run the client on it. -/
def main : Exp := hl(let c := ref(#0); v(&client) c)

/-- The program, closed: the client, at the mask of the names outside the library's namespace,
is linked with the counter (`CallSpec.pwp_link`), at that mask enlarged by the namespace, which is
the full mask; the residual specification is empty. -/
theorem main_closed :
    ⊢ (pwp β (dec nativeOnlyInterp) ∅ ⊥ NSet.univ main
      (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) : WProp) := by
  unfold main
  wp_alloc l with Hl
  wp_pures
  imod invP_alloc (P := counterBody l) libNames $$ [Hl] with #HI
  · iexists 0
    iexact Hl
  iapply gwp_mask_mono (NSet.subset_univ _)
  iapply CallSpec.pwp_link (E := clientNames) CallSpec.Frames.empty
    fun E e Q hE => counter_step hE l _ e Q
  iframe HI
  iapply gwp_mono_callSpec CallSpec.le_union_left
  iapply client_spec hl_val(#l)

/-- From every state no thread of the program is stuck, and if the main thread returns, it
returns a natural number: the program closed under the top (`pwp_adequacy_heap`). -/
theorem main_safe (σ : State) : Adequate main σ (fun v => ∃ n : Nat, v = hl_val(#(n : Int))) :=
  pwp_adequacy_heap (β := ⊤) main_closed

end Tests.ProgramLogic.WeakestPre.HiddenLibrary
end NoStepIndex

end
