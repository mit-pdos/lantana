module

public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.HeapLang.Sig.Standard

/-! # A mailbox of mailboxes: a node of the user's in the syntax

The mailboxes of `HeapLang/Lib/Mailbox.lean`, whose messages are mailboxes. The predicate refers
to itself: a mailbox is a location with an invariant whose body says that the message it holds,
if any, is a mailbox. Iris writes it as a guarded fixpoint,
```
isMailbox v := ∃ l, ⌜v = #l⌝ ∗ inv N (l ↦ NONE ∨ ∃ m, l ↦ SOME m ∗ ▷ isMailbox m)
```
whose recursive occurrence is under a later. Here there is no later: a predicate that mentions
its own invariant is a node of the syntax of the formulas, which a user adds as they add ghost
state. The node of the location `l` is a leaf, and its algebra reads it as the body of the
mailbox `l`, in which the message is a location whose node has its invariant. The body mentions
the formula of a node, which the algebra names; no code names it, since a code is built from
codes already built (the body of `HeapLang/Lib/Mailbox.lean`, whose messages are given, is one).

What a user writes to extend the syntax, in the order of this file:
1. the fragment, the operations of the node and the positions of their children: a location, and
   no child (`mailboxes`);
2. its algebra, what a node means, from the formulas and the meanings of its children
   (`mailboxAlgebra`). The algebra is part of every signature with the node, so it is stated
   before any signature, at every node and ask signatures, base, ghost constructor and rank with
   what it uses (the heap, the invariants of the formulas, the node), as Iris states the functor
   of a ghost state of propositions before any `Σ`; these are implicit, found from the level at
   which it is named;
3. its declaration (`mailboxes_algebraFor`), so that a signature that names the node finds it;
4. at a signature, the membership of the node and the installation of its algebra, as a library
   of ghost state asks `[Component A S.Base]`:
   `[FragmentIn mailboxes S.nodes] [AlgebraIn S.level mailboxAlgebra]`;
5. the code of the formula of the node (`mailboxCode`), and what it means in the user's words
   (`mailboxCode_means`), by the local reduction law of the level, so that `iinv` gives it;
6. at a concrete signature, the node by its name (`mailboxSig`).

Between 4 and 6 the library is as any other: the handle (`isMailbox`), the specifications of the
programs of `HeapLang/Lib/Mailbox.lean` as triples (`newMailbox_spec`, `send_spec`, `take_spec`),
a client that sends a mailbox through a mailbox through a mailbox and takes from what it gets
(`mailClient_spec`), closed by adequacy from every state at the signature with the node
(`mailClient_adequate`).

## Main statements
`mailboxAlgebra`, `mailboxCode_means`, `newMailbox_spec`, `send_spec`, `take_spec`,
`mailClient_spec`, `mailClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.RecursiveMailbox
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals (Ordinal)
open Formula
open scoped Sig
open HeapLang.Mailbox (newMailbox send take)

/-- The namespace of the invariants of the mailboxes. -/
abbrev mailN : Namespace := nroot.@"mailbox"

/-! ## The node -/

/-- The fragment of the mailboxes: an operation is a location; a leaf, with no child. -/
abbrev mailboxes : Fragment.{1} := ⟨ULift.{1} Loc, fun _ _ => PEmpty⟩

section Algebra
variable {S A : Signature.{1}} {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] [FragmentIn mailboxes S]
  {r : Ordinal.{0}}

/-- The formula of the mailbox `l`: its node. -/
abbrev mailboxForm (l : Loc) : Form S A (Carrier B GF r) :=
  Form.put (F := mailboxes) ⟨l⟩ nofun

/-- The algebra of the mailboxes at the rank `r`: the node of `l` reads as the body of the
mailbox `l`, at every knowledge: `l` holds no message, or a location whose node has its
invariant. The invariant of a formula of the rank `r` has that rank, so the body fits above it. -/
def mailboxAlgebra : Algebra S A B GF r mailboxes where
  eval o _ _ := iprop(o.down ↦ hl_val(injl(#())) ∨ ∃ m : Val, o.down ↦ hl_val(injr(&m)) ∗
    ∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ invAt ↑mailN r (mailboxForm (S := S) (A := A) l))
  fits _ _ _ _ := (fits_pointsTo _ _ _).or (Fits.exists fun _ => (fits_pointsTo _ _ _).sep
    (Fits.exists fun _ => (fits_pure _ _).sep HasRank.fits))

/-- The algebra is declared, so that a signature with the node finds it (`heapSig`). -/
instance mailboxes_algebraFor : AlgebraFor mailboxes S A B GF r mailboxAlgebra :=
  ⟨⟩

end Algebra

/-! ## The handle -/

section Handle
variable {S : Sig} [FragmentIn mailboxes S.nodes] [AlgebraIn S.level mailboxAlgebra]

/-- The code of the mailbox `l`: the formula of its node. -/
abbrev mailboxCode (l : Loc) : S.Code :=
  Code.ofForm (mailboxForm l)

/-- The value `m` is a mailbox: a location whose code has its invariant. -/
abbrev isMailbox (m : Val) : S.iProp :=
  iprop(∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ inv mailN (mailboxCode l))

/-- The code of a mailbox means its body in the words of a user: empty, or holding a mailbox. The
node reads as its algebra says (`Level.reduce`), and the invariant of a code is that of its
formula (`Code.handle_eq`). -/
instance mailboxCode_means (l : Loc) :
    (mailboxCode (S := S) l).Means fun _ =>
      iprop(l ↦ hl_val(injl(#())) ∨ ∃ m : Val, l ↦ hl_val(injr(&m)) ∗ isMailbox m) :=
  ⟨funext fun G => (S.level.reduce mailboxAlgebra G _ _).trans
    (by simp only [isMailbox, Sig.inv, Code.handle_eq]; rfl)⟩

end Handle

/-! ## The specifications -/

section Specs
variable {S : Sig} [FragmentIn mailboxes S.nodes] [AlgebraIn S.level mailboxAlgebra]

/-- Making a mailbox gives a mailbox. -/
theorem newMailbox_spec : {{ True }} hl(v(&newMailbox) #()) {{ m, RET m; isMailbox m }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  wp_alloc l with Hl
  imod Sig.inv_alloc mailN (mailboxCode l) $$ [Hl] with #Hinv
  · ileft; iexact Hl
  iapply HΦ
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- Sending a mailbox to a mailbox; a message that waits is dropped. -/
theorem send_spec (q m : Val) :
    {{ isMailbox q ∗ isMailbox m }} hl(v(&send) v(&q) v(&m)) {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ ⟨⟨%l, %hq, #Hinv⟩, #Hm⟩ HΦ
  subst hq
  wp_rec
  wp_pures
  iinv Hinv with (Hl | ⟨%m', Hl, -⟩) Hclose
  all_goals
    wp_store
    imod Hclose $$ [Hl]
    · iright; iexists m; iframe Hl Hm
    imodintro
    iapply HΦ
    itrivial

/-- Taking from a mailbox gives nothing or a mailbox. -/
theorem take_spec (q : Val) :
    {{ isMailbox q }} hl(v(&take) v(&q))
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨ ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗ isMailbox m }} := by
  wp_start
  iintro %Φ ⟨%l, %hq, #Hinv⟩ HΦ
  subst hq
  wp_rec
  wp_pures
  iinv Hinv with (Hl | ⟨%m, Hl, #Hm⟩) Hclose
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply HΦ
    ileft; ipureintro; rfl
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply HΦ
    iright; iexists m
    iframe Hm
    ipureintro; rfl

end Specs

/-! ## A client -/

/-- Make three mailboxes, send the inner one through the middle one and the middle one through
the outer one; take a message from the outer one, and if there is one, a message from it. -/
def mailClient : Exp := hl(
  let outer := v(&newMailbox) #();
  let middle := v(&newMailbox) #();
  let inner := v(&newMailbox) #();
  v(&send) middle inner;
  v(&send) outer middle;
  match v(&take) outer with
  | injl(_) => injl(#())
  | injr(m) => v(&take) m)

/-- At every signature with the mailboxes, the client is safe and returns an injection: what it
takes from the outer mailbox is a mailbox, from which it takes. -/
theorem mailClient_spec {S : Sig} [FragmentIn mailboxes S.nodes]
    [AlgebraIn S.level mailboxAlgebra] :
    {{ emp }} mailClient {{ v, RET v; ⌜v = hl_val(injl(#())) ∨ ∃ m, v = hl_val(injr(&m))⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold mailClient
  wp_apply newMailbox_spec with %outer #Houter
  wp_pures
  wp_apply newMailbox_spec with %middle #Hmiddle
  wp_pures
  wp_apply newMailbox_spec with %inner #Hinner
  wp_pures
  wp_apply send_spec $$ [] with -
  · iframe Hmiddle Hinner
  wp_pures
  wp_apply send_spec $$ [] with -
  · iframe Houter Hmiddle
  wp_pures
  wp_apply take_spec $$ Houter with %v (%hv | ⟨%m, %hv, #Hm⟩) <;> subst hv
  · wp_pures
    iapply HΦ
    ipureintro; exact Or.inl rfl
  · wp_pures
    wp_apply take_spec $$ Hm with %v (%hv | ⟨%m', %hv, -⟩) <;> iapply HΦ <;> ipureintro
    · exact Or.inl hv
    · exact Or.inr ⟨m', hv⟩

/-! ## Closed -/

/-- The standard signature with the node of the mailboxes. -/
abbrev mailboxSig : Sig := heapSig (extNodes := .single mailboxes)

/-- The client is safe from every state and returns an injection. -/
theorem mailClient_adequate (σ : State) :
    Adequate mailClient σ (fun v => v = hl_val(injl(#())) ∨ ∃ m, v = hl_val(injr(&m))) :=
  Sig.triple_adequacy (S := mailboxSig) mailClient_spec σ

end Examples.RecursiveMailbox
end NoStepIndex

end
