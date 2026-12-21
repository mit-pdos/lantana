module

public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.HeapLang.Sig.Standard

/-! # A mailbox of mailboxes: a node of the user's in the syntax

Mailboxes whose messages are mailboxes: a predicate that mentions its own invariant, which Iris
writes as a guarded fixpoint,
`isMailbox v := ∃ l, ⌜v = #l⌝ ∗ inv N (l ↦ NONE ∨ ∃ m, l ↦ SOME m ∗ ▷ isMailbox m)`. No code
writes it, as a code is built from codes already built; it is a node of the syntax, which a user
adds as they add ghost state: the fragment `mailboxes`, its algebra `mailboxAlgebra`, which reads
the node of `l` as the body of the mailbox `l`, and the code `mailboxCode` with its meaning
(`mailboxCode_means`). Closed at the signature with the node (`mailClient_adequate`). -/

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
variable {S A : Signature.{1}} {B : Type} [UCMRA B] [HeapLangIn B]
  {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] [FragmentIn mailboxes S]
  {r : Ordinal.{0}}

/-- The formula of the mailbox `l`: its node. -/
abbrev mailboxForm (l : Loc) : Form S A (Carrier B GF r) :=
  Form.put (F := mailboxes) ⟨l⟩ nofun

/-- The algebra of the mailboxes at the rank `r`: the node of `l` reads as the body of the
mailbox `l`. The invariant of a formula of the rank `r` has that rank, so the body fits above it. -/
def mailboxAlgebra : Algebra S A B GF r mailboxes where
  eval o _ _ := iprop(o.down ↦ hl_val(injl(#())) ∨ ∃ m : Val, o.down ↦ hl_val(injr(&m)) ∗
    ∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ invAt ↑mailN r (mailboxForm (S := S) (A := A) l))
  fits _ _ _ _ := (fits_pointsTo _ _ _).or (Fits.exists fun _ => (fits_pointsTo _ _ _).sep
    (Fits.exists fun _ => (fits_pure _ _).sep HasRank.fits))

/-- Declares the algebra, so that a signature with the node finds it. -/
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

/-- The code of a mailbox means its body in the words of a user, so that `iinv` gives it. -/
instance mailboxCode_means (l : Loc) :
    (mailboxCode (S := S) l).Means fun _ =>
      iprop(l ↦ hl_val(injl(#())) ∨ ∃ m : Val, l ↦ hl_val(injr(&m)) ∗ isMailbox m) :=
  ⟨funext fun G => (S.level.reduce mailboxAlgebra G _ _).trans
    (by simp only [isMailbox, Sig.inv_ofForm]; rfl)⟩

end Handle

/-! ## The specifications -/

section Specs
variable {S : Sig} [FragmentIn mailboxes S.nodes] [AlgebraIn S.level mailboxAlgebra]

theorem newMailbox_spec : {{ True }} hl(&newMailbox #()) {{ m, RET m; isMailbox m }} := by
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

/-- A message that waits is dropped. -/
theorem send_spec (q m : Val) :
    {{ isMailbox q ∗ isMailbox m }} hl(&send &q &m) {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ ⟨⟨%l, %rfl, #Hinv⟩, #Hm⟩ HΦ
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

theorem take_spec (q : Val) :
    {{ isMailbox q }} hl(&take &q)
    {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨ ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗ isMailbox m }} := by
  wp_start
  iintro %Φ ⟨%l, %rfl, #Hinv⟩ HΦ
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
  let outer := &newMailbox #();
  let middle := &newMailbox #();
  let inner := &newMailbox #();
  &send middle inner;
  &send outer middle;
  match &take outer with
  | injl(_) => injl(#())
  | injr(m) => &take m)

theorem mailClient_spec {S : Sig} [FragmentIn mailboxes S.nodes]
    [AlgebraIn S.level mailboxAlgebra] :
    {{ emp }} mailClient {{ v, RET v; ⌜v = hl_val(injl(#())) ∨ ∃ m, v = hl_val(injr(&m))⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold mailClient
  wp_apply newMailbox_spec with %outer #Houter
  wp_smart_apply newMailbox_spec with %middle #Hmiddle
  wp_smart_apply newMailbox_spec with %inner #Hinner
  wp_smart_apply send_spec middle inner $$ [$Hmiddle $Hinner] with -
  wp_smart_apply send_spec outer middle $$ [$Houter $Hmiddle] with -
  wp_smart_apply take_spec $$ Houter with %v (%hv | ⟨%m, %hv, #Hm⟩) <;> subst hv
  · wp_pures
    iapply HΦ
    ipureintro; exact Or.inl rfl
  · wp_smart_apply take_spec $$ Hm with %v (%hv | ⟨%m', %hv, -⟩) <;> iapply HΦ <;> ipureintro
    · exact Or.inl hv
    · exact Or.inr ⟨m', hv⟩

/-! ## Closed -/

/-- The standard signature with the node of the mailboxes. -/
abbrev mailboxSig : Sig := heapSig (extNodes := .single mailboxes)

theorem mailClient_adequate (σ : State) :
    Adequate mailClient σ (fun v => v = hl_val(injl(#())) ∨ ∃ m, v = hl_val(injr(&m))) :=
  Sig.triple_adequacy (S := mailboxSig) mailClient_spec σ

end Examples.RecursiveMailbox
end NoStepIndex

end
