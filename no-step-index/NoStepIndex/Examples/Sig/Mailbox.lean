module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A user's node: the mailbox, at every signature that has it

A library of a node of its own. The node is written once at every level with the fragment, as the
model writes the handles: the name of a mailbox is a node of the syntax (`mailboxes`, a leaf: an
operation is a location, with no child), whose algebra (`mailboxAlgebra`) reads the node of `l`
as the body of the mailbox `l` (`mailboxBody`): empty, or holding a message that is itself a
mailbox, whose invariant it mentions through the formula of its node. The algebra is stated before
any level, so its body states the invariant of that formula (`invAt`), over any base with a heap.
The library declares the algebra (`mailboxes_algebraFor`), and names its installation at a level,
`Mailboxes L`, a reducible name of `AlgebraIn L mailboxAlgebra`, as `Handles L` is.

The rest is at a variable signature with the mailboxes, `[FragmentIn mailboxes S.nodes]
[Mailboxes S.level]`. The code of a mailbox (`mailboxCode`) is its node; a mailbox is a location
whose code has its invariant, `inv mailN (mailboxCode l)` (`isMailbox`); what the code means is
declared by one instance (`mailboxCode_means`), the body in those words, proved by the unfolding
equation of the handle, the invariant of a code being that of its formula (`Code.handle_eq`); so
`iinv` gives the body with its message a mailbox. The operations (`newMailbox_spec`, `send_spec`,
`take_spec`) are Iris-Lean's triples: at every knowledge, call specification and coinduction
hypotheses, at the full mask as in Iris. A client (`mailClient_wp`) sends one mailbox through
another, applying them by `wp_apply`; it is closed at a concrete signature in
`Examples/Sig/Extended.lean`.

## Main statements
`mailboxAlgebra`, `Mailboxes`, `mailboxCode`, `mailboxCode_means`, `send_spec`, `take_spec`,
`mailClient_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Mailbox
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open Formula
open scoped Sig

/-! ## The node -/

/-- The fragment of the mailboxes: an operation is a location; a leaf, with no child. -/
abbrev mailboxes : Fragment.{1} := ⟨ULift.{1} Loc, fun _ _ => PEmpty⟩

/-- The namespace of the invariants of the mailboxes. -/
abbrev mailN : Namespace := nroot.@"mailbox"

section Body
variable {S A : Signature.{1}} {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] [FragmentIn mailboxes S]
  {r : Ordinal.{0}}

/-- The formula of the mailbox `l`: its node. -/
abbrev mailboxForm (l : Loc) : Form S A (Carrier B GF r) :=
  Form.put (F := mailboxes) ⟨l⟩ nofun

/-- The body of the mailbox `l`: empty, or holding a location whose node has its invariant. -/
abbrev mailboxBody (l : Loc) : IProp Ordinal.{0} B GF :=
  iprop(l ↦ hl_val(injl(#())) ∨ ∃ m : Val, l ↦ hl_val(injr(&m)) ∗
    ∃ l' : Loc, ⌜m = hl_val(#l')⌝ ∗ invAt ↑mailN r (mailboxForm (S := S) (A := A) l'))

/-- The body fits at the rank above `r`: the invariant of a formula of the rank `r` has that
rank. -/
theorem fits_mailboxBody (l : Loc) :
    Fits (Rank.succ r) (mailboxBody (S := S) (A := A) (B := B) (GF := GF) (r := r) l) :=
  (fits_pointsTo _ _ _).or (Fits.exists fun _ => (fits_pointsTo _ _ _).sep
    (Fits.exists fun _ => (fits_pure _ _).sep HasRank.fits))

variable (S A B GF r) in
/-- The algebra of the mailboxes at the rank `r`: the node of `l` reads as the body of the mailbox
`l`, at every knowledge. -/
def mailboxAlgebra : Algebra S A B GF r mailboxes where
  eval o _ _ := mailboxBody o.down
  fits o _ _ _ := fits_mailboxBody o.down

/-- The library declares the algebra of its fragment, so that a signature with the fragment finds
it (`heapSig`). -/
instance mailboxes_algebraFor : AlgebraFor mailboxes S A B GF r (mailboxAlgebra S A B GF r) :=
  ⟨⟩

/-- The mailboxes are installed at the level `L`: a reducible name of the installation of their
algebra. -/
abbrev Mailboxes (L : Level S A B GF r) : Prop :=
  AlgebraIn L (mailboxAlgebra S A B GF r)

end Body

/-! ## The code, at every signature with the mailboxes -/

variable {S : Sig} [FragmentIn mailboxes S.nodes] [Mailboxes S.level]

/-- The code of the mailbox `l`: its node, which reads as its body by the local reduction law. -/
abbrev mailboxCode (l : Loc) : S.Code where
  form := mailboxForm l
  pred _ := mailboxBody l
  read G := S.level.reduce (mailboxAlgebra S.nodes S.asks S.Base S.GF S.rank) G _ _

/-- The value `m` is a mailbox: a location whose code has its invariant. -/
abbrev isMailbox (m : Val) : S.iProp :=
  iprop(∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ inv mailN (mailboxCode l))

/-- The code of a mailbox means its body in the words of a user: empty, or holding a mailbox. -/
instance mailboxCode_means (l : Loc) :
    Code.Means (mailboxCode (S := S) l) fun _ =>
      iprop(l ↦ hl_val(injl(#())) ∨ ∃ m : Val, l ↦ hl_val(injr(&m)) ∗ isMailbox m) :=
  ⟨by simp only [isMailbox, Sig.inv, Code.handle_eq]⟩

/-! ## The operations -/

/-- Make an empty mailbox. -/
def newMailbox : Val := hl_val(λ _, let l := ref(injl(#())); l)

/-- Send the message `m` to the mailbox `q`. -/
def send : Val := hl_val(λ q m, q ← injr(m))

/-- Take what the mailbox `q` holds, leaving it empty. -/
def take : Val := hl_val(λ q, xchg(q, injl(#())))

variable {q m : Val}

/-- Making a mailbox gives a mailbox. -/
theorem newMailbox_spec :
    {{ emp }} hl(v(&newMailbox) #()) {{ m, RET m; isMailbox m }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc mailN (mailboxCode l) $$ [Hl] with #Hinv
  · ileft; iexact Hl
  iapply HΦ
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- Sending a mailbox to a mailbox. -/
theorem send_spec :
    {{ isMailbox q ∗ isMailbox m }} hl(v(&send) v(&q) v(&m)) {{ RET hl_val(#()); emp }} := by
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
    iempintro

/-- Taking from a mailbox gives nothing or a mailbox. -/
theorem take_spec :
    {{ isMailbox q }} hl(v(&take) v(&q))
      {{ v, RET v; ⌜v = hl_val(injl(#()))⌝ ∨ ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗ isMailbox m }} := by
  wp_start
  iintro %Φ ⟨%l, %hq, #Hinv⟩ HΦ
  subst hq
  wp_rec
  wp_pures
  iinv Hinv with (Hl | ⟨%m', Hl, #Hm⟩) Hclose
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
    iright; iexists m'
    isplit
    · ipureintro; rfl
    · iexact Hm

/-! ## A client -/

/-- Make two mailboxes, send the second to the first, take it back. -/
def mailClient : Exp := hl(
  let q := v(&newMailbox) #();
  let q' := v(&newMailbox) #();
  v(&send) q q';
  v(&take) q)

/-- At every signature with the mailboxes, the client is safe and returns nothing or a mailbox. -/
theorem mailClient_wp :
    ⊢ WP mailClient {{ v, ⌜v = hl_val(injl(#()))⌝ ∨
        ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗ isMailbox m }} := by
  unfold mailClient
  wp_apply newMailbox_spec $$ [] with %q #Hq
  · iempintro
  wp_pures
  wp_apply newMailbox_spec $$ [] with %q' #Hq'
  · iempintro
  wp_pures
  wp_apply send_spec $$ [] with -
  · isplit
    · iexact Hq
    · iexact Hq'
  wp_pures
  wp_apply take_spec $$ Hq with %v Hv
  iexact Hv

end Examples.Interface.Mailbox
end NoStepIndex

end
