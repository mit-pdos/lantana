module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Tactics

/-! # A user's node: the mailbox, at every signature that has it

A library of a node of its own: the name of a mailbox is a node of the syntax (`mailboxes`, a
leaf: an operation is a location, with no child), whose algebra (`mailboxAlgebra`) reads the node
of `l` as the body of the mailbox `l`: empty, or holding a message that is itself a mailbox, whose
invariant it mentions through the formula of its node. The body, the algebra and its declaration
(`mailboxes_algebraFor`) are stated at every level with the fragment; the class `Mailboxes L`
says that the algebra is installed at `L`, found wherever the algebra is
(`Mailboxes.of_algebraIn`).

The code of a mailbox (`mailboxCode`) is its node, which reads as the body; the handle of a
mailbox is the one invariant word of a signature over that code, `S.inv mailN (mailboxCode l)`.
The operations (`newMailbox_spec`, `send_spec`, `take_spec`) are stated at a variable signature
with the two hypotheses `[FragmentIn mailboxes S.nodes] [Mailboxes S.level]`, at every knowledge,
call specification, coinduction hypotheses and mask that contains the namespace. A client
(`mailClient_wp`) sends one mailbox through another; it is closed at a concrete signature in
`Examples/Sig/Extended.lean`.

## Main statements
`mailboxAlgebra`, `Mailboxes`, `mailboxCode`, `send_spec`, `take_spec`, `mailClient_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.Mailbox
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open Formula

/-! ## The node -/

/-- The fragment of the mailboxes: an operation is a location; a leaf, with no child. -/
abbrev mailboxes : Fragment.{1} := ⟨ULift.{1} Loc, fun _ _ => PEmpty⟩

/-- The namespace of the invariants of the mailboxes. -/
abbrev mailN : Namespace := nroot.@"mailbox"

section Body
variable {S A : Signature.{1}} {M : Type} [UCMRA M] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form S A)] [FragmentIn mailboxes S] {r : Ordinal.{0}}

/-- The formula of the mailbox `l`: its node. -/
abbrev mailboxForm (l : Loc) : Form S A (Carrier (HeapBase M) GF r) :=
  Form.put (F := mailboxes) ⟨l⟩ nofun

/-- The message `m` is a mailbox: a location whose node has its invariant. -/
abbrev isMailboxAt (m : Val) : IProp Ordinal.{0} (HeapBase M) GF :=
  iprop(∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ invAt ↑mailN r (mailboxForm (S := S) (A := A) l))

/-- The body of the mailbox `l`: empty, or holding a mailbox. -/
abbrev mailboxBody (l : Loc) : IProp Ordinal.{0} (HeapBase M) GF :=
  iprop(l ↦ hl_val(injl(#())) ∨
    ∃ m : Val, l ↦ hl_val(injr(&m)) ∗ isMailboxAt (S := S) (A := A) (r := r) m)

/-- The body fits at the rank above `r`: the invariant of a formula of the rank `r` has that
rank. -/
theorem fits_mailboxBody (l : Loc) :
    Fits (Rank.succ r) (mailboxBody (S := S) (A := A) (M := M) (GF := GF) (r := r) l) :=
  (fits_pointsTo _ _ _).or (Fits.exists fun _ => (fits_pointsTo _ _ _).sep
    (Fits.exists fun _ => (fits_pure _ _).sep HasRank.fits))

variable (S A M GF r) in
/-- The algebra of the mailboxes at the rank `r`: the node of `l` reads as the body of the mailbox
`l`, at every knowledge. -/
def mailboxAlgebra : Algebra S A (HeapBase M) GF r mailboxes where
  eval o _ _ := mailboxBody o.down
  fits o _ _ _ := fits_mailboxBody o.down

/-- The library declares the algebra of its fragment, so that a signature with the fragment finds
it (`heapSig`). -/
instance mailboxes_algebraFor :
    AlgebraFor mailboxes S A (HeapBase M) GF r (mailboxAlgebra S A M GF r) := ⟨⟩

end Body

/-- The mailboxes are installed at the level `L`: the algebra at their slot is
`mailboxAlgebra`. -/
class Mailboxes {S A : Signature.{1}} {M : Type} [UCMRA M] {GF : Type 1 → Type 1}
    [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] [FragmentIn mailboxes S] {r : Ordinal.{0}}
    (L : Level S A (HeapBase M) GF r) : Prop where
  /-- The algebra is installed. -/
  installed : AlgebraIn L (mailboxAlgebra S A M GF r)

attribute [instance] Mailboxes.installed

section Code
variable {S A : Signature.{1}} {M : Type} [UCMRA M] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form S A)] [FragmentIn mailboxes S] {r : Ordinal.{0}}
  {L : Level S A (HeapBase M) GF r}

/-- The mailboxes are installed wherever their algebra is. -/
instance Mailboxes.of_algebraIn [AlgebraIn L (mailboxAlgebra S A M GF r)] : Mailboxes L :=
  ⟨inferInstance⟩

variable [Mailboxes L]

/-- The code of the mailbox `l`: its node, which reads as its body by the local reduction law. -/
abbrev mailboxCode (l : Loc) : Code L where
  form := mailboxForm l
  pred _ := mailboxBody l
  read G := L.reduce (mailboxAlgebra S A M GF r) G _ _

/-- The code of a mailbox reads as its body. -/
instance mailboxCode_reads (l : Loc) :
    Code.Reads (mailboxCode (L := L) l) fun _ => mailboxBody (S := S) (A := A) (r := r) l :=
  ⟨rfl⟩

end Code

/-! ## The operations, at every signature with the mailboxes -/

/-- Make an empty mailbox. -/
def newMailbox : Val := hl_val(λ _, let l := ref(injl(#())); l)

/-- Send the message `m` to the mailbox `q`. -/
def send : Val := hl_val(λ q m, q ← injr(m))

/-- Take what the mailbox `q` holds, leaving it empty. -/
def take : Val := hl_val(λ q, xchg(q, injl(#())))

variable {S : Sig} [FragmentIn mailboxes S.nodes] [Mailboxes S.level]

/-- The value `m` is a mailbox: a location whose code has its invariant. It is `isMailboxAt` at
the signature's parameters, by definition. -/
abbrev isMailbox (m : Val) : S.iProp :=
  iprop(∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ S.inv mailN (mailboxCode l))

/-- The handle of a mailbox is the invariant of its node that the body of a mailbox states: the
handle of a code is the invariant of its formula (`Code.handle_eq`). -/
theorem isMailbox_iff (m : Val) :
    isMailbox (S := S) m ⊣⊢ isMailboxAt (S := S.nodes) (A := S.asks) (r := S.rank) m :=
  BiEntails.of_eq rfl

variable {G : S.Know} {J : CallSpec S.Base S.GF Exp Val} {r g : Conf S.Base S.GF Exp Val → S.iProp}
  {E : NSet Name} {Φ : Val → S.iProp} {q m : Val}

/-- Making a mailbox gives a mailbox. -/
theorem newMailbox_spec :
    ⊢ (∀ m, isMailbox m -∗ Φ m) -∗ S.gwpAt G J r g E hl(v(&newMailbox) #()) Φ := by
  iintro HΦ
  wp_rec
  wp_pures
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  imod Sig.inv_alloc mailN (mailboxCode (L := S.level) l) $$ [Hl] with #Hinv
  · ileft; iexact Hl
  iapply HΦ
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- Sending a mailbox to a mailbox. -/
theorem send_spec (hNE : ↑mailN ⊆ E := by solve_ndisj) :
    ⊢ isMailbox q -∗ isMailbox m -∗ Φ hl_val(#()) -∗
      S.gwpAt G J r g E hl(v(&send) v(&q) v(&m)) Φ := by
  iintro ⟨%l, %hq, #Hinv⟩ #Hm HΦ
  subst hq
  wp_rec
  wp_pures
  imod Sig.inv_acc hNE $$ Hinv with ⟨(Hl | ⟨%m', Hl, -⟩), Hclose⟩
  all_goals
    iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iright; iexists m; iframe Hl; iapply (isMailbox_iff m).1 $$ Hm
    imodintro
    iexact HΦ

/-- Taking from a mailbox gives nothing or a mailbox. -/
theorem take_spec (hNE : ↑mailN ⊆ E := by solve_ndisj) :
    ⊢ isMailbox q -∗
      (∀ v, iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗ isMailbox m) -∗ Φ v) -∗
      S.gwpAt G J r g E hl(v(&take) v(&q)) Φ := by
  iintro ⟨%l, %hq, #Hinv⟩ HΦ
  subst hq
  wp_rec
  wp_pures
  imod Sig.inv_acc hNE $$ Hinv with ⟨(Hl | ⟨%m', Hl, #Hm⟩), Hclose⟩
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply HΦ
    ileft; ipureintro; rfl
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply HΦ
    iright; iexists m'
    isplit
    · ipureintro; rfl
    · iapply (isMailbox_iff m').2 $$ Hm

/-! ## A client -/

/-- Make two mailboxes, send the second to the first, take it back. -/
def mailClient : Exp := hl(
  let q := v(&newMailbox) #();
  let q' := v(&newMailbox) #();
  v(&send) q q';
  v(&take) q)

/-- At every signature with the mailboxes, the client is safe and returns nothing or a mailbox. -/
theorem mailClient_wp :
    ⊢ S.wp ⊤ mailClient (fun v => iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗
      isMailbox (S := S) m)) := by
  unfold mailClient
  wp_bind
  iapply newMailbox_spec
  iintro %q #Hq
  wp_pures
  wp_bind
  iapply newMailbox_spec
  iintro %q' #Hq'
  wp_pures
  iapply pwp_seq
  iapply send_spec $$ Hq Hq'
  wp_pures
  iapply take_spec $$ Hq
  iintro %v Hv
  iexact Hv

end Examples.Sig.Mailbox
end NoStepIndex

end
