module

public import NoStepIndex.Examples.ProgramLogic.Modules.Registration
public import NoStepIndex.Examples.ProgramLogic.Formula.MixedWorld
public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.TaskQueue

/-! # The queue by knowledge

The implementation of the contracts of `Examples/ProgramLogic/Modules/Contracts.lean` by the task
queue of `Examples/ProgramLogic/QueueLibrary/TaskQueue.lean`, at every theory with the
calls installed, at a level of the rank `0` over the base and the masks of
`Examples/ProgramLogic/Formula/World.lean` with the connectives installed
(`docs/two-foundations.md` §5). At a knowledge `G` a task is a claim of `G` (`isTask`). The body of
the lock invariant of a queue is written once, by the constructors of codes, with its meaning
stated (`bodyCode`); its formula is the label of the queue's invariant, which the decoder at
every knowledge reads as the body (`layout`). The operations hold at every knowledge against
every call specification (`sendAt`, `pollAt`, `callAt`), and at what is known they give the
contracts (`start`, `send`, `poll`, `call`). The registration rule is proved by the coinduction
of what is known on the claims of the callbacks, with the β-step of each call as the guard
(`groupRegistration`). The world of the calls alone is an instance in
`Examples/ProgramLogic/Modules/QueueLink.lean`, and the world of the calls and the stored updates
in the examples at the end of this file. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Modules.Queue
open Formula
open Formula.World (Base Mask El full masks)
open Iris Iris.BI
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Ordinals
open Modules.Contracts Modules.Registration
open QueueLibrary.Programs (put runTask init listVal)
open QueueLibrary.TaskQueue (Layout element)
open QueueLibrary.Lock (lockBody)
open QueueLibrary.LockedQueue (content)

variable {S A : Signature.{1}} {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [FragmentIn (calls Mask Exp Val) A] (L : Level S A Base GF (0 : Ordinal.{0})) [Connectives L El]

set_option hygiene false in
/-- The knowledges of the rank `0`. -/
local notation "Know" => Claim S A (Carrier Base GF (0 : Ordinal.{0})) → IProp Ordinal.{0} Base GF

/-! ## The tasks and the invariant -/

/-- The claim of a task: the call `f a` at the full mask, with the postcondition `True`. -/
abbrev task (f a : Val) : Args (calls Mask Exp Val) (Carrier Base GF (0 : Ordinal.{0}))
    (Form S A (Carrier Base GF (0 : Ordinal.{0}))) :=
  Code.callClaim (L := L) full hl(v(&f) v(&a)) fun _ => Code.pure True

/-- The tasks at the knowledge `G`: `isTask L G f a` is the claim of `G` that `f a` is a task. A
safe call need not be a task: its plain weakest precondition does not give the known claim
(`Formula.PlainNotKnownTask.not_known_of_plain`), as on the mailbox
(`Modules.MailboxLimit.no_conversion`). -/
abbrev isTask (G : Know) : TaskPred (IProp Ordinal.{0} Base GF) :=
  fun f a => G (task L f a)

variable {L}

/-- The code of an element of the queue: two values, the pure proposition that the element is
their pair, and the ask of the claim of the task. Its meaning is stated
(`QueueLibrary.TaskQueue.element`). -/
abbrev elementCode (t : Val) : Code L :=
  (Code.existsData fun f : Val => Code.existsData fun a : Val =>
    (Code.pure (t = hl_val((&f, &a)))).sep (Code.call (task L f a))).stated
    fun G => element (isTask L G) t

/-- The code of the content of the queue: a native points-to of a list, and the separating
conjunction of the codes of its elements. Its meaning is stated
(`QueueLibrary.LockedQueue.content`). -/
abbrev contentCode (c : Loc) : Code L :=
  (Code.existsData fun ts : List Val =>
    (Code.native iprop(c ↦ listVal ts) HasRank.fits).sep (Code.bigSepL elementCode ts)).stated
    fun G => content (element (isTask L G)) c

/-- The code of the body of the invariant of the queue `(#l, #c)`: the lock held, or free next to
the content. Its meaning is stated (`QueueLibrary.Lock.lockBody`). -/
abbrev bodyCode (l c : Loc) : Code L :=
  ((Code.native iprop(l ↦ hl_val(#true)) HasRank.fits).or
    ((Code.native iprop(l ↦ hl_val(#false)) HasRank.fits).sep (contentCode c))).stated
    fun G => lockBody l (content (element (isTask L G)) c)

/-- The code is a layout of the queue at every knowledge: its formula, as a label, reads as the
body of the invariant (`Level.interp_self`, `Code.read`). -/
theorem layout (l c : Loc) (G : Know) :
    Layout (L.dec G) (isTask L G) 0 (bodyCode (L := L) l c).form l c :=
  ⟨(L.interp_self G _).trans ((bodyCode l c).read G)⟩

variable [InvIn GF (Form S A)]

variable (L) in
/-- The handle of a queue: `q` is a pair of cells `(#l, #c)`, with the invariant of the code of
their body. -/
abbrev isQueue (q : Val) : IProp Ordinal.{0} Base GF :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ (bodyCode (L := L) l c).handle NSet.univ)

/-! ## The operations at every knowledge -/

theorem sendAt (G : Know) (J : CallSpec (IProp Ordinal.{0} Base GF) (IName Ordinal.{0}) Exp Val) :
    Send (plain L.domain (L.dec G) J) (isQueue L) (isTask L G) put where
  send q f a Φ := by
    iintro ⟨#Hq, Ht, HΦ⟩
    icases Hq with ⟨%l, %c, %hq, #Hinv⟩
    subst hq
    iapply (layout l c G).putAt (L.nspace_subset_domain _) (f := f) (a := a)
    isplitl []
    · iexact Hinv
    isplitl [Ht]
    · iexact Ht
    · iexact HΦ

theorem pollAt (G : Know) (J : CallSpec (IProp Ordinal.{0} Base GF) (IName Ordinal.{0}) Exp Val)
    (call : Call (plain L.domain (L.dec G) J) (isTask L G)) :
    Poll (plain L.domain (L.dec G) J) (isQueue L) runTask where
  poll q := by
    iintro #Hq
    icases Hq with ⟨%l, %c, %hq, #Hinv⟩
    subst hq
    iapply (layout l c G).runAt (L.nspace_subset_domain _) call.call
    iexact Hinv

/-- A task of a knowledge `G` runs against the call specification relative to `G`, by its
licence (`pwp_of_callClaim`). -/
theorem callAt (G : Know) (J : CallSpec (IProp Ordinal.{0} Base GF) (IName Ordinal.{0}) Exp Val) :
    Call (plain L.domain (L.dec G) (callsRelative L masks J G)) (isTask L G) where
  call _ _ := pwp_of_callClaim rfl

/-! ## The contracts at what is known -/

section Theory
variable (T : Theory L) {J : CallSpec (IProp Ordinal.{0} Base GF) (IName Ordinal.{0}) Exp Val}
  [Calls (Expr := Exp) T masks J]

theorem call : Call (T.wp full) (isTask L T.known) where
  call f a := T.known_wp full hl(v(&f) v(&a)) fun _ => Code.pure True

theorem send : Send (T.wp full) (isQueue L) (isTask L T.known) put :=
  sendAt T.known J

theorem poll : Poll (T.wp full) (isQueue L) runTask :=
  pollAt T.known J (call T)

theorem start : Start (T.wp full) (isQueue L) init where
  start Φ := by
    refine Entails.trans ?_ (QueueLibrary.TaskQueue.init_spec (fun l c => layout l c T.known)
      (L.nspace_subset_domain NSet.univ) NSet.predInfinite_univ (call T).call)
    iintro HΦ %l %c #Hq
    iapply HΦ
    imodintro
    iexists l, c
    isplitl []
    · ipureintro; rfl
    · iexact Hq

include J in
/-- The indexed registration rule of the queue: at a generated knowledge that contains the claims
of the callbacks, each body is given the operations at that knowledge, and the β-step of its call
is the guard of validity (`Theory.valid_of_pure_step`). -/
theorem groupRegistration : GroupRegistration (isQueue L) (isTask L T.known) put runTask where
  register _ _ f a _ hstep hbody := by
    refine T.known_cofix_map (fun i => task L (f i) (a i)) fun G hG hP i => ?_
    refine .trans ?_ (T.valid_of_pure_step (hstep i))
    exact hbody L.domain (L.dec G) (callsRelative L masks J G) (isTask L G)
      (sendAt G _) (pollAt G _ (callAt G J)) (callAt G J)
      (fun f' a' => hG.known_le (task L f' a')) hP i

include J in
theorem registration : Registration (isQueue L) (isTask L T.known) put runTask :=
  (groupRegistration T).registration

end Theory

/-! ## The world of the calls and the stored updates -/

example : Start (MixedWorld.wp full) (isQueue MixedWorld.level) init :=
  start MixedWorld.theory

example : Send (MixedWorld.wp full) (isQueue MixedWorld.level)
    (isTask MixedWorld.level MixedWorld.known) put :=
  send MixedWorld.theory

example : Registration (isQueue MixedWorld.level) (isTask MixedWorld.level MixedWorld.known)
    put runTask :=
  registration MixedWorld.theory

end Modules.Queue
end NoStepIndex

end
