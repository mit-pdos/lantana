import NoStepIndex.Examples.ProgramLogic.Modules.Contracts
import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.ProgramLogic.Formula.CallsView
import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.TaskQueue

/-! # The queue by knowledge

The implementation of the contracts of `Examples/ProgramLogic/Modules/Contracts.lean` by the task
queue whose tasks are known claims (`Examples/ProgramLogic/Modules/QueueLibrary/TaskQueue.lean`),
at the world of `Examples/ProgramLogic/Formula/World.lean` (`docs/two-foundations.md` §5). At a
knowledge `G` a task is a claim of `G`, `isTask G f a = G (Claim.inject (task f a))`. The task
queue takes a family of claims: here the call claims of the world as the family `callsView` of
`ProgramLogic/Formula/CallsView.lean`, whose knowledge is the restriction of a knowledge to the
call claims. The body of the lock invariant of a queue is written once, by the constructors of
codes, with its meaning stated (`bodyCode`); its formula is the label of rank `0` of the queue's
invariant, which the view reads at every knowledge as the body (`layout`), and no proof below
sees the formula. The operations hold at every global knowledge against every interface
(`sendAt`, `pollAt`, `callAt`), which the registration rule uses, and at what is known they give
the contracts (`start`, `send`, `poll`, `call`). -/

noncomputable section

namespace NoStepIndex
namespace Modules.Queue
open Formula Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open Modules.Contracts
open QueueLibrary.Code (putV runTaskV initV listVal)
open QueueLibrary.TaskQueue (Layout element)
open QueueLibrary.Lock (lockBody)
open QueueLibrary.LockedQueue (content)

/-! ## The tasks and the invariant -/

/-- The tasks at the knowledge `G`: `isTask G f a` is the claim of `G` that `f a` is a task. -/
abbrev isTask (G : Know) : Contracts.Task Logic := fun f a => G (Claim.inject (task f a))

/-- The body of the lock invariant of the queue `(#l, #c)` at the knowledge `G`: the lock of `l`
over the list in `c`, whose elements are tasks with their claims of `G`. -/
abbrev body (l c : Loc) (G : Know) : Logic :=
  lockBody l (content (element (restrictLocal G) task) c)

/-- The code of an element of the queue: two values, the fact that the element is their pair, and
the call leaf of the task. Its meaning is stated (`QueueLibrary.TaskQueue.element`). -/
abbrev elementCode (t : Val) : Encoded level :=
  (Encoded.existsData fun f : Val => Encoded.existsData fun a : Val =>
    (Encoded.fact (t = hl_val((&f, &a)))).sep (Encoded.call (task f a))).stated
    fun G => element (restrictLocal G) task t

/-- The code of the content of the queue: a native points-to of a list, and the separating
conjunction of the codes of its elements. Its meaning is stated
(`QueueLibrary.LockedQueue.content`). -/
abbrev contentCode (c : Loc) : Encoded level :=
  (Encoded.existsData fun ts : List Val =>
    (pt c (listVal ts)).sep (Encoded.bigSep elementCode ts)).stated
    (fun G => content (element (restrictLocal G) task) c)

/-- The code of the body of the invariant of the queue `(#l, #c)`: the lock held, or free next to
the content. Its meaning is stated (`body`). -/
abbrev bodyCode (l c : Loc) : Encoded level :=
  ((pt l hl_val(#true)).disj ((pt l hl_val(#false)).sep (contentCode c))).stated (body l c)

/-- The call claims of the world as a family of claims, the view of the theory of the world
(`callsView`). -/
abbrev view : Claims Logic (IName Ordinal.{0}) (Label Ordinal.{0} Base GF U) Exp Val C :=
  callsView level masks

/-- The code is a layout of the queue for the view: at every knowledge of the view its formula,
as a label, reads as the body of the invariant at the extension of the knowledge
(`Level.interp_self`, `Encoded.read`). -/
theorem layout (l c : Loc) : Layout view domain 0 (bodyCode l c).form l c task where
  mask _ _ := rfl
  expr _ _ := rfl
  post _ _ _ := rfl
  read H _ := by
    rw [callsView_dec]
    refine (level.interp_self _ _).trans (((bodyCode l c).read _).trans ?_)
    show lockBody l (content (element (restrictLocal (extendLocal H)) task) c) = _
    rw [restrictLocal_extendLocal H]

/-- The decoder of the view at the restriction of `G` is the decoder at `G`. -/
theorem dec_restrictLocal (G : Know) : view.dec (restrictLocal G) = level.dec G := by
  rw [callsView_dec, extendLocal_restrictLocal G]

/-- The handle of a queue: `q` is a pair of cells `(#l, #c)`, with the invariant of the code of
their body. -/
abbrev isQueue (q : Val) : Logic :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ (bodyCode l c).handle NSet.univ)

/-- The program logic of the queue: the weakest precondition at what is known, at the full mask
(`wp full`), against the empty interface. -/
abbrev closedWp : Wp Logic := plainWp domain (level.dec Formula.World.known) ∅

/-! ## The operations at every global knowledge -/

section Global
variable {G : Know}

theorem sendAt (hG : Global G) (J : CallSpec Logic (IName Ordinal.{0}) Exp Val) :
    Send (plainWp domain (level.dec G) J) isQueue (isTask G) putV where
  send q f a Φ := by
    iintro ⟨#Hq, Ht, HΦ⟩
    icases Hq with ⟨%l, %c, %hq, #Hinv⟩
    subst hq
    unfold plainWp
    rw [← dec_restrictLocal]
    iapply (layout l c).submitG (theory.global_restrictLocal masks ∅ hG) (sub _) (f := f) (a := a)
    isplitl []
    · iexact Hinv
    isplitl [Ht]
    · iexact Ht
    · iexact HΦ

theorem pollAt (hG : Global G) (J : CallSpec Logic (IName Ordinal.{0}) Exp Val)
    (call : Call (plainWp domain (level.dec G) J) (isTask G)) :
    Poll (plainWp domain (level.dec G) J) isQueue runTaskV where
  poll q := by
    iintro #Hq
    icases Hq with ⟨%l, %c, %hq, #Hinv⟩
    subst hq
    unfold plainWp
    rw [← dec_restrictLocal]
    iapply (layout l c).runG (theory.global_restrictLocal masks ∅ hG) (sub _) fun f a =>
      dec_restrictLocal G ▸ call.call f a
    iexact Hinv

/-- A task of a knowledge `G` runs against the call specification relative to `G`, by its
licence (`pwp_of_claim`). -/
theorem callAt (G : Know) :
    Call (plainWp domain (level.dec G) (callsIface level masks ∅ G)) (isTask G) where
  call _ _ := pwp_of_claim masks ∅ rfl

end Global

/-! ## The contracts at what is known -/

theorem start : Start closedWp isQueue initV where
  start Φ := by
    have h := QueueLibrary.TaskQueue.init (mk := fun l c => (bodyCode l c).form) layout
      (sub _) NSet.infinite_univ (Φ := Φ)
    rw [callsView_dec, theory.extendLocal_known masks ∅] at h
    refine Entails.trans ?_ h
    iintro HΦ %l %c #Hq
    iapply HΦ
    imodintro
    iexists l, c
    isplitl []
    · ipureintro; rfl
    · iexact Hq

theorem call : Call closedWp (isTask Formula.World.known) where
  call f a := Encoded.execute (T := theory) (masks := masks) (J := ∅) full hl(v(&f) v(&a))
    fun _ => Encoded.fact True

theorem send : Send closedWp isQueue (isTask Formula.World.known) putV :=
  sendAt theory.global_known ∅

theorem poll : Poll closedWp isQueue runTaskV := pollAt theory.global_known ∅ call

end Modules.Queue
end NoStepIndex

end
