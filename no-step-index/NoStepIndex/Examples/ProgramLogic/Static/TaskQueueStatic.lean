module

public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueue
public import NoStepIndex.ProgramLogic.Tokens.Table
public import NoStepIndex.HeapLang.TokensAdequacy
public import NoStepIndex.ProgramLogic.Level.Licence

/-! # The task queue as a static library: creation is a call, instances are tokens

The interface of the queue of `Examples/ProgramLogic/Library/TaskQueue.lean` is *per instance*: `queueIface r q`
mentions the run-time value `q` of one queue, and the lock invariant of a queue mentions the
ambient interface. A program that creates a queue is verified in two parts (the creation at the
host, the rest against the interface of that queue), linked after the creation; the number of
queues is fixed by the proof. Here the queue is a *static library*: one interface, fixed before
the program runs, in which creation is itself an operation and each queue is used through a
persistent ghost token. The code of the queue does not change (`initV`, `putV`, `runTaskV`,
`workerV`); `init`, the fork of the worker included, is the creation operation.

**The interface** (`queueLib r γ`, at the rank `r` of the queues, over the registry `γ` of the
token interface `TokenG`, `Model/Tokens/Tokens.lean`; the base `B` has the registry of values
`RegCam Val` as a component, `TokenIn Val B`, next to the heap):

    init #()       at any mask,  returns some `q` with `tok γ q`             (`initCalls γ`)
    put q (f, a)   given `tok γ q`: the call `put` of `queueCalls r q`
    runTask q      given `tok γ q`: the call `runTask` of `queueCalls r q`

The second and third lines are the family over tokens `CallSpec.family (tok γ) (queueCalls r)`
(`ProgramLogic/Judgment/Licence.lean`). No run-time value occurs in the interface: a queue is
named by its token, which is ownership of the base, of rank zero (`HasRank.tok`), so it fits at
every rank: the interface preserves fitting at `r` (`queueLib_fitsAt`, by
`CallSpec.FitsAt.family_of_hasRank` for the family), a task specified against it is stored in a
queue as it is (`fits_taskWp`), and a task may hold the tokens of queues in its specification.

**The rules of the clients**, against any ambient interface `J` that contains the
interface of the library, over any domain, at any coinduction hypothesis: `pwp_init` (the call
returns a queue with its token), `pwp_put_tok` and `pwp_runTask_tok` (the rules `pwp_put` and
`pwp_runTask` of the per-instance interface, with the token), `pwp_worker_tok` (the worker as a
client, from the token, by coinduction).

**The bridge from a queue to the library** (`pwp_of_queue`): given the token `tok γ q`, a judgment
against `queueIface r q ∪ J` is one against `J`, for every ambient interface `J` that contains the
interface of the library and frames persistent propositions (`Iface.PersFrame`; the interface of
the library does, `persFrame_queueLib`: creation is first order, `firstOrder_initCalls`, and the
calls of a queue frame them, `persFrame_queueCalls`). It is `CallSpec.gwp_of_instance`
(`ProgramLogic/Judgment/Licence.lean`) for the family of the queues' calls. So a client may
prove everything after a creation against the per-instance interface of the new queue, with the
per-instance rules (`pwp_put`, `pwp_runTask`) and the per-instance task lemmas of
`Examples/ProgramLogic/Library/TaskQueueClient.lean`, and use the token once, to move.

**The handle** of the library is one *master invariant* that holds the handles of all registered
queues, an invariant family over the tokens of `γ` (`Model/Tokens/InvFam.lean`):

    queueFam r N M γ J  :=  invFam M γ (λ q, isQueue r N q J)

The handle `isQueue r N q J` of a queue has the rank `Rank.succ r`; the master invariant is in
the namespace `M` at that rank, so its names are `nspace (Rank.succ r) M` and the handle
`queueFam` has the rank `Rank.succ (Rank.succ r)`.

| Iris | here |
|---|---|
| `inv N P` (one queue's handle) | `tok γ q`: a persistent token, of rank zero |
| `wsat` (all invariants' bodies) | the master invariant `queueFam`: the queues' handles `isQueue` |
| allocation of `inv N P` | in the call `init`: `isQueue_alloc`, then `invFam_register` |
| opening `inv N P` | `invFam_lookup` (master invariant and token), then `queue_implements` |
| `wsat` at the start of a run | `queueFam_alloc` from `tokAuth γ []`, from `tokFree []` |
| creation, returning the handle | the call `init #()` (`initCalls γ`): returns `q` and `tok γ q` |
| a call with the handle | a call of the family: `put q`, `runTask q` with `tok γ q` |

**The implementation, stated once** (`queueLib_implements`): for every composable ambient
interface `J` that preserves fitting at `r` and contains the interface of the library, and every
residual interface `J'`, the master invariant implements the calls of the library made by clients
at the level `r` against `J`, with the names `nspace r N ∪ nspace (Rank.succ r) M`, in every
larger linking context. It is the union (`Implements.union_shared`, the same names and handle)
of the family part, `Implements.invFam` (`NoStepIndex/ProgramLogic/Tokens/Table.lean`) from the
per-instance `queue_implements` (raised to the common names by `Implements.mono`), and of the
creation part,
`initCalls_implements`: the code of `init` runs at the host (two allocations), the queue's
invariant is allocated for the ambient interface `J` (`isQueue_alloc`) and registered
(`invFam_register`), the worker is forked, and `q` is returned with its token. The forked worker
is a *client* thread: it is verified against `J` at the level `r` by `pwp_worker_tok` (from the
token), handed to the linked family by `linked_intro`, and the fork, which is not in tail position
(`fork (worker q); q`), puts it into the coinduction hypothesis of the implementation, the linked
family (`pwp_fork_hyp_reshape`, `HeapLang/Reshape.lean`).

**Linking** (`queueLib_link`, by `CallSpec.pwpAt_link_names` with the names of the queues and of
the master invariant): a client at the level `r` against the interface of the library, with the
master invariant whose queues store tasks against that interface, is a closed program at every
level `b` above `Rank.succ r`. With the allocation of the master invariant (`queueFam_alloc`):
`queueLib_closed`, from `tokAuth γ []` and one client proof at the level `r`. A program that
creates queues and uses them is one proof against one interface, linked once, with one master
invariant allocated before it starts; the number of queues it creates need not be known
(`Examples/ProgramLogic/Static/TaskQueueStaticClient.lean`: a task that creates a queue each time it runs, two
queues with a task that holds both tokens, and the original `main` of
`Examples/ProgramLogic/Library/TaskQueueClient.lean`).

## What is shown

* The interface: `initCalls`, `queueLib`, `queueLibIface`; fitting (`initCalls_fitsAt` at every
  rank, `queueLib_fitsAt_of_le`, the instance `queueLib_fitsAt`); framing of persistent
  propositions (the instances `firstOrder_initCalls`, `persFrame_queueLib`).
* The rules of the clients: `pwp_init`, `pwp_put_tok`, `pwp_runTask_tok`, `pwp_worker_tok`.
* The bridge from the interface of a queue to the interface of the library: `pwp_of_queue` (with
  `sub_family_of_sub_queueLib`).
* The handle `queueFam` (persistent, of rank `Rank.succ (Rank.succ r)`) and its allocation
  `queueFam_alloc`.
* The implementation: `initCalls_implements`, `queueLib_implements`.
* Linking: `queueLib_link`, `queueLib_closed`.

## What is not shown

* One library has one rank `r` and one namespace `N` for all its queues; queues of another rank
  are another library (another registry name `γ`).
* A token is never revoked and a queue is never deallocated (`invFam` has no removal).
* The bridge `pwp_of_queue` is for ambient interfaces that frame persistent propositions; the
  rules of the clients (`pwp_put_tok`, …) are stated for every ambient interface, and the
  implementation for every composable one that preserves fitting. With the bridge, the tasks of the
  per-instance examples (`Examples/ProgramLogic/Library/TaskQueueClient.lean`, proved against every interface
  that contains `queueIface r q`) *are* moved to the interface of the library, with no new proof.
  The interface of the library contains the calls of `q` only under the token `tok γ q`, which is
  not a containment of interfaces (`Iface.Sub`); the bridge carries the persistent token through the
  judgment (`gwp_mono_iface_pers`, `ProgramLogic/Judgment/World.lean`) into every step, every forked
  thread and every task handed to `put` (`Examples/ProgramLogic/Static/TaskQueueStaticClient.lean`:
  `decr_spec_tok`, `forever_spec_tok`, …, and the original `main` as one client,
  `main_static_spec`).
* As in `Examples/ProgramLogic/Library/TaskQueue.lean`: safety only, the postcondition of a task is `True`,
  nothing about fairness or liveness.

## Compared with the per-instance interface

A program that creates queues is one proof against one interface, linked once, and the number of
queues need not be known when it is linked. What it costs:

* the rules of the clients do not determine the rank `r` and the registry `γ` of the library from
  the expression of the call, so they are given (`pwp_init r (γ := γ)`, …);
* a call of a queue needs the queue's token in the client's context; the token is persistent and
  of rank zero, and a specification that calls a queue of the library carries it (`ping_spec`,
  whose task calls two queues). The token need not be threaded through each rule: a client may
  prove everything after the creation against the per-instance interface `queueIface r q ∪ J`,
  with the per-instance rules and lemmas, and move to `J` once by `pwp_of_queue`
  (`main_static_spec`, from the proof of `main_spec`); a task of one queue is proved once against
  every interface that contains `queueIface r q`, and holds against the library from the token
  (`forever_spec_tok`);
* the master invariant is one rank above the queues, so the library is linked at a level above
  `Rank.succ r`, one level higher than a queue linked alone (`queue_link`, above `r`);
* the implementation of creation runs client code (the forked worker calls the library), so it
  asks the ambient interface to contain the interface of the library, and the fork, in the middle
  of `init`, needed a fork that keeps the hypothesis of the implementation in its context
  (`pwp_fork_hyp_reshape`, from `gwp_fork_ctx`, `HeapLang/Laws.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TaskQueueStatic
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-- The token of a queue has the least rank: it is ownership of the base. -/
example (γ : Nat) (q : Val) : HasRank (tok γ q : QProp I B GF) Rank.zero := inferInstance

/-! ## The static call specification -/

/-- Creation as a call: `init #()` returns a queue `q` with its token `tok γ q`. -/
def initCalls (γ : Nat) : CallSpec (QProp I B GF) (IName I) Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&initV) #())⌝ ∗ ∀ q, tok γ q -∗ Q q)
  mono _ _ _ _ _ _ := .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%h, HQ⟩, HQQ⟩
    isplitr
    · ipureintro; exact h
    · iintro %q #Htok
      iapply HQQ
      iapply HQ
      iexact Htok
  not_value := by
    intro W E e Q
    iintro ⟨%h, -⟩
    ipureintro; rw [h]; rfl
  mask_mono _ _ _ _ _ _ := .rfl

omit [HeapIn Loc (Option Val) B] in
/-- The creation call, unfolded. -/
theorem initCalls_spec {γ : Nat} {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → QProp I B GF} :
    (initCalls γ).spec W E e Q = iprop(⌜e = hl(v(&initV) #())⌝ ∗ ∀ q, tok γ q -∗ Q q) :=
  rfl

/-- The queue library: creation, and the calls of every registered queue. -/
def queueLib (r : I) (γ : Nat) : CallSpec (QProp I B GF) (IName I) Exp Val :=
  initCalls γ ∪ CallSpec.family (tok γ) (queueCalls r)

omit [HeapIn Loc (Option Val) B] in
/-- The queue library, unfolded: a creation call, or a call of a queue whose token is given. -/
theorem queueLib_spec {r : I} {γ : Nat} {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)}
    {e : Exp} {Q : Val → QProp I B GF} :
    (queueLib r γ).spec W E e Q =
      iprop((initCalls γ).spec W E e Q ∨ ∃ q, tok γ q ∗ (queueCalls r q).spec W E e Q) :=
  rfl

/-- The interface of the queue library: its calls, in any evaluation context. -/
abbrev queueLibIface (r : I) (γ : Nat) : QIface I B GF := (queueLib r γ).iface

/-- The creation call preserves fitting at every rank: the token is ownership of the base. -/
instance initCalls_fitsAt {γ : Nat} {b : I} : (initCalls (B := B) (GF := GF) γ).FitsAt b :=
  ⟨fun _ _ _ _ _ _ hQ => (fits_pure _ _).sep (Fits.forall fun q => (fits_tok b γ q).wand (hQ q))⟩

omit [HeapIn Loc (Option Val) B] in
/-- The queue library of rank `r` preserves fitting at every rank `b` from `r` on. -/
theorem queueLib_fitsAt_of_le {r b : I} {γ : Nat} (h : r ≤ b) :
    (queueLib (B := B) (GF := GF) r γ).FitsAt b :=
  haveI : ∀ q, (queueCalls (B := B) (GF := GF) r q).FitsAt b := fun _ => queueCalls_fitsAt_of_le h
  CallSpec.FitsAt.union (h₂ := CallSpec.FitsAt.family fun q => fits_tok b γ q)

/-- The queue library preserves fitting at its rank `r`; so does its interface, by instance
search. -/
instance queueLib_fitsAt {r : I} {γ : Nat} : (queueLib (B := B) (GF := GF) r γ).FitsAt r :=
  queueLib_fitsAt_of_le Rank.le_rfl

/-- The interface of the library preserves fitting at `r` (by instance search, through
`Iface.FitsAt.callSpec_iface`), and so does the family of the queues' calls alone
(`CallSpec.FitsAt.family_of_hasRank`: the tokens have rank zero). -/
example {r : I} {γ : Nat} : (queueLibIface (B := B) (GF := GF) r γ).FitsAt r ∧
    (CallSpec.family (tok γ) (queueCalls (B := B) (GF := GF) r)).FitsAt r :=
  ⟨inferInstance, inferInstance⟩

/-- A task specified against the interface of the library fits at the rank `r` of the queues: it
is stored in a queue of the library as it is (`fits_taskWp`). -/
example [LabelGS I B GF U] {r : I} {γ : Nat} (f a : Val) :
    Fits r (taskWp r (queueLibIface (B := B) (GF := GF) r γ) f a) :=
  fits_taskWp f a

/-- The creation call is first order: it does not read the family of weakest preconditions (it
takes no task). So it frames persistent propositions (`CallSpec.persFrame_of_firstOrder`). -/
instance firstOrder_initCalls {γ : Nat} : (initCalls (I := I) (B := B) (GF := GF) γ).FirstOrder :=
  ⟨fun _ _ _ _ _ => .rfl⟩

/-- The queue library frames persistent propositions: creation is first order, and the family of
the queues' calls frames them (`persFrame_queueCalls`, `CallSpec.persFrame_family`). So does its
interface, by instance search (`CallSpec.persFrame_iface`), and every union with the interface of
a queue: the bridge `pwp_of_queue` applies at the interface of the library. -/
instance persFrame_queueLib {r : I} {γ : Nat} : (queueLib (B := B) (GF := GF) r γ).PersFrame :=
  CallSpec.persFrame_union

/-- The interface of the library frames persistent propositions, alone and joined with the
interface of a queue (by instance search). -/
example {r : I} {γ : Nat} {q : Val} : (queueLibIface (B := B) (GF := GF) r γ).PersFrame ∧
    (queueIface (B := B) (GF := GF) r q ∪ queueLibIface r γ).PersFrame :=
  ⟨inferInstance, inferInstance⟩

omit [HeapIn Loc (Option Val) B] in
/-- An interface that contains the interface of the library contains the interface of the family
of the queues' calls over the tokens of `γ`. -/
theorem sub_family_of_sub_queueLib {r : I} {γ : Nat} {J : QIface I B GF}
    [Iface.Sub (queueLibIface r γ) J] :
    Iface.Sub (CallSpec.family (tok γ) (queueCalls (B := B) (GF := GF) r)).iface J :=
  ⟨Iface.le_trans (CallSpec.iface_le_union_right (C₁ := initCalls γ))
    (Iface.Sub.le (J := queueLibIface r γ))⟩

/-! ## The rules of the clients -/

section Client

variable {r : I} {γ : Nat} {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF}
  {J : QIface I B GF} {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)}

variable (r) in
/-- The rule of `init` for the clients of the library, over any domain, against an ambient
interface that contains the interface of the library, at any mask and any coinduction
hypothesis: the call returns a queue `q` with its token. -/
theorem pwp_init [Iface.Sub (queueLibIface r γ) J] {Φ : Val → QProp I B GF} :
    iprop(∀ q, tok γ q -∗ Φ q) ⊢ pwp S d J X E hl(v(&initV) #()) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueLib r γ))
  rw [queueLib_spec, initCalls_spec]
  iintro HΦ
  ileft
  isplitr
  · ipureintro; rfl
  · iexact HΦ

variable (r) in
/-- The rule of `put` for the clients of the library: the token of the queue, the task with its
weakest precondition at the mask `cut r` (which may be in the coinduction hypothesis `X`), and
the postcondition at `#()`. -/
theorem pwp_put_tok [Iface.Sub (queueLibIface r γ) J] {q f a : Val} {Φ : Val → QProp I B GF} :
    tok γ q ∗ iprop(X (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∨
        pwp S d J X (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))) ∗ Φ hl_val(#()) ⊢
      pwp S d J X E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueLib r γ))
  rw [queueLib_spec]
  refine Entails.trans ?_ or_intro_r
  refine Entails.trans ?_ (exists_intro q)
  rw [queueCalls_spec]
  iintro ⟨#Htok, Hwp, HΦ⟩
  isplitr
  · iexact Htok
  ileft
  iexists f, a
  isplitr
  · ipureintro; rfl
  isplitl [Hwp]
  · iexact Hwp
  · iexact HΦ

/-- The rule of `runTask` for the clients of the library, at a mask that contains `cut r`: the
token of the queue. -/
theorem pwp_runTask_tok [Iface.Sub (queueLibIface r γ) J] {q : Val} {Φ : Val → QProp I B GF}
    (hE : NSet.Subset (cut r) E) :
    tok γ q ∗ iprop(∀ v, Φ v) ⊢ pwp S d J X E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueLib r γ))
  rw [queueLib_spec]
  refine Entails.trans ?_ or_intro_r
  refine Entails.trans ?_ (exists_intro q)
  rw [queueCalls_spec]
  iintro ⟨#Htok, HΦ⟩
  isplitr
  · iexact Htok
  iright
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  · iexact HΦ

variable (γ) in
/-- The coinduction hypothesis of the worker as a client of the library: its call at the mask
`E`, with the token of its queue. -/
abbrev workerTokHyp (q : Val) (E : NSet (IName I)) : Cfg I B GF → QProp I B GF := fun a =>
  iprop(⌜a = (E, hl(v(&workerV) v(&q)), fun _ => iprop(False))⌝ ∗ tok γ q)

/-- One round of the worker as a client of the library: the call `runTask` with the token, then
the call of the worker again, into the coinduction hypothesis. -/
theorem workerTokHyp_pwp [Iface.Sub (queueLibIface r γ) J] {q : Val}
    (hE : NSet.Subset (cut r) E) (a : Cfg I B GF) :
    workerTokHyp γ q E a ⊢ pwp S d J (workerTokHyp γ q E) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Htok⟩
  subst ha
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply pwp_runTask_tok (r := r) (γ := γ) hE
    isplitl []
    · iexact Htok
    · iintro %v
      itrivial
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  isplitr
  · ipureintro; rfl
  · iexact Htok

variable (r) in
/-- The worker is a client of the library: from the token of its queue, against an ambient
interface that contains the interface of the library, at a mask that contains `cut r`, it calls
`runTask` for ever (by the coinduction of `pwp`) and never returns. -/
theorem pwp_worker_tok [Iface.Sub (queueLibIface r γ) J] {q : Val}
    (hE : NSet.Subset (cut r) E) :
    tok γ q ⊢ pwp S d J ⊥ E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iintro #Htok
  iapply pwp_pcoind (workerTokHyp_pwp (S := S) (d := d) (J := J) (r := r) (γ := γ) (q := q) hE)
  isplitr
  · ipureintro; rfl
  · iexact Htok

/-! ### From the interface of a queue to the interface of the library -/

variable (r) in
/-- **The bridge, for the library.** Given the token `tok γ q` of a registered queue, a judgment
against the interface `queueIface r q` of that queue joined with an ambient interface `J` that
contains the interface of the library and frames persistent propositions is a judgment against
`J`, at the same coinduction hypothesis: `CallSpec.gwp_of_instance` for the family of the queues'
calls over the tokens of `γ`, which `J` contains (`sub_family_of_sub_queueLib`). The token enters
every step, every forked thread and every task handed to `put` (`persFrame_queueCalls`). So the
per-instance rules (`pwp_put`, `pwp_runTask`) and the client lemmas of
`Examples/ProgramLogic/Library/TaskQueueClient.lean` (`forever_spec_sub`, …) are used after a creation, and the
token is used once, here. -/
theorem pwp_of_queue [J.PersFrame] [Iface.Sub (queueLibIface r γ) J] {q : Val} {e : Exp}
    {Φ : Val → QProp I B GF} :
    tok γ q ∗ pwp S d (queueIface r q ∪ J) X E e Φ ⊢ pwp S d J X E e Φ :=
  haveI := sub_family_of_sub_queueLib (r := r) (γ := γ) (J := J)
  CallSpec.gwp_of_instance

/-- The rule of `put` with the token follows from the per-instance rule `pwp_put` through the
bridge, for an ambient interface that frames persistent propositions (`pwp_put_tok` asks for no
framing: it is the call of the family, made directly). -/
example [J.PersFrame] [Iface.Sub (queueLibIface r γ) J] {q f a : Val} {Φ : Val → QProp I B GF} :
    tok γ q ∗ pwp S d J ⊥ (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True)) ∗ Φ hl_val(#()) ⊢
      pwp S d J ⊥ E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  iintro ⟨#Htok, Hwp, HΦ⟩
  iapply pwp_of_queue r (γ := γ)
  isplitr
  · iexact Htok
  iapply pwp_put (r := r)
  isplitl [Hwp]
  · iright
    iapply pwp_sub_iface $$ Hwp
  · iexact HΦ

end Client

/-! ## The handle: one master invariant -/

section Handle

variable [LabelGS I B GF U]

/-- The handle of the library: one master invariant, in the namespace `M` at the rank
`Rank.succ r`, that holds the handles `isQueue r N q J` of all registered queues (an invariant
family over the tokens of the registry `γ`, `invFam`). -/
abbrev queueFam (r : I) (N M : Name → Prop) (γ : Nat) (J : QIface I B GF) [J.FitsAt r] :
    QProp I B GF :=
  invFam M γ (fun q => isQueue r N q J) (r := Rank.succ r)

/-- The handle of the library is persistent, of rank `Rank.succ (Rank.succ r)`. -/
example {r : I} {N M : Name → Prop} {γ : Nat} {J : QIface I B GF} [J.FitsAt r] :
    Persistent (queueFam r N M γ J) ∧ HasRank (queueFam r N M γ J) (Rank.succ (Rank.succ r)) :=
  ⟨inferInstance, inferInstance⟩

end Handle

/-! ## The implementation, stated once -/

section Impl

variable [LabelGS I B GF U] {r : I} {γ : Nat} {N M : Name → Prop}

/-- **The implementation of creation.** For every composable ambient interface `J` that preserves
fitting at `r` and contains the interface of the library, the master invariant implements the
creation call made by clients at the level `r` against `J`, with the names of the queues'
invariants and of the master invariant, in every larger linking context. The code of `init` runs
at the host: two allocations, the allocation of the queue's invariant with tasks against `J`
(`isQueue_alloc`), its registration in the master invariant (`invFam_register`, which gives the
token), the fork of the worker, and the return of `q` with its token. The forked worker is client
code: it is verified against `J` at the level `r` (`pwp_worker_tok`, from the token), handed to
the linked family (`linked_intro`), and forked into the coinduction hypothesis
(`pwp_fork_hyp_reshape`). The rest is closed code, against the empty interface (`gwp_of_empty`). -/
theorem initCalls_implements {J J' : QIface I B GF} [J.FitsAt r]
    [Iface.Sub (queueLibIface r γ) J] (hN : NSet.Infinite N) :
    (initCalls γ).Implements (cut r) (dec LabelGS.interp) J
      (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (queueFam r N M γ J) J' := by
  intro T R hR hT hRR E e Q hE
  haveI := hR
  have hTS : NSet.Subset T (NSet.union (cut r) T) := NSet.subset_union_right _ _
  have hrS : NSet.Subset (cut r) (NSet.union (cut r) T) := NSet.subset_union_left _ _
  have hNS : NSet.Subset (nspace r N) (NSet.union (cut r) T) :=
    NSet.Subset.trans (fun k hk => hT k (Or.inl hk)) hTS
  have hMS : NSet.Subset (nspace (Rank.succ r) M) (NSet.union (cut r) T) :=
    NSet.Subset.trans (fun k hk => hT k (Or.inr hk)) hTS
  have hME : NSet.Subset (nspace (Rank.succ r) M) E := fun k hk => hE k (hT k (Or.inr hk))
  refine Entails.trans ?_ gwp_of_empty
  rw [initCalls_spec]
  iintro ⟨#HR, %he, HQ⟩
  subst he
  ihave #Hfam := hRR $$ HR
  hl_rec
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod isQueue_alloc (q := hl_val((#l, #c))) (J := J) hN hNS $$ [Hl Hc] with #Hq
  · iexists l, c
    isplitr
    · ipureintro; rfl
    isplitl [Hl]
    · iexact Hl
    · rw [listVal_nil]
      iexact Hc
  imod invFam_register (D := LabelGS.interp) hMS hME hl_val((#l, #c)) $$ [Hfam Hq] with #Htok
  · isplitl []
    · iexact Hfam
    · iexact Hq
  iapply pwp_fork_hyp_reshape
  · ileft
    iapply linked_intro hTS
    isplitl []
    · iexact HR
    · iapply pwp_wand
      isplitl []
      · iapply pwp_worker_tok r (γ := γ) hrS
        iexact Htok
      · iintro %v H
        iexfalso
        iexact H
  · hl_pures
    hl_value
    iapply HQ
    iexact Htok

/-- **The implementation of the library, stated once.** For every composable ambient interface
`J` that preserves fitting at `r` and contains the interface of the library, and every residual
interface `J'`, the master invariant implements the calls of the library made by clients at the
level `r` against `J`, with the names of the queues' invariants (`nspace r N`) and of the master
invariant (`nspace (Rank.succ r) M`): the union (`Implements.union_shared`) of creation
(`initCalls_implements`) and of the family of the queues' calls (`Implements.invFam`, from the
per-instance `queue_implements` raised to the common names: a table of tokens whose handles
implement their calls is a consistent knowledge). -/
theorem queueLib_implements {J J' : QIface I B GF} [J.FitsAt r]
    [Iface.Sub (queueLibIface r γ) J] (hN : NSet.Infinite N) :
    (queueLib r γ).Implements (cut r) (dec LabelGS.interp) J
      (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (queueFam r N M γ J) J' :=
  CallSpec.Implements.union_shared (initCalls_implements hN) <|
    CallSpec.Implements.invFam
      (fun q => (queue_implements (q := q)).mono (fun _ hk => Or.inl hk) .rfl (Iface.le_refl J'))
      (NSet.subset_union_right _ _)

end Impl

/-! ## Linking, and the master invariant -/

section Link

variable [LabelGS I B GF U] {r b : I} {γ : Nat} {N M : Name → Prop}

/-- Allocation of the master invariant, at a level `b` above its rank `Rank.succ r`: from the
authority of the empty registry `γ`, for any ambient interface. -/
theorem queueFam_alloc {J : QIface I B GF} [J.FitsAt r] (hb : Rank.succ r < b)
    (hM : NSet.Infinite M) {E : NSet (IName I)} :
    tokAuth γ [] ⊢ fupd (cut b) (dec LabelGS.interp) E E (queueFam r N M γ J) :=
  invFam_alloc_level hb hM

/-- **Linking the library.** A client at the level `r` against the interface of the library,
with the master invariant whose queues store tasks against that interface, is a closed program at
every level `b` above the rank `Rank.succ r` of the master invariant (`CallSpec.pwpAt_link_names`
with the names of the queues and of the master invariant). -/
theorem queueLib_link (hb : Rank.succ r < b) (hN : NSet.Infinite N)
    {e : Exp} {Φ : Val → QProp I B GF} :
    queueFam r N M γ (queueLibIface r γ) ∗ pwpAt r (queueLibIface r γ) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  have hrb : r < b := Rank.lt_trans (Rank.lt_succ r) hb
  have hT : NSet.Subset (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (cut b) :=
    fun k hk => hk.elim (nspace_subset_cut hrb k) (nspace_subset_cut hb k)
  CallSpec.pwpAt_link_names (Rank.le_of_lt hrb) hT (queueLib_implements hN)
    fun k hk => hk.elim (cut_mono (Rank.le_of_lt hrb) k) (hT k)

/-- **A closed program from a client of the library.** From the authority of the empty registry
`γ`, a client at the level `r` against the interface of the library is a closed program at every
level `b` above `Rank.succ r`: allocate the master invariant (`queueFam_alloc`) and link
(`queueLib_link`). -/
theorem queueLib_closed (hb : Rank.succ r < b) (hN : NSet.Infinite N)
    (hM : NSet.Infinite M) {e : Exp} {Φ : Val → QProp I B GF} :
    tokAuth γ [] ∗ pwpAt r (queueLibIface r γ) ⊥ (cut r) e Φ ⊢ pwpAt b ∅ ⊥ (cut b) e Φ := by
  iintro ⟨Hauth, Hwp⟩
  iapply fupd_gwp
  imod queueFam_alloc (N := N) (J := queueLibIface r γ) hb hM $$ Hauth with #Hfam
  imodintro
  iapply queueLib_link hb hN
  isplitr
  · iexact Hfam
  · iexact Hwp

end Link

end TaskQueueStatic
end NoStepIndex

end

end
