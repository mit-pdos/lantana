import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Level
import NoStepIndex.Tower.InvFam
import NoStepIndex.Tower.Saved
import NoStepIndex.Tower.Floor

/-! # Closures: function specifications allocated at run time, with no later

In Iris a closure is specified by a nested triple `□ ∀ a, {P a} f a {Q a}`; stored in an
invariant (Landin's knot: `∃ f, l ↦ f ∗ □ {True} f () {True}`) it is impredicative, and the
later of the invariant guards it. Here the weakest precondition of a function, `pwpAt r J …`, has
the rank of its level `r` (`fits_pwpAt`), and an invariant that stores it has rank `r`; a function
that opens that invariant is verified above it. This file gives the closures the treatment the
invariants have in Iris: one *static* interface, through which specifications of closures are
allocated at run time, as invariants are allocated through `wsat`.

**The design: a specification table.** A development fixes a table: two families indexed by
first-order data (an entry `x : Val`), `Pre x a` (precondition at the argument `a`) and
`Post x a v` (postcondition at the result `v`), fitting at the level `r` (`TableFits r Pre Post`).
The interface of the table (`fnCalls r γ Pre Post`, a `CallSpec`; `fnIface`, its interface) has
two operations, and mentions no run-time handle:

    create  rec f y := body   at any mask              returns fv with fnTok γ fv x
            from  □ (∀ a, fnTok γ fv x -∗ Pre x a -∗ W (cut r, body[fv/f][a/y], Post x a))
    call    fv a              at a mask ⊇ cut r         returns v with Post x a v
            from  fnTok γ fv x ∗ Pre x a

where `fv` is the closure value `rec f y := body` and `body[fv/f][a/y]` is the reduct of `fv a`.
The token `fnTok γ fv x := tok γ (fv, x)` (the registry `γ`, the pair value as the key,
`Program/Tokens.lean`) is base ghost state: persistent, of rank zero, storable anywhere. Creation is
a call specification of its own (`fnCreate`); the calls are a family over the tokens
(`CallSpec.family`, `fnCall k` for the key `k = (fv, x)`), first order: a call takes no callback.

The body of a function is proved once, persistently, at the level `r`, and may assume the token
of the function itself: a recursive call is a call of the table, through the token, with no later
and no Löb induction (`spin_spec`). A first-order invariant of rank zero can hold "the cell `l`
holds some function registered at the entry `x`" (`∃ f, l ↦ f ∗ fnTok γ f x`): recursion through
the store (Landin's knot, `knot_spec`) needs no invariant above rank zero.

**One-shot entries.** The same table has two more operations, for bodies that own resources and
run once:

    createOnce  rec f y := body   at any mask    returns fv with fnTokOnce γ fv x t ∗ fnTkt γ fv x t
                from  ∀ a, Pre x a -∗ W (cut r, body[fv/f][a/y], Post x a)    (not under □)
    callOnce    fv a              at a mask ⊇ cut r   returns v with Post x a v
                from  fnTokOnce γ fv x t ∗ fnTkt γ fv x t ∗ Pre x a

The key of a one-shot entry is `onceKey fv x t = injl ((fv, x), t)`, never a pair, so never the
key of a persistent entry; its ticket name `t` is chosen fresh at creation
(`exists_onceKey_not_mem`). The token `fnTokOnce γ fv x t` is persistent, the ticket
`fnTkt γ fv x t := tkt γ (onceKey fv x t)` exclusive (`fnTkt_exclusive`, `TicketG`), both of rank
zero. The slot of a one-shot key holds the body's judgment or the ticket (`fnBodyOnce`); a call
exchanges them (`fnCallOnce_implements`): the caller's ticket goes into the slot, the judgment
comes out and runs. This is the kernel's store (`Kernel/Store.lean`: a slot holds a record or a
token, exchanged by exclusivity) with the master invariant as its memory. The judgment fits at `r`
whatever it owns (`fits_fnBodyOnce`): token and ticket of rank zero stand for a body that closes
over anything of the table's level (`Examples/OneShot.lean`).

**The implementation, stated once.** The master invariant `fnFam r M γ Pre Post J` (an invariant
family, `invFam`, `Tower/InvFam.lean`: names `nspace r M`, a handle of rank `Rank.succ r`) holds,
for each registered key, its slot `fnSlot k := fnBody k ∨ fnBodyOnce k`: for a persistent key the
body's judgment at the level `r` against the ambient interface `J`,

    fnBody k := ∃ f y body x, ⌜k = (rec f y := body, x)⌝ ∗
                  □ (∀ a, tok γ k -∗ Pre x a -∗ pwpAt r J ⊥ (cut r) body[fv/f][a/y] (Post x a))

and for a one-shot key the judgment, not under `□`, or the ticket:

    fnBodyOnce k := ∃ f y body x t, ⌜k = onceKey (rec f y := body) x t⌝ ∗
                  ((∀ a, Pre x a -∗ pwpAt r J ⊥ (cut r) body[fv/f][a/y] (Post x a)) ∨ tkt γ k)

It fits at `r` (`fits_fnBody`, by `fits_pwpAt`) when `J` preserves fitting at `r`, as the
interface of the table does (`fnCalls_fitsAt`). Creation takes the step of `rec f y := body` to
its value for real, registers the body (`invFam_register`) and returns the token
(`fnCreate_implements`). A call looks the body up (`invFam_lookup`, `fnFam_lookup`), applies it to
the token and the precondition, takes the β-step of `fv a` for real (`pwp_pure_step_coind`) and
hands the body's judgment for the reduct, raised to the mask of the call (`gwp_mask_mono`) and
with the postcondition of the call (`pwp_wand`), to the linked family (`linked_intro`), as the
queue's `runTask` does with a stored task (`fn_beta_linked`, `fnCall_implements`). So every call
of the table is followed by a real step of the implementation before the client code continues.
One-shot creation registers at a fresh key (`invFam_register_fresh`, which also hands out the
ticket); a one-shot call opens the slot, exchanges the ticket for the judgment and ends with the
same β-step (`fnCreateOnce_implements`, `fnCallOnce_implements`). Together: `fn_implements`
(`Implements.union_shared` of creation, `Implements.family` of the calls and the two one-shot
operations), for every composable ambient interface that preserves fitting at `r`. Linking at a
level `b > r`: `fn_link`, and `fn_link_alloc` from the authority of an empty registry; at the
ranks `Nat`, from the empty heap: `fn_adequacy`.

**Programs** (HeapLang):

    spin      := λ _, (rec f x := f x) #()
    knot      := λ _, let l := ref (λ x, x); l ← (λ x, (!l) x); (!l) #()
    mkCounter := λ _, let c := ref #0; λ _, c ← !c + #1
    counters  := λ _, let c1 := mkCounter #(); let c2 := mkCounter #(); c1 #(); c2 #(); c1 #()

(`spinV`, `knotV`, `mkCounterV`, `countersV`.) Every `λ` that the proofs register is evaluated
at run time: a creation.

| Iris | here |
|---|---|
| an invariant `inv N P`, all bodies in `wsat` | a token `fnTok γ f x`, all bodies in the master invariant `fnFam` |
| a nested triple `□ ∀ a, {P a} f a {Q a}`, under a later in an invariant | an entry `x` of the table and the token `fnTok γ f x` (rank zero) |
| Löb induction for a recursive function | the token of the function, given to its body |
| a saved predicate as the specification chosen at run time | an entry of the table of saved predicates (`savedPre`, `savedPost`) |
| Landin's knot: `∃ f, l ↦ f ∗ □ {True} f () {True}` | `∃ f, l ↦ f ∗ fnTok γ f #()`, an invariant of rank zero |
| a one-shot triple `{P a} f a {Q a}` that owns resources | a one-shot entry: `fnTokOnce γ f x t ∗ fnTkt γ f x t` (rank zero) |

## What is shown

* The interface: `fnCalls` (`fnCreate`, `fnCall`, `fnCreateOnce`, `fnCallOnce`), its fitting
  (`fnCalls_fitsAt_of_le`, the instance `fnCalls_fitsAt`), and the rules for clients against any
  ambient interface that contains it, over any domain: creation `pwp_fn_create` (the body at the
  empty hypothesis, at any coinduction hypothesis) and `pwp_fn_create_hyp` (the body's
  configuration may be in the coinduction hypothesis), the call `pwp_fn_call`; for one-shot
  entries `pwp_fn_create_once`, `pwp_fn_create_once_hyp` and `pwp_fn_call_once`.
* The master invariant (`fnBody`, `fnBodyOnce`, `fnSlot`, `fnFam`, `fits_fnBody`,
  `fits_fnBodyOnce`), the implementation (`fnCreate_implements`, `fnCall_implements`,
  `fnCreateOnce_implements`, `fnCallOnce_implements`, `fn_implements`), linking (`fn_link`,
  `fn_link_alloc`) and adequacy from the empty heap, at the decoder of any instance
  (`fn_adequacy_of_invGS`) and with no application labels (`fn_adequacy`).
* A table that does not start empty: functions written as values in the program text are
  registered when the table is linked, their bodies proved under the tokens of all of them
  (`fnBody_intro`, `fn_link_alloc_of`, `fn_adequacy_init`; `staticSpin_spec`, `staticSpin_safe`);
  one-shot entries too, with their tokens and tickets (`fnBodyOnce_intro`,
  `fn_link_alloc_once_of`, `fn_adequacy_once_init`), at no extra cost: the persistent versions are
  their instances with no one-shot key.
* Recursion through the token: `spin_spec`, `spin_safe`.
* Landin's knot, one client proof at a level `r ≥ 1` against the constant table `True`/`True`,
  with the invariant `∃ f, l ↦ f ∗ fnTok γ f #()` of rank zero (`knot_spec`); `knot_safe`: from the
  empty heap no thread of any reachable configuration is stuck (the table at level `1`, the
  program at level `2`).
* Entries chosen at run time: counters, each registered at the entry `#c` of its own cell, with
  `Pre #c _ = Post #c _ _ = ∃ n, c ↦ #n` (`mkCounter_spec`, `counters_spec`, `counters_safe`).
* The table of saved predicates (`Tower/Saved.lean`, at the ranks `Nat`): an entry is a pair of
  names encoded as a value (`encodeName`, injective), naming a saved precondition and a saved
  postcondition, each the floor at a rank below `r` of an arbitrary predicate (`savedPre`,
  `savedPost`, `tableFits_saved`); creation in the form "allocate the two saved predicates, then
  create the closure at their entry" (`pwpAt_fn_create_saved`) and the call
  (`pwp_fn_call_saved`). This one static table carries arbitrary specifications, stored at a rank
  below `r`, chosen at run time; `Examples/SavedFn.lean` packs an entry as a persistent triple.

## What is not shown

* A persistent body is stored under `□` and may be called any number of times; a one-shot body
  is called at most once, and a used slot is never re-armed (a new closure is a new entry). No
  registration is revoked (a token is never revoked, a key never reclaimed).
* The table is fixed per development and registry; a table at the level `r` carries bodies that
  open invariants of rank below `r` only, and the bodies hold no handle of rank `r` or more (in
  particular not the master invariant): they call the table instead. The table of saved
  predicates makes the specifications run-time data, still of rank below `r`.
* A key is a closure *value*: two creations of the same code at the same entry register the same
  key, harmlessly (the body stored for a key depends on the key only). Inside a program only the
  evaluation of a closure expression is a creation; a closure written as a value is registered
  when the table is linked (`fn_link_alloc_of`), not later.
* The client rules do not determine the table from the expression: its parameters are given
  explicitly (`pwp_fn_create (r := r) (γ := γ) (Pre := …) (Post := …)`).
* Safety only: `pwp` is partial; `spin` and `knot` diverge. -/

noncomputable section

namespace NoStepIndex
namespace Closures
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The setting -/

/-- The base algebra: the heap, and a registry of values for the tokens of functions. -/
abbrev FBase : Type := HeapCam Loc (Option Val) × RegCam Val

/-- The propositions: the tower at the rank type `I` over the heap and the registry, with the
application labels `U`. -/
abbrev FProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I FBase U

variable {I : Type} [Rank I] {U : Type → Type}

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → FProp I U)

/-- An interface of the programs of this file. -/
abbrev FIface (I : Type) [Rank I] (U : Type → Type) : Type :=
  Iface (FProp I U) (IName I) Exp Val

/-- The token of the function `fv` at the entry `x` of the table, in the registry `γ`: the pair
`(fv, x)` is registered. Persistent, of rank zero. -/
abbrev fnTok (γ : Nat) (fv x : Val) : FProp I U := tok γ hl_val((&fv, &x))

/-- The tokens of functions fit at every rank. -/
example (γ : Nat) (fv x : Val) : HasRank (fnTok (I := I) (U := U) γ fv x) Rank.zero :=
  inferInstance

/-- The registry key of a one-shot entry: the function `fv` at the entry `x`, with the ticket
name `t`, under `injl`, so that it is never the key `(fv, x)` of a persistent entry. -/
abbrev onceKey (fv x t : Val) : Val := hl_val(injl(((&fv, &x), &t)))

/-- The token of the one-shot entry of the function `fv` at the entry `x` with the ticket name
`t`, in the registry `γ`: the key `onceKey fv x t` is registered. Persistent, of rank zero. -/
abbrev fnTokOnce (γ : Nat) (fv x t : Val) : FProp I U := tok γ (onceKey fv x t)

/-- The ticket of the one-shot entry of the function `fv` at the entry `x` with the ticket name
`t`, in the registry `γ` (`TicketG`): exclusive, of rank zero. A call of the entry consumes it. -/
abbrev fnTkt (γ : Nat) (fv x t : Val) : FProp I U := tkt γ (onceKey fv x t)

/-- The token and the ticket of a one-shot entry fit at every rank. -/
example (γ : Nat) (fv x t : Val) :
    HasRank (iprop(fnTokOnce γ fv x t ∗ fnTkt γ fv x t) : FProp I U) Rank.zero :=
  inferInstance

/-- **A ticket is used once**: two tickets of the same one-shot entry are contradictory. -/
theorem fnTkt_exclusive {γ : Nat} {fv x t : Val} :
    iprop(fnTkt γ fv x t ∗ fnTkt γ fv x t) ⊢ (False : FProp I U) :=
  TicketG.tkt_exclusive

/-- A one-shot key is not a pair. -/
theorem onceKey_ne_pair {fv x t a b : Val} : onceKey fv x t ≠ hl_val((&a, &b)) := by simp

/-- One-shot keys are equal only for equal functions, entries and ticket names. -/
theorem onceKey_inj {fv x t fv' x' t' : Val} (h : onceKey fv x t = onceKey fv' x' t') :
    fv = fv' ∧ x = x' ∧ t = t' := by
  simp only [Val.injL.injEq, Val.pair.injEq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The ticket name of a one-shot key whose ticket name is a natural number (`0` for every
other value). -/
def onceIndex : Val → Nat
  | .injL (.pair _ (.lit (.int n))) => n.toNat
  | _ => 0

/-- **Fresh one-shot keys.** For every function `fv` and entry `x`, every list of keys misses a
one-shot key of `fv` at `x`: a ticket name `#n` with `n` outside the ticket names of the list. -/
theorem exists_onceKey_not_mem (fv x : Val) (hs : List Val) :
    ∃ k, k ∉ hs ∧ ∃ t, k = onceKey fv x t := by
  obtain ⟨n, hn, -⟩ := exists_not_mem (hs.map onceIndex)
  refine ⟨onceKey fv x (Val.lit (.int (n : Int))), fun hm => hn ?_, _, rfl⟩
  exact List.mem_map.2 ⟨_, hm, by simp [onceIndex]⟩

/-! ## The call specification -/

section Spec

variable (r : I) (γ : Nat) (Pre : Val → Val → FProp I U) (Post : Val → Val → Val → FProp I U)

/-- The creation of a closure: the expression `rec f y := body`, at any mask, registers the
closure value `fv = rec f y := body` at an entry `x` of the table. The client gives the body's
weakest precondition, persistently, at every argument `a`, at the reduct of `fv a`, at the mask
`cut r`, from the token of `fv` itself and the precondition `Pre x a`; the call returns `fv` with
its token. -/
def fnCreate : CallSpec (FProp I U) (IName I) Exp Val where
  spec W _ e Q := iprop(∃ (f y : Binder) (body : Exp) (x : Val), ⌜e = Exp.rec_ f y body⌝ ∗
    □ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
      W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
    (fnTok γ (Val.rec_ f y body) x -∗ Q (Val.rec_ f y body)))
  mono := by
    intro W W' h _ e Q
    exact exists_mono fun f => exists_mono fun y => exists_mono fun body => exists_mono fun x =>
      sep_mono_right (sep_mono_left (intuitionistically_mono (forall_mono fun a =>
        wand_mono_right (wand_mono_right (h _)))))
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%f, %y, %body, %x, %he, #HW, HQ⟩, HQQ⟩
    iexists f, y, body, x
    isplitr
    · ipureintro; exact he
    isplitr [HQ HQQ]
    · iexact HW
    · iintro Htok
      iapply HQQ
      iapply HQ $$ Htok
  not_value := by
    intro W E e Q
    iintro ⟨%f, %y, %body, %x, %he, -⟩
    ipureintro; rw [he]; rfl
  mask_mono := fun _ _ _ _ _ _ => .rfl

/-- The call of a registered function, for the registry key `k = (fv, x)`: the application
`fv a`, at a mask that contains `cut r`, from the precondition `Pre x a`, returning a value `v`
with `Post x a v`. First order: it takes no callback. -/
def fnCall (k : Val) : CallSpec (FProp I U) (IName I) Exp Val where
  spec _ E e Q := iprop(∃ fv x a : Val,
    ⌜k = hl_val((&fv, &x)) ∧ e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
    Pre x a ∗ ∀ v, Post x a v -∗ Q v)
  mono := fun _ _ _ _ _ _ => .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%fv, %x, %a, %h, HP, HQ⟩, HQQ⟩
    iexists fv, x, a
    isplitr
    · ipureintro; exact h
    isplitl [HP]
    · iexact HP
    · iintro %v HPost
      iapply HQQ
      iapply HQ $$ HPost
  not_value := by
    intro W E e Q
    iintro ⟨%fv, %x, %a, %h, -⟩
    ipureintro; rw [h.2.1]; rfl
  mask_mono := by
    intro W E E' e Q hE
    exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_left (pure_mono fun h => ⟨h.1, h.2.1, h.2.2.trans hE⟩)

/-- The creation of a closure at a one-shot entry: the expression `rec f y := body`, at any
mask, registers the closure value `fv = rec f y := body` at an entry `x` of the table, once, with
a fresh ticket name `t`. The client gives the body's weakest precondition at every argument `a`
(at the reduct of `fv a`, at the mask `cut r`, from `Pre x a`), *not* persistently: it may own
resources, and it is run at most once. The call returns `fv` with the token and the ticket of
the new entry. -/
def fnCreateOnce : CallSpec (FProp I U) (IName I) Exp Val where
  spec W _ e Q := iprop(∃ (f y : Binder) (body : Exp) (x : Val), ⌜e = Exp.rec_ f y body⌝ ∗
    (∀ a, Pre x a -∗ W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
    (∀ t, fnTokOnce γ (Val.rec_ f y body) x t -∗ fnTkt γ (Val.rec_ f y body) x t -∗
      Q (Val.rec_ f y body)))
  mono := by
    intro W W' h _ e Q
    exact exists_mono fun f => exists_mono fun y => exists_mono fun body => exists_mono fun x =>
      sep_mono_right (sep_mono_left (forall_mono fun a => wand_mono_right (h _)))
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%f, %y, %body, %x, %he, HW, HQ⟩, HQQ⟩
    iexists f, y, body, x
    isplitr
    · ipureintro; exact he
    isplitl [HW]
    · iexact HW
    · iintro %t Htok Htkt
      iapply HQQ
      iapply HQ $$ %t Htok Htkt
  not_value := by
    intro W E e Q
    iintro ⟨%f, %y, %body, %x, %he, -⟩
    ipureintro; rw [he]; rfl
  mask_mono := fun _ _ _ _ _ _ => .rfl

/-- The call of a one-shot entry: the application `fv a`, at a mask that contains `cut r`, from
the token and the ticket of the entry `x` of `fv` with the ticket name `t` and the precondition
`Pre x a`, returning a value `v` with `Post x a v`. First order. The ticket is consumed. -/
def fnCallOnce : CallSpec (FProp I U) (IName I) Exp Val where
  spec _ E e Q := iprop(∃ fv x t a : Val, ⌜e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
    fnTokOnce γ fv x t ∗ fnTkt γ fv x t ∗ Pre x a ∗ ∀ v, Post x a v -∗ Q v)
  mono := fun _ _ _ _ _ _ => .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%fv, %x, %t, %a, %h, Htok, Htkt, HP, HQ⟩, HQQ⟩
    iexists fv, x, t, a
    isplitr
    · ipureintro; exact h
    isplitl [Htok]
    · iexact Htok
    isplitl [Htkt]
    · iexact Htkt
    isplitl [HP]
    · iexact HP
    · iintro %v HPost
      iapply HQQ
      iapply HQ $$ HPost
  not_value := by
    intro W E e Q
    iintro ⟨%fv, %x, %t, %a, %h, -⟩
    ipureintro; rw [h.1]; rfl
  mask_mono := by
    intro W E E' e Q hE
    exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_left (pure_mono fun h => ⟨h.1, h.2.trans hE⟩)

/-- **The call specification of the table** `(Pre, Post)` with the registry `γ`, for clients over
the cut at `r`: for persistent entries, creation (`fnCreate`) and the calls of the registered
functions, a family over the tokens (`CallSpec.family`, `fnCall`); for one-shot entries, creation
(`fnCreateOnce`) and the call (`fnCallOnce`). No run-time handle occurs in it: it is static. -/
def fnCalls : CallSpec (FProp I U) (IName I) Exp Val :=
  fnCreate r γ Pre Post ∪ CallSpec.family (fun k => tok γ k) (fnCall r Pre Post) ∪
    (fnCreateOnce r γ Pre Post ∪ fnCallOnce r γ Pre Post)

/-- The interface of the table. -/
abbrev fnIface : FIface I U := (fnCalls r γ Pre Post).iface

variable {r γ Pre Post}

/-- The call specification of creation, unfolded. -/
theorem fnCreate_spec {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCreate r γ Pre Post).spec W E e Q = iprop(∃ (f y : Binder) (body : Exp) (x : Val),
      ⌜e = Exp.rec_ f y body⌝ ∗
      □ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
        W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
      (fnTok γ (Val.rec_ f y body) x -∗ Q (Val.rec_ f y body))) :=
  rfl

/-- The call specification of a call, unfolded. -/
theorem fnCall_spec {k : Val} {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCall r Pre Post k).spec W E e Q = iprop(∃ fv x a : Val,
      ⌜k = hl_val((&fv, &x)) ∧ e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
      Pre x a ∗ ∀ v, Post x a v -∗ Q v) :=
  rfl

/-- The call specification of a one-shot creation, unfolded. -/
theorem fnCreateOnce_spec {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCreateOnce r γ Pre Post).spec W E e Q = iprop(∃ (f y : Binder) (body : Exp) (x : Val),
      ⌜e = Exp.rec_ f y body⌝ ∗
      (∀ a, Pre x a -∗ W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
      (∀ t, fnTokOnce γ (Val.rec_ f y body) x t -∗ fnTkt γ (Val.rec_ f y body) x t -∗
        Q (Val.rec_ f y body))) :=
  rfl

/-- The call specification of a one-shot call, unfolded. -/
theorem fnCallOnce_spec {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCallOnce r γ Pre Post).spec W E e Q = iprop(∃ fv x t a : Val,
      ⌜e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
      fnTokOnce γ fv x t ∗ fnTkt γ fv x t ∗ Pre x a ∗ ∀ v, Post x a v -∗ Q v) :=
  rfl

/-- The call specification of the table, unfolded. -/
theorem fnCalls_spec {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCalls r γ Pre Post).spec W E e Q = iprop(((fnCreate r γ Pre Post).spec W E e Q ∨
      ∃ k, tok γ k ∗ (fnCall r Pre Post k).spec W E e Q) ∨
      ((fnCreateOnce r γ Pre Post).spec W E e Q ∨ (fnCallOnce r γ Pre Post).spec W E e Q)) :=
  rfl

/-- The calls of the table are first order: a family of first-order specifications. -/
instance fnCall_firstOrder (k : Val) : (fnCall r Pre Post k).FirstOrder :=
  ⟨fun _ _ _ _ _ => .rfl⟩

/-- The one-shot call is first order. -/
instance fnCallOnce_firstOrder : (fnCallOnce r γ Pre Post).FirstOrder :=
  ⟨fun _ _ _ _ _ => .rfl⟩

end Spec

/-! ## Fitting -/

section Fits

/-- The table `(Pre, Post)` fits at the rank `r`: every precondition and every postcondition
does. -/
class TableFits (r : I) (Pre : Val → Val → FProp I U) (Post : Val → Val → Val → FProp I U) :
    Prop where
  /-- The preconditions fit at `r`. -/
  fits_pre : ∀ x a, Fits r (Pre x a)
  /-- The postconditions fit at `r`. -/
  fits_post : ∀ x a v, Fits r (Post x a v)

variable {r b : I} {γ : Nat} {Pre : Val → Val → FProp I U} {Post : Val → Val → Val → FProp I U}

/-- A table that fits at `r` fits at every rank above `r`. -/
theorem TableFits.mono [h : TableFits r Pre Post] (hrb : r ≤ b) : TableFits b Pre Post :=
  ⟨fun x a => (h.fits_pre x a).mono hrb, fun x a v => (h.fits_post x a v).mono hrb⟩

/-- Creation preserves fitting at every rank `b` from `r` on: the body's weakest precondition is
at the mask `cut r`, below `b`, with a postcondition of the table. -/
theorem fnCreate_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) :
    (fnCreate r γ Pre Post).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCreate_spec]
  exact Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun x =>
    (fits_pure _ _).sep ((Fits.intuitionistically (Fits.forall fun a =>
      (fits_tok _ _ _).wand (((h.fits_pre x a).mono hrb).wand
        (hX _ ⟨cut_mono hrb, fun v => (h.fits_post x a v).mono hrb⟩)))).sep
      ((fits_tok _ _ _).wand (hQ _)))

/-- A call preserves fitting at every rank `b` from `r` on. -/
theorem fnCall_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) (k : Val) :
    (fnCall r Pre Post k).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCall_spec]
  exact Fits.exists fun _ => Fits.exists fun x => Fits.exists fun a => (fits_pure _ _).sep
    (((h.fits_pre x a).mono hrb).sep (Fits.forall fun v =>
      ((h.fits_post x a v).mono hrb).wand (hQ v)))

/-- A one-shot creation preserves fitting at every rank `b` from `r` on: the body's weakest
precondition is at the mask `cut r`, with a postcondition of the table; the token and the ticket
have rank zero. -/
theorem fnCreateOnce_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) :
    (fnCreateOnce r γ Pre Post).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCreateOnce_spec]
  exact Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun x =>
    (fits_pure _ _).sep ((Fits.forall fun a => ((h.fits_pre x a).mono hrb).wand
        (hX _ ⟨cut_mono hrb, fun v => (h.fits_post x a v).mono hrb⟩)).sep
      (Fits.forall fun _ => (fits_tok _ _ _).wand ((fits_tkt _ _ _).wand (hQ _))))

/-- A one-shot call preserves fitting at every rank `b` from `r` on. -/
theorem fnCallOnce_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) :
    (fnCallOnce r γ Pre Post).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCallOnce_spec]
  exact Fits.exists fun _ => Fits.exists fun x => Fits.exists fun _ => Fits.exists fun a =>
    (fits_pure _ _).sep ((fits_tok _ _ _).sep ((fits_tkt _ _ _).sep
      (((h.fits_pre x a).mono hrb).sep (Fits.forall fun v =>
        ((h.fits_post x a v).mono hrb).wand (hQ v)))))

/-- The call specification of a table that fits at `r` preserves fitting at every rank `b` from
`r` on (the tokens have rank zero, `CallSpec.FitsAt.family_of_hasRank`). -/
theorem fnCalls_fitsAt_of_le [TableFits r Pre Post] (hrb : r ≤ b) :
    (fnCalls r γ Pre Post).FitsAt b := by
  haveI := fnCreate_fitsAt_of_le (γ := γ) (Pre := Pre) (Post := Post) hrb
  haveI := fnCall_fitsAt_of_le (Pre := Pre) (Post := Post) hrb
  haveI := fnCreateOnce_fitsAt_of_le (γ := γ) (Pre := Pre) (Post := Post) hrb
  haveI := fnCallOnce_fitsAt_of_le (γ := γ) (Pre := Pre) (Post := Post) hrb
  unfold fnCalls
  infer_instance

/-- The call specification of a table that fits at `r` preserves fitting at `r`; so does its
interface, and every union of such interfaces, by instance search. -/
instance fnCalls_fitsAt [TableFits r Pre Post] : (fnCalls r γ Pre Post).FitsAt r :=
  fnCalls_fitsAt_of_le Rank.le_rfl

/-- The interface of a table that fits at `r` preserves fitting at `r`. -/
example [TableFits r Pre Post] : (fnIface r γ Pre Post).FitsAt r := inferInstance

end Fits

/-! ## The rules for clients -/

section Client

variable {r : I} {γ : Nat} {Pre : Val → Val → FProp I U} {Post : Val → Val → Val → FProp I U}
  {S : NSet (IName I)} {d : Label I FBase U → FProp I U} {J : FIface I U}
  [Iface.Sub (fnIface r γ Pre Post) J] {X : Cfg I U → FProp I U} {E : NSet (IName I)}
  {Φ : Val → FProp I U}

/-- **Creation**, at any coinduction hypothesis: against an ambient interface that contains the
interface of the table, at any mask, the closure expression `rec f y := body` registers its value
`fv` at the entry `x`, given the body's weakest precondition at every argument `a` (at the reduct
of `fv a`, at the mask `cut r`, from the token of `fv` and `Pre x a`), persistently; the body's
configuration may be in the coinduction hypothesis `X`. The value comes back with its token. -/
theorem pwp_fn_create_hyp {f y : Binder} {body : Exp} {x : Val} :
    iprop(□ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
        (X (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a) ∨
          pwp S d J X (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a))) ∗
      (fnTok γ (Val.rec_ f y body) x -∗ Φ (Val.rec_ f y body))) ⊢
      pwp S d J X E (Exp.rec_ f y body) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := fnCalls r γ Pre Post))
  rw [fnCalls_spec, fnCreate_spec]
  iintro ⟨#Hbody, HΦ⟩
  ileft
  ileft
  iexists f, y, body, x
  isplitr
  · ipureintro; rfl
  isplitr [HΦ]
  · iexact Hbody
  · iexact HΦ

/-- **Creation**: against an ambient interface that contains the interface of the table, at any
mask and any coinduction hypothesis, the closure expression `rec f y := body` registers its value
`fv` at the entry `x`, given the body's weakest precondition at every argument `a` (at the reduct
of `fv a`, at the mask `cut r`, from the token of `fv` and `Pre x a`), persistently. The value
comes back with its token. A recursive call of `fv` in the body is a call of the table, through
the token. -/
theorem pwp_fn_create {f y : Binder} {body : Exp} {x : Val} :
    iprop(□ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
        pwp S d J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a)) ∗
      (fnTok γ (Val.rec_ f y body) x -∗ Φ (Val.rec_ f y body))) ⊢
      pwp S d J X E (Exp.rec_ f y body) Φ := by
  refine Entails.trans ?_ (pwp_fn_create_hyp (r := r) (γ := γ) (Pre := Pre) (Post := Post) (x := x))
  iintro ⟨#Hbody, HΦ⟩
  isplitr [HΦ]
  · iintro !> %a Htok HP
    iright
    iapply pwp_of_bot
    iapply Hbody $$ Htok HP
  · iexact HΦ

/-- **The call** of a registered function: against an ambient interface that contains the
interface of the table, at a mask that contains `cut r` and any coinduction hypothesis, the
application `fv a`, from the token of `fv` at the entry `x` and the precondition `Pre x a`,
returns a value `v` with `Post x a v`. -/
theorem pwp_fn_call {fv x a : Val} (hE : NSet.Subset (cut r) E) :
    iprop(fnTok γ fv x ∗ Pre x a ∗ (∀ v, Post x a v -∗ Φ v)) ⊢
      pwp S d J X E hl(v(&fv) v(&a)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := fnCalls r γ Pre Post))
  simp only [fnCalls_spec, fnCall_spec]
  iintro ⟨#Htok, HP, HΦ⟩
  ileft
  iright
  iexists hl_val((&fv, &x))
  isplitr
  · iexact Htok
  iexists fv, x, a
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hE⟩
  isplitl [HP]
  · iexact HP
  · iexact HΦ

/-- **Creation of a one-shot entry**, at any coinduction hypothesis: against an ambient interface
that contains the interface of the table, at any mask, the closure expression `rec f y := body`
registers its value `fv` at the entry `x`, once, given the body's weakest precondition at every
argument `a` (at the reduct of `fv a`, at the mask `cut r`, from `Pre x a`), which may own
resources; the body's configuration may be in the coinduction hypothesis `X`. The value comes
back with the token and the ticket of the new entry, at some ticket name `t`. -/
theorem pwp_fn_create_once_hyp {f y : Binder} {body : Exp} {x : Val} :
    iprop((∀ a, Pre x a -∗
        (X (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a) ∨
          pwp S d J X (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a))) ∗
      (∀ t, fnTokOnce γ (Val.rec_ f y body) x t -∗ fnTkt γ (Val.rec_ f y body) x t -∗
        Φ (Val.rec_ f y body))) ⊢
      pwp S d J X E (Exp.rec_ f y body) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := fnCalls r γ Pre Post))
  rw [fnCalls_spec, fnCreateOnce_spec]
  iintro ⟨Hbody, HΦ⟩
  iright
  ileft
  iexists f, y, body, x
  isplitr
  · ipureintro; rfl
  isplitl [Hbody]
  · iexact Hbody
  · iexact HΦ

/-- **Creation of a one-shot entry**: against an ambient interface that contains the interface of
the table, at any mask and any coinduction hypothesis, the closure expression `rec f y := body`
registers its value `fv` at the entry `x`, once, given the body's weakest precondition at every
argument `a` (at the reduct of `fv a`, at the mask `cut r`, from `Pre x a`). The body is not
asked to be persistent: it may own any resource, which it uses when it runs, at most once. The
value comes back with the token and the ticket of the new entry, at some ticket name `t`. -/
theorem pwp_fn_create_once {f y : Binder} {body : Exp} {x : Val} :
    iprop((∀ a, Pre x a -∗
        pwp S d J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a)) ∗
      (∀ t, fnTokOnce γ (Val.rec_ f y body) x t -∗ fnTkt γ (Val.rec_ f y body) x t -∗
        Φ (Val.rec_ f y body))) ⊢
      pwp S d J X E (Exp.rec_ f y body) Φ := by
  refine Entails.trans ?_
    (pwp_fn_create_once_hyp (r := r) (γ := γ) (Pre := Pre) (Post := Post) (x := x))
  iintro ⟨Hbody, HΦ⟩
  isplitl [Hbody]
  · iintro %a HP
    iright
    iapply pwp_of_bot
    iapply Hbody $$ HP
  · iexact HΦ

/-- **The call of a one-shot entry**: against an ambient interface that contains the interface of
the table, at a mask that contains `cut r` and any coinduction hypothesis, the application
`fv a`, from the token and the ticket of the entry `x` of `fv` with the ticket name `t` and the
precondition `Pre x a`, returns a value `v` with `Post x a v`. The ticket is consumed: the entry
is not called again (`fnTkt_exclusive`). -/
theorem pwp_fn_call_once {fv x t a : Val} (hE : NSet.Subset (cut r) E) :
    iprop(fnTokOnce γ fv x t ∗ fnTkt γ fv x t ∗ Pre x a ∗ (∀ v, Post x a v -∗ Φ v)) ⊢
      pwp S d J X E hl(v(&fv) v(&a)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := fnCalls r γ Pre Post))
  simp only [fnCalls_spec, fnCallOnce_spec]
  iintro ⟨#Htok, Htkt, HP, HΦ⟩
  iright
  iright
  iexists fv, x, t, a
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  isplitr
  · iexact Htok
  isplitl [Htkt]
  · iexact Htkt
  isplitl [HP]
  · iexact HP
  · iexact HΦ

end Client

/-! ## The master invariant -/

section Master

variable [InvGS I FBase U] (r : I) (γ : Nat) (Pre : Val → Val → FProp I U)
  (Post : Val → Val → Val → FProp I U) (J : FIface I U)

/-- The body of the registry key `k` against the ambient interface `J`: `k` is a closure
`fv = rec f y := body` with an entry `x`, and the body's judgment at the level `r`, at every
argument `a`, at the reduct of `fv a`, from the token of `k` and `Pre x a`, persistently. -/
def fnBody (k : Val) : FProp I U :=
  iprop(∃ (f y : Binder) (body : Exp) (x : Val), ⌜k = hl_val((&(Val.rec_ f y body), &x))⌝ ∗
    □ (∀ a, tok γ k -∗ Pre x a -∗
      pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a)))

variable {r γ Pre Post J}

/-- The body of a registry key, unfolded. -/
theorem fnBody_eq {k : Val} :
    fnBody r γ Pre Post J k = iprop(∃ (f y : Binder) (body : Exp) (x : Val),
      ⌜k = hl_val((&(Val.rec_ f y body), &x))⌝ ∗
      □ (∀ a, tok γ k -∗ Pre x a -∗
        pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a))) :=
  rfl

/-- The body of a registry key is persistent. -/
instance fnBody_persistent (k : Val) : Persistent (fnBody r γ Pre Post J k) := by
  rw [fnBody_eq]; infer_instance

/-- **The stored judgment fits.** The body of a registry key fits at the level `r`, for an
ambient interface that preserves fitting at `r` and a table that fits at `r`: the judgment
`pwpAt r J ⊥ (cut r) …` fits at `r` (`fits_pwpAt`), the token has rank zero. -/
theorem fits_fnBody [J.FitsAt r] [h : TableFits r Pre Post] (k : Val) :
    Fits r (fnBody r γ Pre Post J k) := by
  rw [fnBody_eq]
  exact Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun x =>
    (fits_pure _ _).sep (Fits.intuitionistically (Fits.forall fun a =>
      (fits_tok _ _ _).wand ((h.fits_pre x a).wand
        (fits_pwpAt (fun σ => fits_heapInterp r (heapOf σ)) (fun _ => fits_true r)
          (NSet.Subset.refl _) (fun v => h.fits_post x a v)))))

/-- The rank of the body of a registry key is `r`. -/
instance hasRank_fnBody [J.FitsAt r] [TableFits r Pre Post] (k : Val) :
    HasRank (fnBody r γ Pre Post J k) r :=
  ⟨fits_fnBody k⟩

/-- The body of the key of a function value `fv = rec f y := body` at the entry `x`, from the
judgment of its body at every argument, persistently: what registers a function that is written
as a value in the program text (`fn_link_alloc_of`). -/
theorem fnBody_intro {fv : Val} {f y : Binder} {body : Exp} {x : Val}
    (hfv : fv = Val.rec_ f y body) :
    iprop(□ ∀ a, fnTok γ fv x -∗ Pre x a -∗
        pwpAt r J ⊥ (cut r) ((body.subst f fv).subst y a) (Post x a)) ⊢
      fnBody r γ Pre Post J hl_val((&fv, &x)) := by
  subst hfv
  rw [fnBody_eq]
  iintro #H
  iexists f, y, body, x
  isplitr
  · ipureintro; rfl
  · iintro !> %a Htok HP
    iapply H $$ Htok HP

variable (r γ Pre Post J) in
/-- The body of a one-shot registry key `k` against the ambient interface `J`: `k` is the key
`onceKey fv x t` of a closure `fv = rec f y := body`, and either the body's judgment at the level
`r`, at every argument `a`, at the reduct of `fv a`, from `Pre x a` (the entry is armed: the
judgment may own resources), or the ticket of `k` (the entry has been called). -/
def fnBodyOnce (k : Val) : FProp I U :=
  iprop(∃ (f y : Binder) (body : Exp) (x t : Val), ⌜k = onceKey (Val.rec_ f y body) x t⌝ ∗
    ((∀ a, Pre x a -∗
        pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a)) ∨
      tkt γ k))

/-- The body of a one-shot registry key, unfolded. -/
theorem fnBodyOnce_eq {k : Val} :
    fnBodyOnce r γ Pre Post J k = iprop(∃ (f y : Binder) (body : Exp) (x t : Val),
      ⌜k = onceKey (Val.rec_ f y body) x t⌝ ∗
      ((∀ a, Pre x a -∗
          pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a)) ∨
        tkt γ k)) :=
  rfl

/-- **The stored one-shot judgment fits** at the level `r`, whatever resources it owns: the
judgment `pwpAt r J ⊥ (cut r) …` fits at `r` (`fits_pwpAt`), the ticket has rank zero. -/
theorem fits_fnBodyOnce [J.FitsAt r] [h : TableFits r Pre Post] (k : Val) :
    Fits r (fnBodyOnce r γ Pre Post J k) := by
  rw [fnBodyOnce_eq]
  exact Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun x =>
    Fits.exists fun _ => (fits_pure _ _).sep (Fits.or (Fits.forall fun a =>
      (h.fits_pre x a).wand (fits_pwpAt (fun σ => fits_heapInterp r (heapOf σ))
        (fun _ => fits_true r) (NSet.Subset.refl _) (fun v => h.fits_post x a v)))
      (fits_tkt _ _ _))

/-- The body of the one-shot key of a function value `fv = rec f y := body` at the entry `x` with
the ticket name `t`, from the judgment of its body at every argument (not persistently): what
registers a one-shot function that is written as a value in the program text
(`fn_link_alloc_once_of`). -/
theorem fnBodyOnce_intro {fv : Val} {f y : Binder} {body : Exp} {x t : Val}
    (hfv : fv = Val.rec_ f y body) :
    iprop(∀ a, Pre x a -∗ pwpAt r J ⊥ (cut r) ((body.subst f fv).subst y a) (Post x a)) ⊢
      fnBodyOnce r γ Pre Post J (onceKey fv x t) := by
  subst hfv
  rw [fnBodyOnce_eq]
  iintro H
  iexists f, y, body, x, t
  isplitr
  · ipureintro; rfl
  · ileft
    iexact H

/-- The rank of the body of a one-shot registry key is `r`. -/
instance hasRank_fnBodyOnce [J.FitsAt r] [TableFits r Pre Post] (k : Val) :
    HasRank (fnBodyOnce r γ Pre Post J k) r :=
  ⟨fits_fnBodyOnce k⟩

variable (r γ Pre Post J) in
/-- The slot of a registry key in the master invariant: the body of a persistent key
(`fnBody`) or of a one-shot key (`fnBodyOnce`). The two kinds of keys are disjoint (pairs and
`injl`, `onceKey_ne_pair`), so a slot is one or the other. -/
abbrev fnSlot (k : Val) : FProp I U :=
  iprop(fnBody r γ Pre Post J k ∨ fnBodyOnce r γ Pre Post J k)

/-- The slot of a registry key fits at the level `r`. -/
theorem fits_fnSlot [J.FitsAt r] [TableFits r Pre Post] (k : Val) :
    Fits r (fnSlot r γ Pre Post J k) :=
  (fits_fnBody k).or (fits_fnBodyOnce k)

/-- The rank of the slot of a registry key is `r`. -/
instance hasRank_fnSlot [J.FitsAt r] [TableFits r Pre Post] (k : Val) :
    HasRank (fnSlot r γ Pre Post J k) r :=
  ⟨fits_fnSlot k⟩

/-- **The master invariant** of the table, against the ambient interface `J`: the invariant
family (`invFam`) of the slots of all the registered keys, persistent and one-shot, in the
namespace `M`, at the rank `r`. Persistent, of rank `Rank.succ r`. -/
def fnFam (r : I) (M : Name → Prop) (γ : Nat) (Pre : Val → Val → FProp I U)
    (Post : Val → Val → Val → FProp I U) (J : FIface I U) [J.FitsAt r] [TableFits r Pre Post] :
    FProp I U :=
  invFam M γ (fnSlot r γ Pre Post J)

variable {M : Name → Prop}

/-- The master invariant, unfolded. -/
theorem fnFam_eq [J.FitsAt r] [TableFits r Pre Post] :
    fnFam r M γ Pre Post J = invFam M γ (fnSlot r γ Pre Post J) :=
  rfl

/-- The master invariant is persistent. -/
instance fnFam_persistent [J.FitsAt r] [TableFits r Pre Post] :
    Persistent (fnFam r M γ Pre Post J) := by
  rw [fnFam_eq]; infer_instance

/-- The master invariant has the rank `Rank.succ r`. -/
instance hasRank_fnFam [J.FitsAt r] [TableFits r Pre Post] :
    HasRank (fnFam r M γ Pre Post J) (Rank.succ r) := by
  rw [fnFam_eq]; infer_instance

end Master

/-! ## The implementation -/

section Impl

variable [InvGS I FBase U] {r : I} {γ : Nat} {Pre : Val → Val → FProp I U}
  {Post : Val → Val → Val → FProp I U} {M : Name → Prop} {J J' : FIface I U}

/-- **The β-step of a call, into the linked family**: the step of `fv a`, for the closure
`fv = rec f y := body`, is taken for real (`pwp_pure_step_coind`), and the body's judgment for the
reduct, at the level `r`, raised to the mask of the call (`gwp_mask_mono`) and with the
postcondition of the call (`pwp_wand`), is handed to the linked family (`linked_intro`). The
calls of persistent and of one-shot entries end with it (`fnCall_implements`,
`fnCallOnce_implements`). -/
theorem fn_beta_linked {T E : NSet (IName I)} {R : FProp I U} {f y : Binder} {body : Exp}
    {a : Val} {Ψ Q : Val → FProp I U} (hrE : NSet.Subset (cut r) E) (hE : NSet.Subset T E) :
    iprop(R ∗ pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) Ψ ∗
        (∀ v, Ψ v -∗ Q v)) ⊢
      pwp (NSet.union (cut r) T) (dec InvGS.interp) J' (linked (cut r) (dec InvGS.interp) J T R) E
        hl(v(&(Val.rec_ f y body)) v(&a)) Q := by
  iintro ⟨HR, Hwp, HQ⟩
  iapply pwp_pure_step_coind (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
  iapply linked_intro hE
  isplitl [HR]
  · iexact HR
  · iapply gwp_mask_mono hrE
    iapply pwp_wand
    isplitl [Hwp]
    · iexact Hwp
    · iexact HQ

/-- **The call of one registered key**, implemented by its token and what the master invariant
gives for it, with any names: the body of a persistent key, which is applied to the token and
the precondition, followed by the β-step (`fn_beta_linked`); or the fact that the key is a
one-shot key, which the call of a persistent entry, at a pair, never is (`onceKey_ne_pair`). -/
theorem fnCall_implements {T₀ : NSet (IName I)} (k : Val) :
    (fnCall r Pre Post k).Implements (cut r) (dec InvGS.interp) J T₀
      iprop(tok γ k ∗ (fnBody r γ Pre Post J k ∨ ⌜∃ fv x t, k = onceKey fv x t⌝)) J' := by
  intro T R hR hT hRR E e Q hE
  have hRk : R ⊢ iprop(R ∗ (tok γ k ∗
      (fnBody r γ Pre Post J k ∨ ⌜∃ fv x t, k = onceKey fv x t⌝))) :=
    persistent_entails_left hRR
  rw [fnCall_spec]
  refine (sep_mono_left hRk).trans ?_
  rw [fnBody_eq]
  iintro ⟨⟨#HR, #Htok, (⟨%f, %y, %body, %x', %hk, #Hwp⟩ | %hk)⟩, ⟨%fv, %x, %a, %h, HP, HQ⟩⟩
  · obtain ⟨rfl, rfl, hrE⟩ := h
    obtain ⟨rfl, rfl⟩ := Val.pair.inj hk
    iapply fn_beta_linked hrE hE
    isplitl []
    · iexact HR
    isplitl [HP]
    · iapply Hwp $$ Htok HP
    · iexact HQ
  · obtain ⟨fv', x', t', rfl⟩ := hk
    exact (onceKey_ne_pair h.1).elim

/-- **Creation, implemented** by the master invariant: the step of `rec f y := body` to its
value is taken for real, and the body handed over by the client, at the level `r`, is registered
in the master invariant (`invFam_register`), which gives the token returned to the client. -/
theorem fnCreate_implements [J.FitsAt r] [TableFits r Pre Post] :
    (fnCreate r γ Pre Post).ImplementsAt r J M (fnFam r M γ Pre Post J) J' := by
  intro T R hR hT hRR E e Q hE
  have hNS : NSet.Subset (nspace r M) (NSet.union (cut r) T) :=
    hT.trans (NSet.subset_union_right _ _)
  have hNE : NSet.Subset (nspace r M) E := hT.trans hE
  have hRF : R ⊢ iprop(R ∗ fnFam r M γ Pre Post J) := persistent_entails_left hRR
  rw [fnCreate_spec]
  refine (sep_mono_left hRF).trans ?_
  rw [fnFam_eq]
  iintro ⟨⟨-, #Hfam⟩, ⟨%f, %y, %body, %x, %he, #Hbody, HQ⟩⟩
  subst he
  hl_pure_step
  imod invFam_register (D := InvGS.interp) hNS hNE hl_val((&(Val.rec_ f y body), &x))
    $$ [Hfam Hbody] with #Htok
  · isplitr
    · iexact Hfam
    · ileft
      rw [fnBody_eq]
      iexists f, y, body, x
      isplitr
      · ipureintro; rfl
      · iexact Hbody
  iapply gwp_value
  iapply HQ $$ Htok

/-- **Creation of a one-shot entry, implemented** by the master invariant: the step of
`rec f y := body` to its value is taken for real, and the body handed over by the client, at the
level `r`, is registered in the master invariant at a fresh one-shot key `onceKey fv x t`
(`invFam_register_fresh`, `exists_onceKey_not_mem`), which gives the token and the ticket
returned to the client. -/
theorem fnCreateOnce_implements [J.FitsAt r] [TableFits r Pre Post] :
    (fnCreateOnce r γ Pre Post).ImplementsAt r J M (fnFam r M γ Pre Post J) J' := by
  intro T R hR hT hRR E e Q hE
  have hNS : NSet.Subset (nspace r M) (NSet.union (cut r) T) :=
    hT.trans (NSet.subset_union_right _ _)
  have hNE : NSet.Subset (nspace r M) E := hT.trans hE
  have hRF : R ⊢ iprop(R ∗ fnFam r M γ Pre Post J) := persistent_entails_left hRR
  rw [fnCreateOnce_spec]
  refine (sep_mono_left hRF).trans ?_
  rw [fnFam_eq]
  iintro ⟨⟨-, #Hfam⟩, ⟨%f, %y, %body, %x, %he, Hbody, HQ⟩⟩
  subst he
  hl_pure_step
  imod invFam_register_fresh (D := InvGS.interp) (P := fnSlot r γ Pre Post J)
    (C := fun k => ∃ t, k = onceKey (Val.rec_ f y body) x t)
    (exists_onceKey_not_mem _ _) hNS hNE $$ [Hfam Hbody] with ⟨%k, %hk, #Htok, Htkt⟩
  · isplitr
    · iexact Hfam
    · iintro %k %hk
      obtain ⟨t, rfl⟩ := hk
      iright
      iapply fnBodyOnce_intro rfl
      iexact Hbody
  obtain ⟨t, rfl⟩ := hk
  iapply gwp_value
  iapply HQ $$ %t Htok Htkt

/-- The lookup of the master invariant: with the token of a key `k`, the master invariant gives
the token and the body of `k` if `k` is a persistent key, or the fact that `k` is a one-shot key
(`invFam_acc`: the slot is opened, the persistent body or the shape of the key is read, and the
slot is closed as it was), at every mask that contains its names. -/
theorem fnFam_lookup [J.FitsAt r] [TableFits r Pre Post] {T E : NSet (IName I)}
    (hT : NSet.Subset (nspace r M) T) (hE : NSet.Subset T E) (k : Val) :
    iprop(fnFam r M γ Pre Post J ∗ tok γ k) ⊢ fupd (NSet.union (cut r) T) (dec InvGS.interp) E E
      iprop(tok γ k ∗ (fnBody r γ Pre Post J k ∨ ⌜∃ fv x t, k = onceKey fv x t⌝)) := by
  rw [fnFam_eq]
  iintro ⟨#Hfam, #Htok⟩
  imod invFam_acc (D := InvGS.interp) (γ := γ) (P := fnSlot r γ Pre Post J) (h := k)
    (hT.trans (NSet.subset_union_right _ _)) (hT.trans hE) $$ [Hfam Htok] with ⟨Hslot, Hclose⟩
  · isplitl
    · iexact Hfam
    · iexact Htok
  icases Hslot with (#Hb | Hb)
  · imod Hclose $$ [Hb] with -
    · ileft
      iexact Hb
    imodintro
    isplitl
    · iexact Htok
    · ileft
      iexact Hb
  · isimp only [fnBodyOnce_eq] at Hb
    icases Hb with ⟨%f, %y, %body, %x, %t, %hk, Hb⟩
    imod Hclose $$ [Hb] with -
    · iright
      rw [fnBodyOnce_eq]
      iexists f, y, body, x, t
      isplitr
      · ipureintro; exact hk
      · iexact Hb
    imodintro
    isplitl
    · iexact Htok
    · iright
      ipureintro
      exact ⟨_, _, _, hk⟩

/-- **The call of a one-shot entry, implemented** by the master invariant: the slot of the key is
opened with the token; it holds the body's judgment, since the ticket the caller gives is
exclusive (`fnTkt_exclusive`) and the key is not a pair (`onceKey_ne_pair`); the judgment and the
ticket are exchanged, the slot is closed with the ticket, and the judgment is applied to the
precondition and run after the β-step (`fn_beta_linked`). The entry now holds its ticket for
ever. -/
theorem fnCallOnce_implements [J.FitsAt r] [TableFits r Pre Post] :
    (fnCallOnce r γ Pre Post).ImplementsAt r J M (fnFam r M γ Pre Post J) J' := by
  intro T R hR hT hRR E e Q hE
  have hNS : NSet.Subset (nspace r M) (NSet.union (cut r) T) :=
    hT.trans (NSet.subset_union_right _ _)
  have hNE : NSet.Subset (nspace r M) E := hT.trans hE
  have hRF : R ⊢ iprop(R ∗ fnFam r M γ Pre Post J) := persistent_entails_left hRR
  rw [fnCallOnce_spec]
  refine (sep_mono_left hRF).trans ?_
  rw [fnFam_eq]
  iintro ⟨⟨#HR, #Hfam⟩, ⟨%fv, %x, %t, %a, %h, #Htok, Htkt, HP, HQ⟩⟩
  obtain ⟨rfl, hrE⟩ := h
  iapply fupd_gwp
  imod invFam_acc (D := InvGS.interp) (γ := γ) (P := fnSlot r γ Pre Post J)
    (h := onceKey fv x t) hNS hNE $$ [Hfam Htok] with ⟨Hslot, Hclose⟩
  · isplitl
    · iexact Hfam
    · iexact Htok
  icases Hslot with (Hb | Hb)
  · isimp only [fnBody_eq] at Hb
    icases Hb with ⟨%f, %y, %body, %x', %hk, -⟩
    exact (onceKey_ne_pair hk).elim
  isimp only [fnBodyOnce_eq] at Hb
  icases Hb with ⟨%f, %y, %body, %x', %t', %hk, (Hwp | Htkt')⟩
  · obtain ⟨rfl, rfl, rfl⟩ := onceKey_inj hk
    imod Hclose $$ [Htkt] with -
    · iright
      rw [fnBodyOnce_eq]
      iexists f, y, body, x, t
      isplitr
      · ipureintro; rfl
      · iright
        iexact Htkt
    imodintro
    iapply fn_beta_linked hrE hE
    isplitl []
    · iexact HR
    isplitl [Hwp HP]
    · iapply Hwp $$ HP
    · iexact HQ
  · iexfalso
    iapply fnTkt_exclusive (γ := γ) (fv := fv) (x := x) (t := t)
    isplitl [Htkt]
    · iexact Htkt
    · iexact Htkt'

/-- **The implementation of the table, stated once.** For every composable ambient interface `J`
that preserves fitting at `r`, every table that fits at `r` and every residual interface `J'`,
the master invariant implements the calls of the table made by clients at the level `r` against
`J`, with the names `nspace r M`, in every larger linking context. Creation is
`fnCreate_implements`; the calls of persistent entries are a family over the tokens
(`CallSpec.Implements.family`), each implemented by its token and what the master invariant gives
for it (`fnCall_implements`, `fnFam_lookup`); the one-shot entries are created and called by
`fnCreateOnce_implements` and `fnCallOnce_implements`. All share the names and the handle
(`Implements.union_shared`). -/
theorem fn_implements [J.FitsAt r] [TableFits r Pre Post] :
    (fnCalls r γ Pre Post).ImplementsAt r J M (fnFam r M γ Pre Post J) J' :=
  CallSpec.Implements.union_shared
    (CallSpec.Implements.union_shared fnCreate_implements
      (CallSpec.Implements.family
        (Rh := fun k => iprop(tok γ k ∗
          (fnBody r γ Pre Post J k ∨ ⌜∃ fv x t, k = onceKey fv x t⌝)))
        (fun k => fnCall_implements k) fun k _ _ hT hE => fnFam_lookup hT hE k))
    (CallSpec.Implements.union_shared fnCreateOnce_implements fnCallOnce_implements)

end Impl

/-! ## Linking -/

section Link

variable [InvGS I FBase U] {r b : I} {γ : Nat} {Pre : Val → Val → FProp I U}
  {Post : Val → Val → Val → FProp I U} {M : Name → Prop} {X : Cfg I U → FProp I U}
  {e : Exp} {Φ : Val → FProp I U}

/-- **Linking the table.** A client at the level `r` against the interface of the table, with
the master invariant whose bodies are against that interface, is a closed program at every level
`b` above `r`: `CallSpec.pwpAt_link` with `fn_implements`. -/
theorem fn_link [TableFits r Pre Post] (h : r < b) :
    fnFam r M γ Pre Post (fnIface r γ Pre Post) ∗ pwpAt r (fnIface r γ Pre Post) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ X (cut b) e Φ :=
  CallSpec.pwpAt_link h fn_implements (union_cut_nspace_subset_cut h)

/-- **Linking the table, from an empty registry.** The authority of the empty registry `γ` and a
client at the level `r` against the interface of the table give a closed program at every level
`b` above `r`: the master invariant is allocated first (`invFam_alloc_level`), for a namespace `M`
with infinitely many names. -/
theorem fn_link_alloc [TableFits r Pre Post] (h : r < b)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) :
    iprop(tokAuth γ ([] : List Val) ∗ pwpAt r (fnIface r γ Pre Post) ⊥ (cut r) e Φ) ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  iintro ⟨Hauth, Hwp⟩
  imod invFam_alloc_level (P := fnSlot r γ Pre Post (fnIface r γ Pre Post)) h hM $$ Hauth
    with #Hfam
  iapply fn_link (M := M) (γ := γ) (Pre := Pre) (Post := Post) h
  isplitr
  · rw [fnFam_eq (r := r) (M := M) (γ := γ) (Pre := Pre) (Post := Post)]
    iexact Hfam
  · iexact Hwp

/-- **Linking the table, with persistent and one-shot functions registered from the start.** A
function written as a value in the program text has no closure expression whose evaluation would
register it. The authority of the empty registry gives the tickets and the tokens of a list `os`
of distinct one-shot keys (`TicketG.tokAuth_alloc_tkt_list`) and the tokens of a list `ks` of
persistent keys (`TokenG.tokAuth_alloc_list`); under these tokens and tickets the client gives
the bodies of the keys (`fnBody_intro`, `fnBodyOnce_intro`), each of which may use the tokens of
all, and its program at the level `r` against the interface of the table, which may keep the
tickets. The master invariant is allocated with these bodies (`invFam_alloc_of_level`), and the
result is a closed program at every level `b` above `r`. -/
theorem fn_link_alloc_once_of [TableFits r Pre Post] (h : r < b)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) (ks os : List Val) (hos : os.Nodup) :
    iprop(tokAuth γ ([] : List Val) ∗
        (([∗list] k ∈ ks, tok γ k) -∗ ([∗list] o ∈ os, tok γ o ∗ tkt γ o) -∗
          ([∗list] k ∈ ks, fnBody r γ Pre Post (fnIface r γ Pre Post) k) ∗
            ([∗list] o ∈ os, fnBodyOnce r γ Pre Post (fnIface r γ Pre Post) o) ∗
            pwpAt r (fnIface r γ Pre Post) ⊥ (cut r) e Φ)) ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  have halloc₁ := TicketG.tokAuth_alloc_tkt_list (PROP := FProp I U) (γ := γ) (hs := []) os hos
    (fun _ _ hm => nomatch hm)
  have halloc₂ := TokenG.tokAuth_alloc_list (PROP := FProp I U) (γ := γ) (hs := os ++ []) ks
  rw [List.append_nil] at halloc₁ halloc₂
  iintro ⟨Hauth, H⟩
  imod halloc₁ $$ Hauth with ⟨Hauth, Hos⟩
  imod halloc₂ $$ Hauth with ⟨Hauth, #Htoks⟩
  ihave ⟨Hbodies, Hobodies, Hwp⟩ := H $$ Htoks Hos
  imod invFam_alloc_of_level (P := fnSlot r γ Pre Post (fnIface r γ Pre Post)) (N := M) h hM
    (ks ++ os) $$ [Hauth Hbodies Hobodies] with #Hfam
  · isplitl [Hauth]
    · iexact Hauth
    · iapply BigSepL.bigSepL_append.2
      isplitl [Hbodies]
      · iapply BigSepL.bigSepL_mono (fun _ => or_intro_l)
        iexact Hbodies
      · iapply BigSepL.bigSepL_mono (fun _ => or_intro_r)
        iexact Hobodies
  iapply fn_link (M := M) (γ := γ) (Pre := Pre) (Post := Post) h
  isplitr
  · rw [fnFam_eq (r := r) (M := M) (γ := γ) (Pre := Pre) (Post := Post)]
    iexact Hfam
  · iexact Hwp

/-- **Linking the table, with functions registered from the start.** A function written as a
value in the program text has no closure expression whose evaluation would register it. The
authority of the empty registry gives the tokens of a list `ks` of keys
(`TokenG.tokAuth_alloc_list`); under these tokens the client gives the bodies of the keys
(`fnBody_intro`), each of which may use the tokens of all, and its program at the level `r`
against the interface of the table. The master invariant is allocated with these bodies
(`invFam_alloc_of_level`), and the result is a closed program at every level `b` above `r`:
`fn_link_alloc_once_of` with no one-shot key. -/
theorem fn_link_alloc_of [TableFits r Pre Post] (h : r < b)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) (ks : List Val) :
    iprop(tokAuth γ ([] : List Val) ∗
        (([∗list] k ∈ ks, tok γ k) -∗
          ([∗list] k ∈ ks, fnBody r γ Pre Post (fnIface r γ Pre Post) k) ∗
            pwpAt r (fnIface r γ Pre Post) ⊥ (cut r) e Φ)) ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  refine Entails.trans ?_
    (fn_link_alloc_once_of (γ := γ) (Pre := Pre) (Post := Post) h hM ks [] List.nodup_nil)
  iintro ⟨Hauth, H⟩
  isplitl [Hauth]
  · iexact Hauth
  · iintro Htoks -
    ihave ⟨Hbodies, Hwp⟩ := H $$ Htoks
    isplitl [Hbodies]
    · iexact Hbodies
    isplitr
    · iapply BigSepL.bigSepL_nil.2
      iempintro
    · iexact Hwp

end Link

/-! ## Recursion through the token -/

/-- A recursive function that calls itself for ever, created at run time and called. -/
def spinV : Val := hl_val(λ _, (rec f x := f x) #())

/-- The constant precondition `True`. -/
abbrev truePre : Val → Val → FProp I U := fun _ _ => iprop(True)

/-- The constant postcondition `True`. -/
abbrev truePost : Val → Val → Val → FProp I U := fun _ _ _ => iprop(True)

/-- The constant table fits at every rank. -/
instance tableFits_true (r : I) : TableFits r (truePre (I := I) (U := U)) truePost :=
  ⟨fun _ _ => fits_true r, fun _ _ _ => fits_true r⟩

section Spin

variable [InvGS I FBase U] {r : I} {γ : Nat}

/-- The recursive function `fv = rec f x := f x` is created at the entry `#()` of the constant
table; the reduct of `fv a` is `fv a` again, which the body proves by the rule of calls, with the
token of `fv` that the body is given (no later, no invariant, no induction). Then it is
called. -/
theorem spin_spec :
    ⊢ pwpAt r (fnIface (U := U) r γ truePre truePost) ⊥ (cut r) hl(v(&spinV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (x := hl_val(#()))
  isplitr
  · iintro !> %a #Htok -
    hl_norm
    iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
    isplitr
    · iexact Htok
    isplitr
    · itrivial
    · iintro %v -
      itrivial
  iintro #Htok
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
  isplitr
  · iexact Htok
  isplitr
  · itrivial
  · iintro %v -
    itrivial

end Spin

/-! ## A function written as a value -/

/-- A function written as a value in the program text, which calls itself for ever: no closure
expression is evaluated, so no creation registers it. -/
def loopV : Val := hl_val(rec loop x := loop x)

/-- A program that calls the function value `loopV`. -/
def staticSpinV : Val := hl_val(λ _, v(&loopV) #())

section StaticSpin

variable [InvGS I FBase U] {r : I} {γ : Nat}

/-- The function value `loopV`, registered from the start at the entry `#()` of the constant
table: under its token, its body (the reduct of `loopV a` is `loopV a` again, a call through the
token) and the program, which calls it through the token. -/
theorem staticSpin_spec :
    ([∗list] k ∈ [hl_val((&loopV, #()))], (tok γ k : FProp I U)) ⊢
      ([∗list] k ∈ [hl_val((&loopV, #()))],
          fnBody r γ truePre truePost (fnIface r γ truePre truePost) k) ∗
        pwpAt r (fnIface (U := U) r γ truePre truePost) ⊥ (cut r) hl(v(&staticSpinV) #())
          (fun _ => iprop(True)) := by
  iintro #Htoks
  ihave ⟨#Htok, -⟩ := BigSepL.bigSepL_cons.1 $$ Htoks
  isplitr
  · iapply BigSepL.bigSepL_cons.2
    isplitl
    · iapply fnBody_intro (fv := loopV) rfl
      iintro !> %a #Hk -
      hl_norm
      iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost)
        (NSet.Subset.refl _)
      isplitr
      · iexact Hk
      isplitr
      · itrivial
      · iintro %v -
        itrivial
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · hl_rec
    iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost)
      (NSet.Subset.refl _)
    isplitr
    · iexact Htok
    isplitr
    · itrivial
    · iintro %v -
      itrivial

end StaticSpin

/-! ## Landin's knot -/

/-- Landin's knot: a cell `l` holds a function; the function stored last reads `l` and calls what
it finds, which is itself. The two `λ` are evaluated at run time: two creations. -/
def knotV : Val := hl_val(λ _, let l := ref(λ x, x); l ← (λ x, (!l) x); (!l) #())

section Knot

variable [InvGS I FBase U] {r : I} {γ : Nat} {N : Name → Prop}

variable (γ) in
/-- The body of the invariant of the knot, first order: the cell `l` holds a function registered
at the entry `#()`. -/
abbrev knotBody (l : Loc) : FProp I U := iprop(∃ f : Val, l ↦ f ∗ fnTok γ f hl_val(#()))

/-- The body of the invariant of the knot has rank zero (found by rank inference): its handle has
the rank `Rank.succ Rank.zero`, and it is opened at every level `r ≥ 1`. -/
example (l : Loc) : HasRank (knotBody (I := I) (U := U) γ l) Rank.zero := inferInstance

/-- **Landin's knot, as one client** of the constant table at a level `r ≥ 1`. The two `λ` are
created at the entry `#()`: the identity, and the function that loads `l` and calls what it
finds, by the rule of calls, with the token read from the invariant `knotBody` of rank zero
(allocated after the first creation and opened at the level `r`); the store puts that function,
with its token, into `l`, and the program then loads it and calls it. No later, no Löb
induction, and no invariant above rank zero. -/
theorem knot_spec (hr : Rank.zero < r) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    ⊢ pwpAt r (fnIface (U := U) r γ truePre truePost) ⊥ (cut r) hl(v(&knotV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (x := hl_val(#()))
  isplitr
  · iintro !> %a - -
    hl_norm
    hl_value
    itrivial
  iintro #Htok1
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  imod invP_alloc_level (E := cut r) (P := knotBody γ l) hr hN $$ [Hl] with #Hinv
  · iexists _
    isplitl
    · iexact Hl
    · iexact Htok1
  hl_pure
  hl_pure
  hl_bind
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (x := hl_val(#()))
  isplitr
  · iintro !> %a - -
    hl_norm
    hl_bind
    imod invP_acc_level hr (nspace_subset_cut hr) $$ Hinv with ⟨⟨%f, Hl, #Htok⟩, Hclose⟩
    iapply gwp_load $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists f
      isplitl
      · iexact Hl
      · iexact Htok
    imodintro
    iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
    isplitr
    · iexact Htok
    isplitr
    · itrivial
    · iintro %v -
      itrivial
  iintro #Htok2
  hl_bind
  imod invP_acc_level hr (nspace_subset_cut hr) $$ Hinv with ⟨⟨%f, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists _
    isplitl
    · iexact Hl
    · iexact Htok2
  imodintro
  hl_pures
  hl_bind
  imod invP_acc_level hr (nspace_subset_cut hr) $$ Hinv with ⟨⟨%g, Hl, #Htok⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists g
    isplitl
    · iexact Hl
    · iexact Htok
  imodintro
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := truePre) (Post := truePost) (NSet.Subset.refl _)
  isplitr
  · iexact Htok
  isplitr
  · itrivial
  · iintro %v -
    itrivial

end Knot

/-! ## Counters: entries chosen at run time -/

/-- Create a counter: a fresh cell `c` holding `0`, and the closure that increments it. -/
def mkCounterV : Val := hl_val(λ _, let c := ref(#0); λ _, c ← !c + #1)

/-- Create two counters and call each of them (the first one twice). -/
def countersV : Val := hl_val(λ _,
  let c1 := v(&mkCounterV) #();
  let c2 := v(&mkCounterV) #();
  c1 #(); c2 #(); c1 #())

/-- The state of the counter of the entry `x`: `x` is a location `c` that holds an integer (and
`False` at an entry that is not a location). -/
abbrev counterState (x : Val) : FProp I U :=
  iprop(∃ c : Loc, ⌜x = hl_val(#c)⌝ ∗ ∃ n : Int, c ↦ hl_val(#n))

/-- The precondition of the table of counters: the counter's state. -/
abbrev counterPre : Val → Val → FProp I U := fun x _ => counterState x

/-- The postcondition of the table of counters: the counter's state. -/
abbrev counterPost : Val → Val → Val → FProp I U := fun x _ _ => counterState x

/-- The table of counters fits at every rank: it owns heap cells only. -/
instance tableFits_counter (r : I) : TableFits r (counterPre (I := I) (U := U)) counterPost :=
  ⟨fun _ _ => Fits.exists fun _ => (fits_pure _ _).sep (Fits.exists fun _ => fits_pointsTo _ _ _),
    fun _ _ _ => Fits.exists fun _ => (fits_pure _ _).sep
      (Fits.exists fun _ => fits_pointsTo _ _ _)⟩

section Counters

variable [InvGS I FBase U] {r : I} {γ : Nat}

omit [InvGS I FBase U] in
/-- `mkCounter ()` returns a closure `f` registered at the entry `#c` of its own cell `c`, which
holds `0`; the entry is known only at run time. Against any interface that contains
the interface of the table of counters, over any domain, at any mask. -/
theorem mkCounter_spec {S : NSet (IName I)} {d : Label I FBase U → FProp I U} {J : FIface I U}
    [Iface.Sub (fnIface r γ counterPre counterPost) J] {X : Cfg I U → FProp I U}
    {E : NSet (IName I)} :
    ⊢ pwp S d J X E hl(v(&mkCounterV) #())
      (fun f => iprop(∃ c : Loc, fnTok γ f hl_val(#c) ∗ c ↦ hl_val(#0))) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pure
  hl_pure
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (x := hl_val(#c))
  isplitr [Hc]
  · iintro !> %a #Htok ⟨%c', %hc, %n, Hc'⟩
    cases hc
    hl_norm
    hl_bind
    iapply gwp_load $$ Hc'
    iintro Hc'
    hl_pures
    iapply gwp_store $$ Hc'
    iintro Hc'
    iexists c
    isplitr
    · ipureintro; rfl
    · iexists n + 1
      iexact Hc'
  · iintro #Htok
    iexists c
    isplitr
    · iexact Htok
    · iexact Hc

/-- The main program of the counters, as a client at the level `r` against the interface of the
table of counters: it creates two counters (two entries chosen at run time) and calls them with
their own cells as preconditions. -/
theorem counters_spec :
    ⊢ pwpAt r (fnIface (U := U) r γ counterPre counterPost) ⊥ (cut r) hl(v(&countersV) #())
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounter_spec (r := r) (γ := γ)
  iintro %f1 ⟨%c1, #Htok1, Hc1⟩
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounter_spec (r := r) (γ := γ)
  iintro %f2 ⟨%c2, #Htok2, Hc2⟩
  hl_pures
  iapply pwp_seq
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (NSet.Subset.refl _)
  isplitr
  · iexact Htok1
  isplitl [Hc1]
  · iexists c1
    isplitr
    · ipureintro; rfl
    · iexists 0
      iexact Hc1
  iintro %v1 Hc1
  hl_pures
  iapply pwp_seq
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (NSet.Subset.refl _)
  isplitr
  · iexact Htok2
  isplitl [Hc2]
  · iexists c2
    isplitr
    · ipureintro; rfl
    · iexists 0
      iexact Hc2
  iintro %v2 -
  hl_pures
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := counterPre) (Post := counterPost)
    (NSet.Subset.refl _)
  isplitr
  · iexact Htok1
  isplitl [Hc1]
  · iexact Hc1
  iintro %v3 -
  itrivial

end Counters

/-! ## A table of saved predicates: specifications chosen at run time

At the ranks `Nat`, with application labels that save predicates over values (`SavedPredLabel U
Val`, `NoStepIndex/Tower/Saved.lean`). An entry is a pair of names `(k₁, k₂)`, encoded as a value
(`encodeName`, injective); the name `k₁` saves the precondition, `k₂` the postcondition (over the
pairs `(a, v)`), each the floor (`Tower/Floor.lean`) at a rank `s` below the level `r` of the
table of an arbitrary predicate. So the entries of this one static table are arbitrary
specifications, stored at a rank below `r`, allocated at run time. -/

section SavedTable

variable {U : Type → Type} [SavedPredLabel U Val]

/-- An injective encoding of the names of invariants at the ranks `Nat` as values. -/
def encodeName (k : IName Nat) : Val := hl_val((&(Val.lit (.int k.1)), &(Val.lit (.int k.2))))

/-- The encoding of names is injective. -/
theorem encodeName_injective : Function.Injective encodeName := by
  intro k k' h
  simp only [encodeName, Val.pair.injEq, Val.lit.injEq, BaseLit.int.injEq, Int.ofNat_inj] at h
  exact Prod.ext h.1 h.2

/-- The entry of the pair of names `(k₁, k₂)`. -/
abbrev savedEntry (k₁ k₂ : IName Nat) : Val := hl_val((&(encodeName k₁), &(encodeName k₂)))

/-- Two entries are equal only for equal names. -/
theorem savedEntry_inj {k₁ k₂ k₁' k₂' : IName Nat} (h : savedEntry k₁ k₂ = savedEntry k₁' k₂') :
    k₁ = k₁' ∧ k₂ = k₂' := by
  simp only [savedEntry, Val.pair.injEq] at h
  exact ⟨encodeName_injective h.1, encodeName_injective h.2⟩

/-- The precondition of the table of saved predicates: the entry `x = (k₁, k₂)` names, at `k₁`,
the floor at a rank `s` below `r` of a predicate `Φ`, and the floor of `Φ a` holds. -/
def savedPre (r : Nat) (x a : Val) : FProp Nat U :=
  iprop(∃ (s : Nat) (k₁ k₂ : IName Nat) (Φ : Val → FProp Nat U),
    ⌜s < r ∧ x = savedEntry k₁ k₂⌝ ∗ savedPred k₁ (fun b => floor s (Φ b)) ∗ floor s (Φ a))

/-- The postcondition of the table of saved predicates: the entry `x = (k₁, k₂)` names, at `k₂`,
the floor at a rank `s` below `r` of a predicate `Ψ`, and the floor of `Ψ (a, v)` holds. -/
def savedPost (r : Nat) (x a v : Val) : FProp Nat U :=
  iprop(∃ (s : Nat) (k₁ k₂ : IName Nat) (Ψ : Val → FProp Nat U),
    ⌜s < r ∧ x = savedEntry k₁ k₂⌝ ∗ savedPred k₂ (fun b => floor s (Ψ b)) ∗
      floor s (Ψ hl_val((&a, &v))))

/-- **The table of saved predicates fits at its level `r`**: a saved predicate whose values are
floors at `s < r` has rank `s + 1 ≤ r`, a floor at `s` rank `s`. -/
instance tableFits_saved (r : Nat) : TableFits r (savedPre (U := U) r) (savedPost r) :=
  ⟨fun _ _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
      fits_pure_sep fun h => (HasRank.fits_of_le (Rank.succ_le_of_lt h.1)).sep
        (HasRank.fits_of_le (Rank.le_of_lt h.1)),
    fun _ _ _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
      fits_pure_sep fun h => (HasRank.fits_of_le (Rank.succ_le_of_lt h.1)).sep
        (HasRank.fits_of_le (Rank.le_of_lt h.1))⟩

variable {r s : Nat} {γ : Nat} {Φ Ψ : Val → FProp Nat U}

/-- **The call, with saved predicates**: against an ambient interface that contains the
interface of the table, at a mask that contains `cut r`, the application `fv a`, from the token of
`fv` at the entry `(k₁, k₂)`, the saved floors at a rank `s` below `r` of `Φ` at `k₁` and of `Ψ`
at `k₂`, and the floor of `Φ a`, returns a value `v` with the floor of `Ψ (a, v)`. -/
theorem pwp_fn_call_saved {S : NSet (IName Nat)} {d : Label Nat FBase U → FProp Nat U}
    {J : FIface Nat U} [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J]
    {X : Cfg Nat U → FProp Nat U} {E : NSet (IName Nat)} {Φ' : Val → FProp Nat U}
    {k₁ k₂ : IName Nat} {fv a : Val} (hs : s < r) (hE : NSet.Subset (cut r) E) :
    iprop(fnTok γ fv (savedEntry k₁ k₂) ∗ savedPred k₁ (fun b => floor s (Φ b)) ∗
        savedPred k₂ (fun b => floor s (Ψ b)) ∗ floor s (Φ a) ∗
        (∀ v, floor s (Ψ hl_val((&a, &v))) -∗ Φ' v)) ⊢
      pwp S d J X E hl(v(&fv) v(&a)) Φ' := by
  iintro ⟨#Htok, #H1, #H2, HP, HΦ'⟩
  iapply pwp_fn_call (r := r) (γ := γ) (Pre := savedPre r) (Post := savedPost r) hE
  isplitr
  · iexact Htok
  isplitl [HP]
  · rw [savedPre]
    iexists s, k₁, k₂, Φ
    isplitr
    · ipureintro; exact ⟨hs, rfl⟩
    isplitr
    · iexact H1
    · iexact HP
  · iintro %v HQ
    rw [savedPost]
    icases HQ with ⟨%s', %k₁', %k₂', %Ψ', %h, #H2', HQ⟩
    obtain ⟨rfl, rfl⟩ := savedEntry_inj h.2
    ihave %he := savedPred_agree $$ [H2 H2']
    · isplitl
      · iexact H2
      · iexact H2'
    have he' : floor s (Ψ hl_val((&a, &v))) = floor s' (Ψ' hl_val((&a, &v))) := congrFun he _
    iapply HΦ'
    rw [he']
    iexact HQ

/-- **Creation with a specification chosen at run time**: at the level `r`, against an ambient
interface that contains the interface of the table, at any mask, allocate two saved
predicates of a rank `s` below `r` (`savedPred_alloc`, in a namespace `N` of rank `s` with
infinitely many names): the floor at `s` of `Φ`, the precondition, at a name `k₁`, and that of
`Ψ`, the postcondition, at a name `k₂`; then create the closure `rec f y := body` at the entry
`(k₁, k₂)`. The client gives the body from the floor of `Φ a` to that of `Ψ (a, v)`,
persistently, and continues with the token and the two saved predicates. -/
theorem pwpAt_fn_create_saved [InvGS Nat FBase U]
    [SavedPredDec Val (InvGS.interp (I := Nat) (B := FBase) (U := U))] {J : FIface Nat U}
    [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J]
    {X : Cfg Nat U → FProp Nat U} {E : NSet (IName Nat)} {N : Name → Prop}
    {f y : Binder} {body : Exp} {Φ' : Val → FProp Nat U}
    (hs : s < r) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    iprop(∀ k₁ k₂, savedPred k₁ (fun b => floor s (Φ b)) -∗
        savedPred k₂ (fun b => floor s (Ψ b)) -∗
        (□ (∀ a, fnTok γ (Val.rec_ f y body) (savedEntry k₁ k₂) -∗ floor s (Φ a) -∗
            pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a)
              (fun v => floor s (Ψ hl_val((&a, &v)))))) ∗
          (fnTok γ (Val.rec_ f y body) (savedEntry k₁ k₂) -∗ Φ' (Val.rec_ f y body))) ⊢
      pwpAt r J X E (Exp.rec_ f y body) Φ' := by
  iintro H
  imod savedPred_alloc (D := InvGS.interp) (E := E) (Φ := fun b => floor s (Φ b)) hN
    (nspace_subset_cut hs) with ⟨%k₁, -, #H1⟩
  imod savedPred_alloc (D := InvGS.interp) (E := E) (Φ := fun b => floor s (Ψ b)) hN
    (nspace_subset_cut hs) with ⟨%k₂, -, #H2⟩
  ihave ⟨#Hbody, HΦ'⟩ := H $$ %k₁ %k₂ H1 H2
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := savedPre r) (Post := savedPost r)
    (x := savedEntry k₁ k₂)
  isplitr [HΦ']
  · iintro !> %a #Htok HP
    rw [savedPre]
    icases HP with ⟨%s', %k₁', %k₂', %Φ'', %h, #H1', HP⟩
    obtain ⟨rfl, rfl⟩ := savedEntry_inj h.2
    ihave %he := savedPred_agree $$ [H1 H1']
    · isplitl
      · iexact H1
      · iexact H1'
    have he' : floor s (Φ a) = floor s' (Φ'' a) := congrFun he _
    iapply pwp_wand
    isplitl [HP]
    · iapply Hbody $$ Htok
      rw [he']
      iexact HP
    · iintro %v HQ
      rw [savedPost]
      iexists s, k₁, k₂, Ψ
      isplitr
      · ipureintro; exact ⟨hs, rfl⟩
      isplitr
      · iexact H2
      · iexact HQ
  · iexact HΦ'

end SavedTable

/-! ## The closed world -/

section Closed

/-- No application labels (the closed instance uses native invariants only). -/
abbrev NoLabels : Type → Type := fun _ => Empty

/-- The decoder of the closed instance: there is no application label to interpret. -/
def noLabelDec : (r : Nat) → NoLabels (Carrier FBase NoLabels r) → FProp Nat NoLabels :=
  fun _ u => nomatch u

/-- With no application labels the interpretation is stratified. -/
instance noLabelDec_stratified : Stratified noLabelDec := ⟨fun _ u => nomatch u⟩

/-- **Adequacy for the clients of a table, with persistent and one-shot functions registered from
the start.** At the ranks `Nat`, with any application labels `U` and the stratified decoder of the
instance `InvGS`: under the tokens of a list `ks` of persistent keys and the tokens and tickets of
a list `os` of distinct one-shot keys, the bodies of these keys (`fnBody_intro`,
`fnBodyOnce_intro`) and a client at a level `r` against the interface of a table that fits at `r`
(registry `0`), with a pure postcondition `φ`. Run from the empty heap, no thread of any reachable
configuration is stuck, and a value returned by the main thread satisfies `φ`. The run starts
from the base `heapInit (heapOf default) [] (RegCam.free [])`, which owns the heap interpretation
and the free registries (`ownM_heapInit_tokFree`); the registry `0` is taken (`tokFree_take`), the
keys are registered and the master invariant allocated at the level `r + 1`
(`fn_link_alloc_once_of`). -/
theorem fn_adequacy_once_init {U : Type → Type} [InvGS Nat FBase U] {r : Nat}
    (Pre : Val → Val → FProp Nat U) (Post : Val → Val → Val → FProp Nat U) [TableFits r Pre Post]
    (ks os : List Val) (hos : os.Nodup) {e : Exp} {φ : Val → Prop}
    (h : iprop(([∗list] k ∈ ks, (tok 0 k : FProp Nat U)) ∗ [∗list] o ∈ os, tok 0 o ∗ tkt 0 o) ⊢
      ([∗list] k ∈ ks, fnBody r 0 Pre Post (fnIface r 0 Pre Post) k) ∗
        ([∗list] o ∈ os, fnBodyOnce r 0 Pre Post (fnIface r 0 Pre Post) o) ∗
        pwpAt r (fnIface r 0 Pre Post) ⊥ (cut r) e (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  have hx : ✓ heapInit (heapOf default) [] (RegCam.free [] : RegCam Val) :=
    heapInit_tokFree_valid _ _
  refine pwpAt_adequacy_init (U := U) (b := r + 1) hx ?_ es' σ' hsteps
  refine (ownM_heapInit_tokFree (I := Nat) (U := U) List.nodup_nil
    (fun _ h => nomatch h)).trans ?_
  iintro ⟨HSI, -, Hfree⟩
  ihave ⟨-, Hauth⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iapply fn_link_alloc_once_of (γ := 0) (Pre := Pre) (Post := Post) (M := fun _ => True)
      (Nat.lt_succ_self r) exists_not_mem ks os hos
    isplitl
    · iexact Hauth
    · iintro Htoks Hos
      iapply h
      isplitl [Htoks]
      · iexact Htoks
      · iexact Hos

/-- **Adequacy for the clients of a table, with functions registered from the start**:
`fn_adequacy_once_init` with no one-shot key. Under the tokens of a list `ks` of keys, the bodies
of these keys (`fnBody_intro`) and a client at a level `r` against the interface of a table that
fits at `r` (registry `0`), with a pure postcondition `φ`, run from the empty heap: no thread of
any reachable configuration is stuck, and a value returned by the main thread satisfies `φ`. -/
theorem fn_adequacy_init {U : Type → Type} [InvGS Nat FBase U] {r : Nat}
    (Pre : Val → Val → FProp Nat U) (Post : Val → Val → Val → FProp Nat U) [TableFits r Pre Post]
    (ks : List Val) {e : Exp} {φ : Val → Prop}
    (h : ([∗list] k ∈ ks, (tok 0 k : FProp Nat U)) ⊢
      ([∗list] k ∈ ks, fnBody r 0 Pre Post (fnIface r 0 Pre Post) k) ∗
        pwpAt r (fnIface r 0 Pre Post) ⊥ (cut r) e (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  refine fn_adequacy_once_init (r := r) Pre Post ks [] List.nodup_nil ?_ es' σ' hsteps
  iintro ⟨Htoks, -⟩
  ihave ⟨Hbodies, Hwp⟩ := h $$ Htoks
  isplitl [Hbodies]
  · iexact Hbodies
  isplitr
  · iapply BigSepL.bigSepL_nil.2
    iempintro
  · iexact Hwp

/-- **Adequacy for the clients of a table, at the decoder of an instance**: `fn_adequacy_init`
with no function registered from the start. -/
theorem fn_adequacy_of_invGS {U : Type → Type} [InvGS Nat FBase U] {r : Nat}
    (Pre : Val → Val → FProp Nat U) (Post : Val → Val → Val → FProp Nat U) [TableFits r Pre Post]
    {e : Exp} {φ : Val → Prop}
    (h : ⊢ pwpAt r (fnIface r 0 Pre Post) ⊥ (cut r) e (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  fn_adequacy_init Pre Post [] (BigSepL.bigSepL_nil.1.trans
    (h.trans (emp_sep.2.trans (sep_mono_left BigSepL.bigSepL_nil.2)))) es' σ' hsteps

/-- **Adequacy for the clients of a table.** At the ranks `Nat` with no application labels, a
client at a level `r` against the interface of a table that fits at `r` (registry `0`), proved
for every instance `InvGS`, with a pure postcondition `φ`, run from the empty heap: no thread of
any reachable configuration is stuck, and a value returned by the main thread satisfies `φ`
(`fn_adequacy_of_invGS` at the decoder `noLabelDec`). -/
theorem fn_adequacy {r : Nat} (Pre : Val → Val → FProp Nat NoLabels)
    (Post : Val → Val → Val → FProp Nat NoLabels) [TableFits r Pre Post] {e : Exp}
    {φ : Val → Prop}
    (h : ∀ [InvGS Nat FBase NoLabels],
      ⊢ pwpAt r (fnIface r 0 Pre Post) ⊥ (cut r) e (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : InvGS Nat FBase NoLabels := ⟨noLabelDec⟩
  fn_adequacy_of_invGS Pre Post h es' σ' hsteps

/-- **Landin's knot is safe**: from the empty heap, no thread of any reachable configuration of
`knot ()` is stuck (`fn_adequacy`, at the level `1` of the table, with the knot's invariant at
rank `0`). The program diverges; safety is all that is claimed. -/
theorem knot_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&knotV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (fn_adequacy (r := 1) truePre truePost (φ := fun _ => True)
    (knot_spec (N := fun _ => True) Nat.zero_lt_one exists_not_mem) es' σ' hsteps).1

/-- **The counters are safe**: from the empty heap, no thread of any reachable configuration of
the main program of the counters is stuck (`fn_adequacy`, with the table at the level `0`: the
bodies open no invariant). -/
theorem counters_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&countersV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (fn_adequacy (r := 0) counterPre counterPost (φ := fun _ => True) counters_spec es' σ'
    hsteps).1

/-- **The recursive function is safe**: from the empty heap, no thread of any reachable
configuration of `spin ()` is stuck (`fn_adequacy`, at the level `0`). -/
theorem spin_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&spinV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (fn_adequacy (r := 0) truePre truePost (φ := fun _ => True) spin_spec es' σ' hsteps).1

/-- **A function written as a value is safe**: from the empty heap, no thread of any reachable
configuration of `staticSpin ()` is stuck (`fn_adequacy_init`, with `loopV` registered from the
start at the level `0`). -/
theorem staticSpin_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&staticSpinV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  letI : InvGS Nat FBase NoLabels := ⟨noLabelDec⟩
  (fn_adequacy_init (U := NoLabels) (r := 0) truePre truePost [hl_val((&loopV, #()))]
    (φ := fun _ => True) staticSpin_spec es' σ' hsteps).1

end Closed

end Closures
end NoStepIndex

end
