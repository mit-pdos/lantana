module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.Model.Heap.HeapTower
public import NoStepIndex.ProgramLogic.Level.Level
public import NoStepIndex.Model.Tokens.TokensTower
public import NoStepIndex.Model.Saved.Saved
public import NoStepIndex.Model.Tower.Floor
public import NoStepIndex.ProgramLogic.Level.Licence

/-! # Closures: the specification of a table of functions

The setting and the specification of the closures of `Examples/ProgramLogic/Tokens/Closures.lean` (function
specifications allocated at run time through one static interface, with no later): the interface
of a table, its fitting, the rules for clients, and two tables. The master invariant that
implements the interface, linking and adequacy are in `Examples/ProgramLogic/Tokens/Closures.lean`, which imports
this file and which the clients import.

**The setting.** `FProp I B GF` is the tower at the rank type `I` over the base `B`, with the
ghost state `GF`. The statements hold at every base that has a heap and a registry of values for
the tokens of functions (`[HeapIn Loc (Option Val) B]`, `[TokenIn Val B]`), and in every world that
has invariants over a signature of names `U` (`[InvIn GF U]`). The closed developments that end in
adequacy fix the base `FBase`: the heap and the registry.

**The interface of a table.** A development fixes a table: two families indexed by first-order
data (an entry `x : Val`), `Pre x a` (precondition at the argument `a`) and `Post x a v`
(postcondition at the result `v`), fitting at the level `r` (`TableFits r Pre Post`). The
interface of the table (`fnCalls r γ Pre Post`, a `CallSpec`; `fnIface`, its interface) has two
operations, and mentions no run-time handle:

    create  rec f y := body   at any mask              returns fv with fnTok γ fv x
            from  □ (∀ a, fnTok γ fv x -∗ Pre x a -∗ W (cut r, body[fv/f][a/y], Post x a))
    call    fv a              at a mask ⊇ cut r         returns v with Post x a v
            from  fnTok γ fv x ∗ Pre x a

where `fv` is the closure value `rec f y := body` and `body[fv/f][a/y]` is the reduct of `fv a`.
The token `fnTok γ fv x := tok γ (fv, x)` (the registry `γ`, the pair value as the key,
`Model/Tokens/Tokens.lean`) is base ghost state: persistent, of rank zero, storable anywhere. Creation
is a call specification of its own (`fnCreate`); the calls are a family over the tokens
(`CallSpec.family`, `fnCall k` for the key `k = (fv, x)`), first order: a call takes no callback.
The body of a function is proved once, persistently, at the level `r`, and may assume the token
of the function itself: a recursive call is a call of the table, through the token, with no later
and no Löb induction.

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
zero.

**Two tables.** The constant table `truePre`, `truePost` (`True` everywhere, `tableFits_true`).
The table of saved predicates (`Model/Saved/Saved.lean`, at the ranks `Nat`, in a world that also
has saved predicates over values): a saved predicate is ghost state of its own, named by a rank
and a ghost name; an entry is a pair of such names encoded as a value (`encodeName`, injective),
naming a saved precondition and a saved postcondition, each the floor at a rank below `r` of an
arbitrary predicate (`savedPre`, `savedPost`, `tableFits_saved`). This one static table carries
arbitrary specifications, stored at a rank below `r`, chosen at run time;
`Examples/ProgramLogic/Tokens/SavedFn.lean` packs an entry as a persistent triple.

## What is shown

* The interface: `fnCalls` (`fnCreate`, `fnCall`, `fnCreateOnce`, `fnCallOnce`), its fitting
  (`fnCalls_fitsAt_of_le`, the instance `fnCalls_fitsAt`), and the rules for clients against any
  ambient interface that contains it, over any domain: creation `pwp_fn_create` (the body at the
  empty hypothesis, at any coinduction hypothesis) and `pwp_fn_create_hyp` (the body's
  configuration may be in the coinduction hypothesis), the call `pwp_fn_call`; for one-shot
  entries `pwp_fn_create_once`, `pwp_fn_create_once_hyp` and `pwp_fn_call_once`.
* The table of saved predicates: creation in the form "allocate the two saved predicates by a
  basic update, then create the closure at their entry" (`pwpAt_fn_create_saved`) and the call
  (`pwp_fn_call_saved`).
* The client rules do not determine the table from the expression: its parameters are given
  explicitly (`pwp_fn_create (r := r) (γ := γ) (Pre := …) (Post := …)`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Closures
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The setting -/

/-- The base of the closed developments of the closures: the heap, and a registry of values for
the tokens of functions. -/
abbrev FBase : Type := HeapCam Loc (Option Val) × RegCam Val

/-- The propositions: the tower at the rank type `I` over the base `B`, with the ghost state `GF`.
The statements take any base with a heap and a registry of values (`HeapIn`, `TokenIn`). -/
abbrev FProp (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type := IProp I B GF

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type :=
  NSet (IName I) × Exp × (Val → FProp I B GF)

/-- An interface of the programs of this file. -/
abbrev FIface (I : Type) [Rank I] (B : Type) [UCMRA B] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type :=
  Iface (FProp I B GF) (IName I) Exp Val

/-- The token of the function `fv` at the entry `x` of the table, in the registry `γ`: the pair
`(fv, x)` is registered. Persistent, of rank zero. -/
abbrev fnTok (γ : Nat) (fv x : Val) : FProp I B GF := tok γ hl_val((&fv, &x))

/-- The tokens of functions fit at every rank. -/
example (γ : Nat) (fv x : Val) : HasRank (fnTok (I := I) (B := B) (GF := GF) γ fv x) Rank.zero :=
  inferInstance

/-- The registry key of a one-shot entry: the function `fv` at the entry `x`, with the ticket
name `t`, under `injl`, so that it is never the key `(fv, x)` of a persistent entry. -/
abbrev onceKey (fv x t : Val) : Val := hl_val(injl(((&fv, &x), &t)))

/-- The token of the one-shot entry of the function `fv` at the entry `x` with the ticket name
`t`, in the registry `γ`: the key `onceKey fv x t` is registered. Persistent, of rank zero. -/
abbrev fnTokOnce (γ : Nat) (fv x t : Val) : FProp I B GF := tok γ (onceKey fv x t)

/-- The ticket of the one-shot entry of the function `fv` at the entry `x` with the ticket name
`t`, in the registry `γ` (`TicketG`): exclusive, of rank zero. A call of the entry consumes it. -/
abbrev fnTkt (γ : Nat) (fv x t : Val) : FProp I B GF := tkt γ (onceKey fv x t)

/-- The token and the ticket of a one-shot entry fit at every rank. -/
example (γ : Nat) (fv x t : Val) :
    HasRank (iprop(fnTokOnce γ fv x t ∗ fnTkt γ fv x t) : FProp I B GF) Rank.zero :=
  inferInstance

omit [HeapIn Loc (Option Val) B] in
/-- **A ticket is used once**: two tickets of the same one-shot entry are contradictory. -/
theorem fnTkt_exclusive {γ : Nat} {fv x t : Val} :
    iprop(fnTkt γ fv x t ∗ fnTkt γ fv x t) ⊢ (False : FProp I B GF) :=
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
  obtain ⟨n, hn, -⟩ := NSet.infinite_univ (hs.map onceIndex)
  refine ⟨onceKey fv x (Val.lit (.int (n : Int))), fun hm => hn ?_, _, rfl⟩
  exact List.mem_map.2 ⟨_, hm, by simp [onceIndex]⟩

/-! ## The call specification -/

section Spec

variable (r : I) (γ : Nat) (Pre : Val → Val → FProp I B GF) (Post : Val → Val → Val → FProp I B GF)

/-- The creation of a closure: the expression `rec f y := body`, at any mask, registers the
closure value `fv = rec f y := body` at an entry `x` of the table. The client gives the body's
weakest precondition, persistently, at every argument `a`, at the reduct of `fv a`, at the mask
`cut r`, from the token of `fv` itself and the precondition `Pre x a`; the call returns `fv` with
its token. -/
def fnCreate : CallSpec (FProp I B GF) (IName I) Exp Val where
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
def fnCall (k : Val) : CallSpec (FProp I B GF) (IName I) Exp Val where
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
def fnCreateOnce : CallSpec (FProp I B GF) (IName I) Exp Val where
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
def fnCallOnce : CallSpec (FProp I B GF) (IName I) Exp Val where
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
def fnCalls : CallSpec (FProp I B GF) (IName I) Exp Val :=
  fnCreate r γ Pre Post ∪ CallSpec.family (fun k => tok γ k) (fnCall r Pre Post) ∪
    (fnCreateOnce r γ Pre Post ∪ fnCallOnce r γ Pre Post)

/-- The interface of the table. -/
abbrev fnIface : FIface I B GF := (fnCalls r γ Pre Post).iface

variable {r γ Pre Post}

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of creation, unfolded. -/
theorem fnCreate_spec {W : Cfg I B GF → FProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I B GF} :
    (fnCreate r γ Pre Post).spec W E e Q = iprop(∃ (f y : Binder) (body : Exp) (x : Val),
      ⌜e = Exp.rec_ f y body⌝ ∗
      □ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
        W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
      (fnTok γ (Val.rec_ f y body) x -∗ Q (Val.rec_ f y body))) :=
  rfl

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- The call specification of a call, unfolded. -/
theorem fnCall_spec {k : Val} {W : Cfg I B GF → FProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I B GF} :
    (fnCall r Pre Post k).spec W E e Q = iprop(∃ fv x a : Val,
      ⌜k = hl_val((&fv, &x)) ∧ e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
      Pre x a ∗ ∀ v, Post x a v -∗ Q v) :=
  rfl

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of a one-shot creation, unfolded. -/
theorem fnCreateOnce_spec {W : Cfg I B GF → FProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I B GF} :
    (fnCreateOnce r γ Pre Post).spec W E e Q = iprop(∃ (f y : Binder) (body : Exp) (x : Val),
      ⌜e = Exp.rec_ f y body⌝ ∗
      (∀ a, Pre x a -∗ W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
      (∀ t, fnTokOnce γ (Val.rec_ f y body) x t -∗ fnTkt γ (Val.rec_ f y body) x t -∗
        Q (Val.rec_ f y body))) :=
  rfl

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of a one-shot call, unfolded. -/
theorem fnCallOnce_spec {W : Cfg I B GF → FProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I B GF} :
    (fnCallOnce r γ Pre Post).spec W E e Q = iprop(∃ fv x t a : Val,
      ⌜e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
      fnTokOnce γ fv x t ∗ fnTkt γ fv x t ∗ Pre x a ∗ ∀ v, Post x a v -∗ Q v) :=
  rfl

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of the table, unfolded. -/
theorem fnCalls_spec {W : Cfg I B GF → FProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I B GF} :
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
class TableFits (r : I) (Pre : Val → Val → FProp I B GF) (Post : Val → Val → Val → FProp I B GF) :
    Prop where
  /-- The preconditions fit at `r`. -/
  fits_pre : ∀ x a, Fits r (Pre x a)
  /-- The postconditions fit at `r`. -/
  fits_post : ∀ x a v, Fits r (Post x a v)

variable {r b : I} {γ : Nat} {Pre : Val → Val → FProp I B GF}
  {Post : Val → Val → Val → FProp I B GF}

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- A table that fits at `r` fits at every rank above `r`. -/
theorem TableFits.mono [h : TableFits r Pre Post] (hrb : r ≤ b) : TableFits b Pre Post :=
  ⟨fun x a => (h.fits_pre x a).mono hrb, fun x a v => (h.fits_post x a v).mono hrb⟩

omit [HeapIn Loc (Option Val) B] in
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

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- A call preserves fitting at every rank `b` from `r` on. -/
theorem fnCall_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) (k : Val) :
    (fnCall r Pre Post k).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCall_spec]
  exact Fits.exists fun _ => Fits.exists fun x => Fits.exists fun a => (fits_pure _ _).sep
    (((h.fits_pre x a).mono hrb).sep (Fits.forall fun v =>
      ((h.fits_post x a v).mono hrb).wand (hQ v)))

omit [HeapIn Loc (Option Val) B] in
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

omit [HeapIn Loc (Option Val) B] in
/-- A one-shot call preserves fitting at every rank `b` from `r` on. -/
theorem fnCallOnce_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) :
    (fnCallOnce r γ Pre Post).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCallOnce_spec]
  exact Fits.exists fun _ => Fits.exists fun x => Fits.exists fun _ => Fits.exists fun a =>
    (fits_pure _ _).sep ((fits_tok _ _ _).sep ((fits_tkt _ _ _).sep
      (((h.fits_pre x a).mono hrb).sep (Fits.forall fun v =>
        ((h.fits_post x a v).mono hrb).wand (hQ v)))))

omit [HeapIn Loc (Option Val) B] in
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

variable {r : I} {γ : Nat} {Pre : Val → Val → FProp I B GF} {Post : Val → Val → Val → FProp I B GF}
  {S : NSet (IName I)} {d : Label I B GF U → FProp I B GF} {J : FIface I B GF}
  [Iface.Sub (fnIface r γ Pre Post) J] {X : Cfg I B GF → FProp I B GF} {E : NSet (IName I)}
  {Φ : Val → FProp I B GF}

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

/-! ## The constant table -/

/-- The constant precondition `True`. -/
abbrev truePre : Val → Val → FProp I B GF := fun _ _ => iprop(True)

/-- The constant postcondition `True`. -/
abbrev truePost : Val → Val → Val → FProp I B GF := fun _ _ _ => iprop(True)

/-- The constant table fits at every rank. -/
instance tableFits_true (r : I) : TableFits r (truePre (I := I) (B := B) (GF := GF)) truePost :=
  ⟨fun _ _ => fits_true r, fun _ _ _ => fits_true r⟩

/-! ## A table of saved predicates: specifications chosen at run time

At the ranks `Nat`, in a world whose ghost state has saved predicates over values
(`[GhostIn (GNamed (Over NoLabels (SavedPredF Val))) GF]`, `NoStepIndex/Model/Saved/Saved.lean`).
A saved predicate is ghost state of its own, named by a rank and a ghost name. An entry is a
pair of such names of one rank `s`, encoded as a value (`encodeName`, injective); the saved
predicate named by the first holds the precondition, the one named by the second the
postcondition (over the pairs `(a, v)`), each the floor (`Model/Tower/Floor.lean`) at `s` of an
arbitrary predicate, with `s` below the level `r` of the table. A floor at `s` fits at `s`, so a
saved predicate of rank `s` holds it as a proposition of lower rank (a native label): the saved
predicates of the table need no signature of names, and they are read by `noLabelDec`. So the
entries of this one static table are arbitrary specifications, stored at a rank below `r`,
allocated at run time by a basic update. -/

section SavedTable

variable [GhostIn (GNamed (Over NoLabels (SavedPredF Val))) GF]

/-- An injective encoding of the names of saved predicates, a rank and a ghost name, as
values. -/
def encodeName (k : Nat × GName) : Val :=
  hl_val((&(Val.lit (.int k.1)), &(Val.lit (.int k.2))))

/-- The encoding of names is injective. -/
theorem encodeName_injective : Function.Injective encodeName := by
  intro k k' h
  simp only [encodeName, Val.pair.injEq, Val.lit.injEq, BaseLit.int.injEq, Int.ofNat_inj] at h
  exact Prod.ext h.1 h.2

/-- The entry of the pair of names `(k₁, k₂)`. -/
abbrev savedEntry (k₁ k₂ : Nat × GName) : Val := hl_val((&(encodeName k₁), &(encodeName k₂)))

/-- Two entries are equal only for equal names. -/
theorem savedEntry_inj {k₁ k₂ k₁' k₂' : Nat × GName}
    (h : savedEntry k₁ k₂ = savedEntry k₁' k₂') : k₁ = k₁' ∧ k₂ = k₂' := by
  simp only [savedEntry, Val.pair.injEq] at h
  exact ⟨encodeName_injective h.1, encodeName_injective h.2⟩

/-- The precondition of the table of saved predicates: the entry `x` names, by the rank `s` below
`r` and the ghost name `k₁`, the saved floor at `s` of a predicate `Φ`, and the floor of `Φ a`
holds. -/
def savedPre (r : Nat) (x a : Val) : FProp Nat B GF :=
  iprop(∃ (s : Nat) (k₁ k₂ : GName) (Φ : Val → FProp Nat B GF),
    ⌜s < r ∧ x = savedEntry (s, k₁) (s, k₂)⌝ ∗
      savedPred noLabelDec s k₁ (fun b => floor s (Φ b)) ∗ floor s (Φ a))

/-- The postcondition of the table of saved predicates: the entry `x` names, by the rank `s`
below `r` and the ghost name `k₂`, the saved floor at `s` of a predicate `Ψ`, and the floor of
`Ψ (a, v)` holds. -/
def savedPost (r : Nat) (x a v : Val) : FProp Nat B GF :=
  iprop(∃ (s : Nat) (k₁ k₂ : GName) (Ψ : Val → FProp Nat B GF),
    ⌜s < r ∧ x = savedEntry (s, k₁) (s, k₂)⌝ ∗
      savedPred noLabelDec s k₂ (fun b => floor s (Ψ b)) ∗ floor s (Ψ hl_val((&a, &v))))

/-- **The table of saved predicates fits at its level `r`**: a saved predicate of rank `s < r`
has rank `s + 1 ≤ r`, a floor at `s` rank `s`. -/
instance tableFits_saved (r : Nat) : TableFits r (savedPre (B := B) (GF := GF) r) (savedPost r) :=
  ⟨fun _ _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
      fits_pure_sep fun h => (HasRank.fits_of_le (Rank.succ_le_of_lt h.1)).sep
        (HasRank.fits_of_le (Rank.le_of_lt h.1)),
    fun _ _ _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
      fits_pure_sep fun h => (HasRank.fits_of_le (Rank.succ_le_of_lt h.1)).sep
        (HasRank.fits_of_le (Rank.le_of_lt h.1))⟩

variable {r s : Nat} {γ : Nat} {Φ Ψ : Val → FProp Nat B GF}

/-- **The call, with saved predicates**: against an ambient interface that contains the
interface of the table, at a mask that contains `cut r`, the application `fv a`, from the token of
`fv` at the entry of the names `(s, k₁)` and `(s, k₂)`, the saved floors at a rank `s` below `r`
of `Φ` at `k₁` and of `Ψ` at `k₂`, and the floor of `Φ a`, returns a value `v` with the floor of
`Ψ (a, v)`. -/
theorem pwp_fn_call_saved {S : NSet (IName Nat)} {d : Label Nat B GF U → FProp Nat B GF}
    {J : FIface Nat B GF} [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J]
    {X : Cfg Nat B GF → FProp Nat B GF} {E : NSet (IName Nat)} {Φ' : Val → FProp Nat B GF}
    {k₁ k₂ : GName} {fv a : Val} (hs : s < r) (hE : NSet.Subset (cut r) E) :
    iprop(fnTok γ fv (savedEntry (s, k₁) (s, k₂)) ∗
        savedPred noLabelDec s k₁ (fun b => floor s (Φ b)) ∗
        savedPred noLabelDec s k₂ (fun b => floor s (Ψ b)) ∗ floor s (Φ a) ∗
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
    obtain ⟨he₁, he₂⟩ := savedEntry_inj h.2
    cases he₁
    cases he₂
    ihave %he := savedPred_agree $$ [H2 H2']
    · isplitl
      · iexact H2
      · iexact H2'
    have he' : floor s (Ψ hl_val((&a, &v))) = floor s (Ψ' hl_val((&a, &v))) := congrFun he _
    iapply HΦ'
    rw [he']
    iexact HQ

/-- **Creation with a specification chosen at run time**: at the level `r`, against an ambient
interface that contains the interface of the table, at any mask, allocate two saved
predicates of a rank `s` below `r` by a basic update (`savedPred_alloc`): the floor at `s` of
`Φ`, the precondition, at a ghost name `k₁`, and that of `Ψ`, the postcondition, at a ghost name
`k₂`; then create the closure `rec f y := body` at the entry of the names `(s, k₁)` and
`(s, k₂)`. The client gives the body from the floor of `Φ a` to that of `Ψ (a, v)`,
persistently, and continues with the token and the two saved predicates. -/
theorem pwpAt_fn_create_saved [LabelGS Nat B GF U] {J : FIface Nat B GF}
    [Iface.Sub (fnIface r γ (savedPre r) (savedPost r)) J]
    {X : Cfg Nat B GF → FProp Nat B GF} {E : NSet (IName Nat)}
    {f y : Binder} {body : Exp} {Φ' : Val → FProp Nat B GF} (hs : s < r) :
    iprop(∀ (k₁ k₂ : GName), savedPred noLabelDec s k₁ (fun b => floor s (Φ b)) -∗
        savedPred noLabelDec s k₂ (fun b => floor s (Ψ b)) -∗
        (□ (∀ a, fnTok γ (Val.rec_ f y body) (savedEntry (s, k₁) (s, k₂)) -∗ floor s (Φ a) -∗
            pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a)
              (fun v => floor s (Ψ hl_val((&a, &v)))))) ∗
          (fnTok γ (Val.rec_ f y body) (savedEntry (s, k₁) (s, k₂)) -∗
            Φ' (Val.rec_ f y body))) ⊢
      pwpAt r J X E (Exp.rec_ f y body) Φ' := by
  iintro H
  imod savedPred_alloc (D := noLabelDec) (r := s) (Φ := fun b => floor s (Φ b))
    (fun _ => storable_of_fits fits_floor) with ⟨%k₁, #H1⟩
  imod savedPred_alloc (D := noLabelDec) (r := s) (Φ := fun b => floor s (Ψ b))
    (fun _ => storable_of_fits fits_floor) with ⟨%k₂, #H2⟩
  ihave ⟨#Hbody, HΦ'⟩ := H $$ %k₁ %k₂ H1 H2
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := savedPre r) (Post := savedPost r)
    (x := savedEntry (s, k₁) (s, k₂))
  isplitr [HΦ']
  · iintro !> %a #Htok HP
    rw [savedPre]
    icases HP with ⟨%s', %k₁', %k₂', %Φ'', %h, #H1', HP⟩
    obtain ⟨he₁, he₂⟩ := savedEntry_inj h.2
    cases he₁
    cases he₂
    ihave %he := savedPred_agree $$ [H1 H1']
    · isplitl
      · iexact H1
      · iexact H1'
    have he' : floor s (Φ a) = floor s (Φ'' a) := congrFun he _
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

end Closures
end NoStepIndex

end

end
