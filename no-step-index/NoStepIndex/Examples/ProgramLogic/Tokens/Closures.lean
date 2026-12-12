module

public import NoStepIndex.Examples.ProgramLogic.Tokens.ClosuresSpec
public import NoStepIndex.HeapLang.TokensAdequacy
public import NoStepIndex.Model.Tokens.InvFam

/-! # Closures: function specifications allocated at run time, with no later

In Iris a closure is specified by a nested triple `□ ∀ a, {P a} f a {Q a}`; stored in an
invariant (Landin's knot: `∃ f, l ↦ f ∗ □ {True} f () {True}`) it is impredicative, and the
later of the invariant guards it. Here the weakest precondition of a function, `pwpAt r J …`, has
the rank of its level `r` (`fits_pwpAt`), and an invariant that stores it has rank `r`; a function
that opens that invariant is verified above it. The closures get the treatment the invariants
have in Iris: one *static* interface, through which specifications of closures are allocated at
run time, as invariants are allocated through `wsat`.

The library is in two files. `Examples/ProgramLogic/Tokens/ClosuresSpec.lean` has the setting, the interface of a
table (`fnCalls`, `fnIface`), its fitting, the rules for clients and two tables (the constant
table and the table of saved predicates); this file, which imports it, has the master invariant
that implements the interface, linking and adequacy. The examples (recursion through the token, a
function written as a value, Landin's knot, counters) are in `Examples/ProgramLogic/Tokens/ClosuresClient.lean`.

**The design: a specification table** (`Examples/ProgramLogic/Tokens/ClosuresSpec.lean`). A development fixes a
table `Pre x a`, `Post x a v` over first-order entries `x`, fitting at a level `r`. Its interface
creates closures and calls them, and mentions no run-time handle: a created closure `fv` is known by
its token `fnTok γ fv x := tok γ (fv, x)`, base ghost state, persistent, of rank zero, storable
anywhere. The body of a function is proved once, persistently, at the level `r`, and may assume
the token of the function itself: a recursive call is a call of the table, through the token,
with no later and no Löb induction (`spin_spec`). A first-order invariant of rank zero can hold
"the cell `l` holds some function registered at the entry `x`" (`∃ f, l ↦ f ∗ fnTok γ f x`):
recursion through the store (Landin's knot, `knot_spec`) needs no invariant above rank zero.
One-shot entries, for bodies that own resources and run once, are created with a persistent token
`fnTokOnce γ fv x t` and an exclusive ticket `fnTkt γ fv x t`, both of rank zero, and called with
both.

**The implementation, stated once.** The master invariant `fnFam r M γ Pre Post J` (an invariant
family, `invFam`, `Model/Tokens/InvFam.lean`: names `nspace r M`, a handle of rank `Rank.succ r`)
holds, for each registered key, its slot `fnSlot k := fnBody k ∨ fnBodyOnce k`: for a persistent key
the body's judgment at the level `r` against the ambient interface `J`,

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
same β-step (`fnCreateOnce_implements`, `fnCallOnce_implements`): the caller's ticket goes into
the slot, the judgment comes out and runs. This is the kernel's store (`Kernel/Store.lean`: a slot
holds a record or a token, exchanged by exclusivity) with the master invariant as its memory. The
judgment fits at `r` whatever it owns (`fits_fnBodyOnce`): token and ticket of rank zero stand for
a body that closes over anything of the table's level (`Examples/ProgramLogic/Tokens/OneShot.lean`). Together:
`fn_implements` (`Implements.union_shared` of creation, `Implements.family` of the calls and the
two one-shot operations), for every composable ambient interface that preserves fitting at `r`.
Linking at a level `b > r`: `fn_link`, and `fn_link_alloc` from the authority of an empty
registry; at the base `FBase`, at the ranks `Nat`, from the empty heap: `fn_adequacy`.

| Iris | here |
|---|---|
| an invariant `inv N P`, all bodies in `wsat` | a token `fnTok γ f x`, all bodies in the master invariant `fnFam` |
| a nested triple `□ ∀ a, {P a} f a {Q a}`, under a later in an invariant | an entry `x` of the table and the token `fnTok γ f x` (rank zero) |
| Löb induction for a recursive function | the token of the function, given to its body |
| a saved predicate as the specification chosen at run time | an entry of the table of saved predicates (`savedPre`, `savedPost`) |
| Landin's knot: `∃ f, l ↦ f ∗ □ {True} f () {True}` | `∃ f, l ↦ f ∗ fnTok γ f #()`, an invariant of rank zero |
| a one-shot triple `{P a} f a {Q a}` that owns resources | a one-shot entry: `fnTokOnce γ f x t ∗ fnTkt γ f x t` (rank zero) |

## What is shown

* The master invariant (`fnBody`, `fnBodyOnce`, `fnSlot`, `fnFam`, `fits_fnBody`,
  `fits_fnBodyOnce`), the implementation (`fnCreate_implements`, `fnCall_implements`,
  `fnCreateOnce_implements`, `fnCallOnce_implements`, `fn_implements`), linking (`fn_link`,
  `fn_link_alloc`) at any base with a heap and a registry of values, and adequacy from the empty
  heap, at the base `FBase`, at the decoder of any instance (`fn_adequacy_of_invGS`) and in the
  world of invariants with no names (`fn_adequacy`).
* A table that does not start empty: functions written as values in the program text are
  registered when the table is linked, their bodies proved under the tokens of all of them
  (`fnBody_intro`, `fn_link_alloc_of`, `fn_adequacy_init`); one-shot entries too, with their
  tokens and tickets (`fnBodyOnce_intro`, `fn_link_alloc_once_of`, `fn_adequacy_once_init`), at no
  extra cost: the persistent versions are their instances with no one-shot key.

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
* Safety only: `pwp` is partial. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Closures
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The master invariant -/

section Master

variable [LabelGS I B GF U] (r : I) (γ : Nat) (Pre : Val → Val → FProp I B GF)
  (Post : Val → Val → Val → FProp I B GF) (J : FIface I B GF)

/-- The body of the registry key `k` against the ambient interface `J`: `k` is a closure
`fv = rec f y := body` with an entry `x`, and the body's judgment at the level `r`, at every
argument `a`, at the reduct of `fv a`, from the token of `k` and `Pre x a`, persistently. -/
def fnBody (k : Val) : FProp I B GF :=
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
def fnBodyOnce (k : Val) : FProp I B GF :=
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
abbrev fnSlot (k : Val) : FProp I B GF :=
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
def fnFam (r : I) (M : Name → Prop) (γ : Nat) (Pre : Val → Val → FProp I B GF)
    (Post : Val → Val → Val → FProp I B GF) (J : FIface I B GF) [J.FitsAt r]
    [TableFits r Pre Post] : FProp I B GF :=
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

variable [LabelGS I B GF U] {r : I} {γ : Nat} {Pre : Val → Val → FProp I B GF}
  {Post : Val → Val → Val → FProp I B GF} {M : Name → Prop} {J J' : FIface I B GF}

omit [TokenIn Val B] in
/-- **The β-step of a call, into the linked family**: the step of `fv a`, for the closure
`fv = rec f y := body`, is taken for real (`pwp_pure_step_coind`), and the body's judgment for the
reduct, at the level `r`, raised to the mask of the call (`gwp_mask_mono`) and with the
postcondition of the call (`pwp_wand`), is handed to the linked family (`linked_intro`). The
calls of persistent and of one-shot entries end with it (`fnCall_implements`,
`fnCallOnce_implements`). -/
theorem fn_beta_linked {T E : NSet (IName I)} {R : FProp I B GF} {f y : Binder} {body : Exp}
    {a : Val} {Ψ Q : Val → FProp I B GF} (hrE : NSet.Subset (cut r) E) (hE : NSet.Subset T E) :
    iprop(R ∗ pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) Ψ ∗
        (∀ v, Ψ v -∗ Q v)) ⊢
      pwp (NSet.union (cut r) T) (dec LabelGS.interp) J' (linked (cut r) (dec LabelGS.interp) J T R) E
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
    (fnCall r Pre Post k).Implements (cut r) (dec LabelGS.interp) J T₀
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
  imod invFam_register (D := LabelGS.interp) hNS hNE hl_val((&(Val.rec_ f y body), &x))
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
  imod invFam_register_fresh (D := LabelGS.interp) (P := fnSlot r γ Pre Post J)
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
    iprop(fnFam r M γ Pre Post J ∗ tok γ k) ⊢ fupd (NSet.union (cut r) T) (dec LabelGS.interp) E E
      iprop(tok γ k ∗ (fnBody r γ Pre Post J k ∨ ⌜∃ fv x t, k = onceKey fv x t⌝)) := by
  rw [fnFam_eq]
  iintro ⟨#Hfam, #Htok⟩
  imod invFam_acc (D := LabelGS.interp) (γ := γ) (P := fnSlot r γ Pre Post J) (h := k)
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
  imod invFam_acc (D := LabelGS.interp) (γ := γ) (P := fnSlot r γ Pre Post J)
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

variable [LabelGS I B GF U] {r b : I} {γ : Nat} {Pre : Val → Val → FProp I B GF}
  {Post : Val → Val → Val → FProp I B GF} {M : Name → Prop} {X : Cfg I B GF → FProp I B GF}
  {e : Exp} {Φ : Val → FProp I B GF}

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
    (hM : NSet.Infinite M) :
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
    (hM : NSet.Infinite M) (ks os : List Val) (hos : os.Nodup) :
    iprop(tokAuth γ ([] : List Val) ∗
        (([∗list] k ∈ ks, tok γ k) -∗ ([∗list] o ∈ os, tok γ o ∗ tkt γ o) -∗
          ([∗list] k ∈ ks, fnBody r γ Pre Post (fnIface r γ Pre Post) k) ∗
            ([∗list] o ∈ os, fnBodyOnce r γ Pre Post (fnIface r γ Pre Post) o) ∗
            pwpAt r (fnIface r γ Pre Post) ⊥ (cut r) e Φ)) ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  have halloc₁ := TicketG.tokAuth_alloc_tkt_list (PROP := FProp I B GF) (γ := γ) (hs := []) os hos
    (fun _ _ hm => nomatch hm)
  have halloc₂ := TokenG.tokAuth_alloc_list (PROP := FProp I B GF) (γ := γ) (hs := os ++ []) ks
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
    (hM : NSet.Infinite M) (ks : List Val) :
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

/-! ## Adequacy -/

section Adequacy

/-- **Adequacy for the clients of a table, with persistent and one-shot functions registered from
the start.** At the base `FBase`, at the ranks `Nat`, in any world with invariants over names `U`,
at the stratified interpretation of the instance `LabelGS`: under the tokens of a list `ks` of
persistent keys and the tokens and tickets of a list `os` of distinct one-shot keys, the bodies of
these keys (`fnBody_intro`, `fnBodyOnce_intro`) and a client at a level `r` against the interface of
a table that fits at `r` (registry `0`), with a pure postcondition `φ`. Run from the empty heap, no
thread of any reachable configuration is stuck, and a value returned by the main thread satisfies
`φ`. The run starts from the authority of the empty heap and the free registries, from which the
registry `0` is taken (`pwpAt_adequacy_tokAuth`); the keys are registered and the master invariant
allocated at the level `r + 1` (`fn_link_alloc_once_of`). -/
theorem fn_adequacy_once_init {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
    [InvIn GF U] [LabelGS Nat FBase GF U] {r : Nat} (Pre : Val → Val → FProp Nat FBase GF)
    (Post : Val → Val → Val → FProp Nat FBase GF) [TableFits r Pre Post]
    (ks os : List Val) (hos : os.Nodup) {e : Exp} {φ : Val → Prop}
    (h : iprop(([∗list] k ∈ ks, (tok 0 k : FProp Nat FBase GF)) ∗
        [∗list] o ∈ os, tok 0 o ∗ tkt 0 o) ⊢
      ([∗list] k ∈ ks, fnBody r 0 Pre Post (fnIface r 0 Pre Post) k) ∗
        ([∗list] o ∈ os, fnBodyOnce r 0 Pre Post (fnIface r 0 Pre Post) o) ∗
        pwpAt r (fnIface r 0 Pre Post) ⊥ (cut r) e (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) := by
  refine pwpAt_adequacy_tokAuth (G := RegCam Val) (GF := GF) (b := r + 1) ?_ es' σ' hsteps
  iintro Hauth
  iapply fn_link_alloc_once_of (γ := 0) (Pre := Pre) (Post := Post) (M := fun _ => True)
    (Nat.lt_succ_self r) NSet.infinite_univ ks os hos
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
theorem fn_adequacy_init {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
    [InvIn GF U] [LabelGS Nat FBase GF U] {r : Nat} (Pre : Val → Val → FProp Nat FBase GF)
    (Post : Val → Val → Val → FProp Nat FBase GF) [TableFits r Pre Post]
    (ks : List Val) {e : Exp} {φ : Val → Prop}
    (h : ([∗list] k ∈ ks, (tok 0 k : FProp Nat FBase GF)) ⊢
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
theorem fn_adequacy_of_invGS {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
    [InvIn GF U] [LabelGS Nat FBase GF U] {r : Nat} (Pre : Val → Val → FProp Nat FBase GF)
    (Post : Val → Val → Val → FProp Nat FBase GF) [TableFits r Pre Post]
    {e : Exp} {φ : Val → Prop}
    (h : ⊢ pwpAt r (fnIface r 0 Pre Post) ⊥ (cut r) e (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  fn_adequacy_init Pre Post [] (BigSepL.bigSepL_nil.1.trans
    (h.trans (emp_sep.2.trans (sep_mono_left BigSepL.bigSepL_nil.2)))) es' σ' hsteps

/-- **Adequacy for the clients of a table.** At the base `FBase`, at the ranks `Nat`, in the world
of invariants with no names (`Over NoLabels RegF`), a client at a level `r` against the interface of
a table that fits at `r` (registry `0`), proved for every instance `LabelGS`, with a pure
postcondition `φ`, run from the empty heap: no thread of any reachable configuration is stuck, and a
value returned by the main thread satisfies `φ` (`fn_adequacy_of_invGS` at the interpretation
`noLabelDec`). -/
theorem fn_adequacy {r : Nat} (Pre : Val → Val → FProp Nat FBase (Over NoLabels RegF))
    (Post : Val → Val → Val → FProp Nat FBase (Over NoLabels RegF)) [TableFits r Pre Post] {e : Exp}
    {φ : Val → Prop}
    (h : ∀ [LabelGS Nat FBase (Over NoLabels RegF) NoLabels],
      ⊢ pwpAt r (fnIface r 0 Pre Post) ⊥ (cut r) e (fun v => iprop(⌜φ v⌝)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v) :=
  letI : LabelGS Nat FBase (Over NoLabels RegF) NoLabels :=
    ⟨noLabelDec (GF := Over NoLabels RegF)⟩
  fn_adequacy_of_invGS Pre Post h es' σ' hsteps

end Adequacy

end Closures
end NoStepIndex

end

end
