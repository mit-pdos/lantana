import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueCode
import NoStepIndex.ProgramLogic.Level.Compose

/-! # A spin lock as a first-order library

A test of the composition layer (`NoStepIndex/ProgramLogic/Judgment/Compose.lean`,
`NoStepIndex/ProgramLogic/Level/Compose.lean`, and its form with levels,
`NoStepIndex/ProgramLogic/Level/Level.lean`) with a library whose call specification is *first order*: it
takes no callback, so it passes through the link of any other library untouched
(`CallSpec.Implements.pass`).

**The library.** A spin lock that protects a resource `P` (HeapLang; the lock is a cell):

    newLock := λ _, ref #false
    acquire := rec loop l := if xchg(l, #true) then loop l else #()
    release := λ l, l ← #false

(`newLockV`, and `acquireV`, `releaseV` of `Examples/ProgramLogic/Library/TaskQueueCode.lean`.)

**The setting** is that of `Examples/ProgramLogic/Library/TaskQueueCode.lean`: the propositions
`QProp I B GF` over any base `B` that has a heap. The closed-world statement fixes the base
`QBase`.

**The interface.** The call specification `lockCalls l P` of a lock value `l`:

    acquire l   at any mask,                 returns `#()` with `P`
    release l   at any mask, takes `P`,      returns `#()`

It does not read the family of weakest preconditions (`CallSpec.FirstOrder`), so it frames
persistent propositions (`CallSpec.PersFrame`, by `CallSpec.persFrame_of_firstOrder`, checked
next to the definition); it is monotone in the mask, and it preserves fitting at every rank at
which `P` fits (`lockCalls_fitsAt`), so a weakest precondition against it can be stored in an
invariant (`fits_pwp_lockIface`). The rules of `acquire` and `release` hold for a callable lock
(`gwp_acquire`, `gwp_release`, from `CallSpec.Callable`), at all hypotheses: against any
interface that contains `lockIface l P` (`pwp_acquire`, `pwp_release`), over any domain, or from
the handle of the lock (`Lock.callable`), with no interface and no link.

**The implementation.** The lock invariant `isLock r N l P`: the value `l` is a cell `#c` with an
invariant of rank `r` in the namespace `N` whose body is `c ↦ #true ∨ (c ↦ #false ∗ P)` (`P` has
rank `r`). The cell is allocated by a program (`newLock_spec`) and the invariant by a ghost step
(`isLock_alloc`), so the invariant can be allocated once all the components of a program exist.
The closed specifications `acquire_spec`, `release_spec` hold over every domain and at every mask
that contain the names of the invariant; each call of `lockCalls l P` is then a closed program
(`Lock.call`), and these are an implementation by the layer (`Lock.implements`, by
`CallSpec.Implements.of_closed`) and the lock's operations, callable by its handle
(`Lock.callable`, by `CallSpec.Callable.of_closed`). The task queue of
`Examples/ProgramLogic/Library/TaskQueue.lean` is built on this library: its content is the resource of a lock,
and its operations are proved once from a callable lock.

**Accessors.** The proofs of `acquire` and `release` open the lock invariant and nothing else,
so they are proved once, for every *accessor* of the lock (`Lock.Access S d T c P R`: at every
mask that contains the names `T`, the persistent handle `R` opens the body of the lock invariant
over the cell `c`, over the domain `S` at the decoder `d`, and the body closes it):
`Access.acquire_spec`, `Access.release_spec`, `Access.call`, `Access.callable`. The statements
above are their instances at the invariant of the lock (`Access.of_invP`). Another instance is
the invariant of a name `u` of the signature, at a decoder that reads `u` as the body of the
lock invariant (`Access.of_invU`, allocated by `lockInvU_alloc`): the task queue of
`Examples/ProgramLogic/Library/TaskQueueKnown.lean` uses it at the decoders of the global
knowledges of a family of claims, with no second proof of the lock.

| Accessor | Handle | Decoder | Names |
|---|---|---|---|
| `Access.of_invP` | `invP N (lockBody c P)` | `dec D`, any `D` | `nspace r N` |
| `Access.of_invU` | `invU N r u` | any `d` with `d ⟨r, .inr u⟩ = lockBody c P` | `nspace r N` |

**The tests.**

* A client `incr` (acquire; read the counter cell, write it plus one; release), verified against
  any interface that contains the lock's (`pwp_incr`), and a program `main` that allocates the
  counter and the lock and runs `incr` in two forked threads and twice in sequence. The client part
  of `main` (`clientE`) is verified at a small level `r₀` against `lockIface l P`
  (`client_spec`), lifted to the rank `r` of the lock (`pwpAt_mono`) and linked with the lock
  (`CallSpec.pwpAt_link`) into a closed program at every level `b` above `r`
  (`client_linked`). `Lock.client_safe` (`pwpAt_adequacy_noLabels (GF := Over NoLabels RegF)`,
  from the empty heap, at the base `QBase`, at the ranks `Nat` with `r₀ = 0`, `r = 1` and the level
  `2`): no thread of a reachable configuration is stuck, and a value returned by the main thread
  is `#()`. The rank `r` of the lock is chosen above the rank found for the counter's resource,
  which is given at `r` by a local instance (`main_spec`).
* Linking at the same level: a lock of rank `r < b` has its names in the cut at `b` already, and a
  client at the level `b` against the lock's interface is linked with it into a closed program at
  the level `b` itself (`link_same_world`, by `CallSpec.pwpAt_link_same_level`;
  `client_same_world`); the main program, which allocates the lock invariant at the level `b`, is
  a closed program at `b` (`main_spec_same_world`).
* The pass-through: for every other call specification `C₁` with an implementation for clients
  against `C₁ ∪ lockCalls l P`, the calls of the lock stay in the residual interface
  (`Lock.pass`, `CallSpec.pwp_link_residual`), and the lock is linked afterwards
  (`Lock.pass_link`).

Safety only (partial `pwp`): `acquire` may spin for ever. -/

noncomputable section

namespace NoStepIndex
namespace Lock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV)

universe u

/-! ## Programs -/

/-- Allocate a lock: a fresh cell holding `#false` (free). -/
def newLockV : Val := hl_val(λ _, ref(#false))

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]

/-! ## The call specification of the lock -/

/-- The call specification of the lock `l` protecting `P`: `acquire l`, at any mask, returns
`#()` with `P`; `release l`, at any mask, takes `P` and returns `#()`. It does not read the
family of weakest preconditions. -/
def lockCalls (l : Val) (P : QProp I B GF) : CallSpec (QProp I B GF) (IName I) Exp Val where
  spec _ _ e Q := iprop(
    (⌜e = hl(v(&acquireV) v(&l))⌝ ∗ (P -∗ Q hl_val(#()))) ∨
    (⌜e = hl(v(&releaseV) v(&l))⌝ ∗ P ∗ Q hl_val(#())))
  mono _ _ _ _ _ _ := .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨(⟨%h, HP⟩ | ⟨%h, HP, HQ⟩), HQQ⟩
    · ileft
      isplitr
      · ipureintro; exact h
      · iintro HP'
        iapply HQQ
        iapply HP $$ HP'
    · iright
      isplitr
      · ipureintro; exact h
      isplitl [HP]
      · iexact HP
      · iapply HQQ $$ HQ
  not_value := by
    intro W E e Q
    iintro (⟨%h, -⟩ | ⟨%h, -⟩)
    · ipureintro; rw [h]; rfl
    · ipureintro; rw [h]; rfl
  mask_mono _ _ _ _ _ _ := .rfl

variable {l : Val} {P : QProp I B GF}

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of the lock, unfolded. -/
theorem lockCalls_spec {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → QProp I B GF} :
    (lockCalls l P).spec W E e Q = iprop(
      (⌜e = hl(v(&acquireV) v(&l))⌝ ∗ (P -∗ Q hl_val(#()))) ∨
      (⌜e = hl(v(&releaseV) v(&l))⌝ ∗ P ∗ Q hl_val(#()))) :=
  rfl

/-- The call specification of the lock is first order: it takes no callback. -/
instance firstOrder_lockCalls : (lockCalls l P).FirstOrder :=
  ⟨fun _ _ _ _ _ => .rfl⟩

/-- The call specification of the lock frames persistent propositions, as every first-order
specification does (`CallSpec.persFrame_of_firstOrder`), and so does its interface. -/
example : (lockCalls l P).PersFrame ∧ (lockCalls l P).iface.PersFrame :=
  ⟨inferInstance, inferInstance⟩

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of the lock preserves fitting at every rank at which `P` fits. -/
theorem lockCalls_fitsAt {b : I} (hP : Fits b P) : (lockCalls l P).FitsAt b :=
  ⟨fun _ _ _ _ _ _ hQ =>
    ((fits_pure _ _).sep (hP.wand (hQ _))).or ((fits_pure _ _).sep (hP.sep (hQ _)))⟩

/-- The call specification of the lock preserves fitting at the rank found for `P`. -/
instance fitsAt_lockCalls {b : I} [HasRank P b] : (lockCalls l P).FitsAt b :=
  lockCalls_fitsAt HasRank.fits

/-- The interface of the lock `l` protecting `P`: its calls, in any evaluation context. -/
abbrev lockIface (l : Val) (P : QProp I B GF) : Iface (QProp I B GF) (IName I) Exp Val :=
  (lockCalls l P).iface

/-- A judgment at the level `b` against the interface of a lock whose resource fits at `b`, with a
mask below `b` and a postcondition that fits at `b`, fits at `b`: it can be stored in an
invariant of rank `b` (`fits_pwpAt`, with `lockCalls_fitsAt`). -/
theorem fits_pwp_lockIface [LabelGS I B GF U] {b : I} (hP : Fits b P) {E : NSet (IName I)}
    {e : Exp} {Φ : Val → QProp I B GF} (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (pwpAt b (lockIface l P) ⊥ E e Φ) :=
  haveI := lockCalls_fitsAt (l := l) hP
  fits_pwpAt (fun σ => fits_heapInterp b (heapOf σ)) (fun _ => fits_true b) hE hΦ

/-! ## The rules for clients -/

section Client

variable {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF}
  {J : Iface (QProp I B GF) (IName I) Exp Val} {X Y : Cfg I B GF → QProp I B GF}
  {E T : NSet (IName I)} {R : QProp I B GF} {Φ : Val → QProp I B GF}

/-- The rule of `acquire` for a callable lock (`CallSpec.Callable`: through an interface that
contains the lock's, or by the handle of the lock, `Lock.callable`), over every domain, against
every interface, at every mask that contains the names `T` and at all hypotheses: from the handle
`R`, the call returns `#()` with `P`. -/
theorem gwp_acquire (h : (lockCalls l P).Callable S d J T R) (hE : NSet.Subset T E) :
    iprop(R ∗ (P -∗ Φ hl_val(#()))) ⊢ gwp S d J X Y E hl(v(&acquireV) v(&l)) Φ := by
  refine Entails.trans ?_ (h X Y E _ Φ hE)
  rw [lockCalls_spec]
  iintro ⟨HR, H⟩
  isplitl [HR]
  · iexact HR
  ileft
  isplitr
  · ipureintro; rfl
  · iexact H

/-- The rule of `release` for a callable lock, over every domain, against every interface, at
every mask that contains the names `T` and at all hypotheses: from the handle `R`, the call takes
`P` and returns `#()`. -/
theorem gwp_release (h : (lockCalls l P).Callable S d J T R) (hE : NSet.Subset T E) :
    iprop(R ∗ P ∗ Φ hl_val(#())) ⊢ gwp S d J X Y E hl(v(&releaseV) v(&l)) Φ := by
  refine Entails.trans ?_ (h X Y E _ Φ hE)
  rw [lockCalls_spec]
  iintro ⟨HR, HP, HΦ⟩
  isplitl [HR]
  · iexact HR
  iright
  isplitr
  · ipureintro; rfl
  isplitl [HP]
  · iexact HP
  · iexact HΦ

/-- The rule of `acquire` for the clients of the lock, against every interface that contains the
lock's, over every domain, at every mask and every coinduction hypothesis: the call returns
`#()` with `P` (`gwp_acquire`, by `CallSpec.Callable.of_sub`). -/
theorem pwp_acquire [Iface.Sub (lockIface l P) J] :
    iprop(P -∗ Φ hl_val(#())) ⊢ pwp S d J X E hl(v(&acquireV) v(&l)) Φ :=
  emp_sep.2.trans (gwp_acquire CallSpec.Callable.of_sub (NSet.Subset.refl E))

/-- The rule of `release` for the clients of the lock, against every interface that contains the
lock's, over every domain, at every mask and every coinduction hypothesis: the call takes `P` and
returns `#()` (`gwp_release`, by `CallSpec.Callable.of_sub`). -/
theorem pwp_release [Iface.Sub (lockIface l P) J] :
    iprop(P ∗ Φ hl_val(#())) ⊢ pwp S d J X E hl(v(&releaseV) v(&l)) Φ :=
  emp_sep.2.trans (gwp_release CallSpec.Callable.of_sub (NSet.Subset.refl E))

end Client

/-! ## The lock invariant -/

section Inv

variable {r : I}

/-- The body of the lock invariant over the cell `c`: the lock is taken, or it is free and holds
`P`. -/
def lockBody (c : Loc) (P : QProp I B GF) : QProp I B GF :=
  iprop(c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P))

/-- The body of the lock invariant fits at every rank at which `P` fits. -/
theorem fits_lockBody (hP : Fits r P) (c : Loc) : Fits r (lockBody c P) :=
  (fits_pointsTo r c _).or ((fits_pointsTo r c _).sep hP)

/-- The rank of the body of the lock invariant is the rank found for `P`. -/
instance hasRank_lockBody [HasRank P r] (c : Loc) : HasRank (lockBody c P) r :=
  ⟨fits_lockBody HasRank.fits c⟩

/-- The lock `l` of rank `r` in the namespace `N`, protecting `P` (of rank `r`): `l` is a cell
`#c` with the lock invariant over `c`. Persistent, of rank `Rank.succ r`. -/
abbrev isLock (r : I) (N : Name → Prop) (l : Val) (P : QProp I B GF) [HasRank P r] : QProp I B GF :=
  iprop(∃ c : Loc, ⌜l = hl_val(#c)⌝ ∗ invP N (lockBody c P))

end Inv

/-! ## Opening the lock invariant: accessors

The proofs of `acquire` and `release` use the lock invariant only through an *accessor*
(`Lock.Access`): a persistent handle `R` that opens the body of the lock invariant over a cell
`c`, at every mask that contains the names `T`, and closes it. They are proved once, for every
accessor, over its domain `S` and at its decoder `d`, against the empty interface
(`Access.acquire_spec`, `Access.release_spec`, `Access.call`, `Access.callable`). -/

section Accessor

/-- An *accessor* of the lock over the cell `c` protecting `P`, over the domain `S` at the decoder
`d`, with the names `T` and the handle `R`: at every mask `E` that contains `T`, `R` opens the body
of the lock invariant over `c` (`lockBody c P`, unfolded), and the body closes it. -/
structure Access (S : NSet (IName I)) (d : Label I B GF U → QProp I B GF) (T : NSet (IName I))
    (c : Loc) (P R : QProp I B GF) : Prop where
  /-- Opening the lock invariant at a mask that contains the names `T`, and closing it. -/
  acc : ∀ {E : NSet (IName I)}, NSet.Subset T E → R ⊢ fupd S d E (NSet.diff E T)
    iprop((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) ∗
      ((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) -∗ fupd S d (NSet.diff E T) E emp))

/-- The coinduction hypothesis of `acquire` on the cell `c`: its call at the mask `E`, with the
handle `R` of the lock. -/
abbrev acquireHyp (E : NSet (IName I)) (R : QProp I B GF) (c : Loc) (P : QProp I B GF) :
    Cfg I B GF → QProp I B GF := fun a =>
  iprop(⌜a = (E, hl(v(&acquireV) #c), fun v => iprop(⌜v = hl_val(#())⌝ ∗ P))⌝ ∗ R)

namespace Access

variable {S E T : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {c : Loc}
  {R : QProp I B GF} [Persistent R]

/-- One round of `acquire` by an accessor, at a mask `E` that contains its names: exchange
`#true` into the lock; with `#true` out, call `acquire` again (the hypothesis, after the step of
the `if`); with `#false` out, `P` is taken. -/
theorem acquireHyp_pwp (h : Access S d T c P R) (hE : NSet.Subset T E) (a : Cfg I B GF) :
    acquireHyp E R c P a ⊢ pwp S d ∅ (acquireHyp E R c P) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #HR⟩
  subst ha
  hl_rec
  hl_bind
  imod h.acc hE $$ HR with ⟨(Hc | ⟨Hc, HP⟩), Hclose⟩
  · iapply gwp_xchg $$ Hc
    iintro Hc
    imod Hclose $$ [Hc]
    · ileft; iexact Hc
    imodintro
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact HR
  · iapply gwp_xchg $$ Hc
    iintro Hc
    imod Hclose $$ [Hc]
    · ileft; iexact Hc
    imodintro
    hl_pures
    hl_value
    isplitr
    · ipureintro; rfl
    · iexact HP

/-- `acquire` by an accessor, at every mask that contains its names: it spins until the lock is
free and then returns `#()` with `P` (parameterized coinduction, at its call). -/
theorem acquire_spec (h : Access S d T c P R) (hE : NSet.Subset T E) :
    R ⊢ pwp S d ∅ ⊥ E hl(v(&acquireV) #c) (fun v => iprop(⌜v = hl_val(#())⌝ ∗ P)) := by
  iintro #HR
  iapply pwp_pcoind (h.acquireHyp_pwp hE)
  isplitr
  · ipureintro; rfl
  · iexact HR

/-- `release` by an accessor, at every mask that contains its names: it puts `P` back and frees
the lock. -/
theorem release_spec (h : Access S d T c P R) (hE : NSet.Subset T E) :
    R ⊢ P -∗ pwp S d ∅ ⊥ E hl(v(&releaseV) #c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #HR HP
  hl_rec
  imod h.acc hE $$ HR with ⟨(Hc | ⟨Hc, -⟩), Hclose⟩
  · iapply gwp_store $$ Hc
    iintro Hc
    imod Hclose $$ [Hc HP]
    · iright
      isplitl [Hc]
      · iexact Hc
      · iexact HP
    imodintro
    ipureintro; rfl
  · iapply gwp_store $$ Hc
    iintro Hc
    imod Hclose $$ [Hc HP]
    · iright
      isplitl [Hc]
      · iexact Hc
      · iexact HP
    imodintro
    ipureintro; rfl

/-- Every call of the lock `#c`, at any mask, by an accessor, is a closed program over the domain
of the accessor and at every mask `E` that contains its names: `acquire_spec` or
`release_spec`. -/
theorem call (h : Access S d T c P R) (hE : NSet.Subset T E)
    {W : Cfg I B GF → QProp I B GF} {E₀ : NSet (IName I)} {e : Exp} {Q : Val → QProp I B GF} :
    R ∗ (lockCalls hl_val(#c) P).spec W E₀ e Q ⊢ pwp S d ∅ ⊥ E e Q := by
  rw [lockCalls_spec]
  iintro ⟨#HR, (⟨%he, HQ⟩ | ⟨%he, HP, HQ⟩)⟩
  · subst he
    iapply pwp_wand
    isplitl []
    · iapply h.acquire_spec hE $$ HR
    · iintro %v ⟨%hv, HP⟩
      subst hv
      iapply HQ $$ HP
  · subst he
    iapply pwp_wand
    isplitl [HP]
    · iapply h.release_spec hE $$ HR HP
    · iintro %v %hv
      subst hv
      iexact HQ

/-- **The lock, by an accessor.** The calls of the lock `#c` are callable over the domain of the
accessor, against every interface, at the masks that contain its names, from its handle
(`Access.call`, by `CallSpec.Callable.of_closed`): code that holds the handle calls the lock with
no interface and no link (`gwp_acquire`, `gwp_release`). -/
theorem callable (h : Access S d T c P R) {J : Iface (QProp I B GF) (IName I) Exp Val} :
    (lockCalls hl_val(#c) P).Callable S d J T R :=
  CallSpec.Callable.of_closed fun _ _ _ _ hE => h.call hE

end Access

end Accessor

/-! ## The implementation

Over any domain `S` and at any mask `E` that contain the names of the lock invariant, against
the empty interface: the lock invariant is an accessor (`Access.of_invP`), and the calls of the
lock are those of the accessor. -/

section Impl

variable {S E : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → QProp I B GF} {r : I}
  {N : Name → Prop} {c : Loc} [HasRank P r]

/-- Allocation of the lock invariant over the cell `c`, from its body. -/
theorem lockInv_alloc (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    iprop(c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) ⊢
      fupd S (dec D) E E (invP N (lockBody c P)) :=
  invP_alloc (D := D) (P := lockBody c P) hN hNS

/-- The accessor of the lock invariant at a mask `E` that contains its names: opening yields the
body, with no later. -/
theorem lockInv_acc (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    invP N (lockBody c P) ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) ∗
        ((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) -∗
          fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  invP_acc (D := D) (P := lockBody c P) hNS hNE

/-- The lock invariant over the cell `c`, with its native body, is an accessor of the lock over
every domain that contains its names (`lockInv_acc`). -/
theorem Access.of_invP (hNS : NSet.Subset (nspace r N) S) :
    Access S (dec D) (nspace r N) c P (invP N (lockBody c P)) :=
  ⟨fun hNE => lockInv_acc hNS hNE⟩

/-- Creating a lock, physically: `newLock #()` returns a fresh cell holding `#false`. Over every
domain, against every interface, at every mask and every coinduction hypothesis. -/
theorem newLock_spec {d : Label I B GF U → QProp I B GF}
    {J : Iface (QProp I B GF) (IName I) Exp Val} {X : Cfg I B GF → QProp I B GF}
    {Φ : Val → QProp I B GF} :
    iprop(∀ c : Loc, c ↦ hl_val(#false) -∗ Φ hl_val(#c)) ⊢
      pwp S d J X E hl(v(&newLockV) #()) Φ := by
  iintro HΦ
  hl_rec
  iapply gwp_alloc
  iexact HΦ

/-- Creating a lock, the ghost step: the free cell `c` and the resource `P` give the lock `#c`
of rank `r` in the namespace `N`. It may come after all the components of a program exist. -/
theorem isLock_alloc (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    iprop(c ↦ hl_val(#false) ∗ P) ⊢ fupd S (dec D) E E (isLock r N hl_val(#c) P) := by
  iintro ⟨Hc, HP⟩
  imod lockInv_alloc (D := D) (E := E) (c := c) (P := P) hN hNS $$ [Hc HP] with #Hinv
  · iright
    isplitl [Hc]
    · iexact Hc
    · iexact HP
  imodintro
  iexists c
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- `acquire` spins until the lock is free and then returns `#()` with `P` (`Access.acquire_spec`,
by the lock invariant, `Access.of_invP`). -/
theorem acquire_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    isLock r N l P ⊢ pwp S (dec D) ∅ ⊥ E hl(v(&acquireV) v(&l))
      (fun v => iprop(⌜v = hl_val(#())⌝ ∗ P)) := by
  iintro ⟨%c, %hl, #Hinv⟩
  subst hl
  iapply (Access.of_invP (D := D) (r := r) (N := N) hNS).acquire_spec hNE $$ Hinv

/-- `release` puts `P` back and frees the lock (`Access.release_spec`, by the lock invariant). -/
theorem release_spec (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    isLock r N l P ⊢ P -∗
      pwp S (dec D) ∅ ⊥ E hl(v(&releaseV) v(&l)) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro ⟨%c, %hl, #Hinv⟩ HP
  subst hl
  iapply (Access.of_invP (D := D) (r := r) (N := N) hNS).release_spec hNE $$ Hinv HP

/-- Every call of the lock, at any mask, with the handle of the lock, is a closed program over
every domain `S` and at every mask `E` that contain the names of the lock invariant (`Access.call`,
by the lock invariant). -/
theorem call (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    {W : Cfg I B GF → QProp I B GF} {E₀ : NSet (IName I)} {e : Exp} {Q : Val → QProp I B GF} :
    isLock r N l P ∗ (lockCalls l P).spec W E₀ e Q ⊢ pwp S (dec D) ∅ ⊥ E e Q := by
  iintro ⟨⟨%c, %hl, #Hinv⟩, H⟩
  subst hl
  iapply (Access.of_invP (D := D) (r := r) (N := N) (c := c) (P := P) hNS).call hNE
  isplitl []
  · iexact Hinv
  · iexact H

/-- **The implementation.** The handle of the lock implements its calls, with the names of the
lock invariant, for clients over every domain `S` against every interface `J`, against every
residual interface `J'`. -/
theorem implements {J J' : Iface (QProp I B GF) (IName I) Exp Val} :
    (lockCalls l P).Implements S (dec D) J (nspace r N) (isLock r N l P) J' :=
  CallSpec.Implements.of_closed fun _ _ _ hE => call (NSet.subset_union_right _ _) hE

/-- **The lock, by its handle.** Over every domain that contains the names of the lock invariant,
the calls of the lock are callable against every interface, at the masks that contain those
names, from the handle of the lock (`Lock.call`): code that holds the handle calls the lock with
no interface and no link (`gwp_acquire`, `gwp_release`). -/
theorem callable {J : Iface (QProp I B GF) (IName I) Exp Val}
    (hNS : NSet.Subset (nspace r N) S) :
    (lockCalls l P).Callable S (dec D) J (nspace r N) (isLock r N l P) :=
  CallSpec.Callable.of_closed fun _ _ _ _ hE => call hNS hE

end Impl

/-! ## A lock in the invariant of a name

The lock invariant may also be the invariant of a name `u` of the signature, at any decoder `d`
that reads `u` as the body of the lock invariant (`d ⟨r, .inr u⟩ = lockBody c P`): its handle
`invU N r u` is then an accessor (`Access.of_invU`), so the lock is callable by it
(`Access.callable`), and it is allocated from the free cell and `P` (`lockInvU_alloc`). The
decoder need not be that of a development: the task queue of
`Examples/ProgramLogic/Library/TaskQueueKnown.lean` uses the decoders at the global knowledges
of a family of claims, at each of which the body of its lock invariant reads the claims of that
knowledge. -/

section Name

variable {S E : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {r : I} {N : Name → Prop}
  {u : U (Carrier B GF r)} {c : Loc}

/-- The invariant of the name `u`, at a decoder that reads `u` as the body of the lock invariant
over `c`, is an accessor of the lock over every domain that contains its names (`inv_acc`). -/
theorem Access.of_invU (he : d ⟨r, .inr u⟩ = lockBody c P)
    (hNS : NSet.Subset (nspace r N) S) : Access S d (nspace r N) c P (invU N r u) := by
  refine ⟨fun {E} hNE => ?_⟩
  have h := inv_acc (d := d) (E := E) (c := ⟨r, .inr u⟩) hNS hNE
  rw [he] at h
  exact h

/-- Allocation of the invariant of the name `u`, at a decoder that reads `u` as the body of the
lock invariant over `c`: the free cell `c` and the resource `P` give its handle, over every domain
that contains its names. -/
theorem lockInvU_alloc (he : d ⟨r, .inr u⟩ = lockBody c P) (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    iprop(c ↦ hl_val(#false) ∗ P) ⊢ fupd S d E E (invU N r u) := by
  have h := inv_alloc (d := d) (E := E) (c := ⟨r, .inr u⟩) (nspace_fresh hN hNS _)
  rw [he] at h
  unfold lockBody at h
  refine .trans ?_ h
  iintro ⟨Hc, HP⟩
  iright
  isplitl [Hc]
  · iexact Hc
  · iexact HP

end Name

/-! ## A client: a counter protected by the lock -/

/-- The counter: on the pair `(l, c)`, acquire the lock `l`, add one to the cell `c`, release the
lock. -/
def incrV : Val :=
  hl_val(λ p, v(&acquireV) (fst(p)); snd(p) ← !snd(p) + #1; v(&releaseV) (fst(p)))

/-- The main program: allocate the counter and the lock, increment the counter in two forked
threads, and twice in sequence. -/
def mainV : Val := hl_val(λ _,
  let c := ref(#0);
  let l := v(&newLockV) #();
  fork(v(&incrV) (l, c));
  fork(v(&incrV) (l, c));
  v(&incrV) (l, c);
  v(&incrV) (l, c))

/-- The client part of the main program, once the counter `c` and the lock `l` exist. -/
abbrev clientE (l : Val) (c : Loc) : Exp :=
  hl(fork(v(&incrV) (v(&l), #c)); fork(v(&incrV) (v(&l), #c));
    v(&incrV) (v(&l), #c); v(&incrV) (v(&l), #c))

/-- The resource protected by the lock: the counter cell holds an integer. -/
abbrev counterRes (c : Loc) : QProp I B GF := iprop(∃ n : Int, c ↦ hl_val(#n))

/-- The resource of the counter fits at every rank. -/
theorem fits_counterRes (r : I) (c : Loc) : Fits r (counterRes (B := B) (GF := GF) c) :=
  Fits.exists fun _ => fits_pointsTo r c _

section Counter

variable {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF}
  {J : Iface (QProp I B GF) (IName I) Exp Val} {X : Cfg I B GF → QProp I B GF}
  {E : NSet (IName I)} {Φ : Val → QProp I B GF} {c : Loc}

/-- The counter returns `#()`, against every interface that contains the lock's, over
every domain, at every mask and every coinduction hypothesis. -/
theorem pwp_incr [Iface.Sub (lockIface l (counterRes c)) J] :
    Φ hl_val(#()) ⊢ pwp S d J X E hl(v(&incrV) v((&l, #c))) Φ := by
  iintro HΦ
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire (P := counterRes c)
  iintro ⟨%n, Hc⟩
  hl_pures
  iapply pwp_seq
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply gwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_release (P := counterRes c)
  isplitl [Hc]
  · iexists n + 1
    iexact Hc
  · iexact HΦ

/-- The client part of the main program returns `#()`, against every interface that contains
the lock's, over every domain, at every mask and every coinduction hypothesis. -/
theorem client_spec [Iface.Sub (lockIface l (counterRes c)) J] :
    ⊢ pwp S d J X E (clientE l c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iapply pwp_seq
  iapply gwp_fork
  · hl_pures
    iapply pwp_incr
    itrivial
  iapply pwp_seq
  iapply gwp_fork
  · hl_pures
    iapply pwp_incr
    itrivial
  hl_pures
  iapply pwp_seq
  iapply pwp_incr
  hl_pures
  iapply pwp_incr
  ipureintro; rfl

end Counter

/-! ## Linking the client with the lock -/

section Link

variable [LabelGS I B GF U] {r₀ r b : I} {N : Name → Prop} {c : Loc}

/-- The client part of the main program, verified at the small level `r₀` against the interface
of the lock, lifted to the rank `r ≥ r₀` of the lock (`pwpAt_mono`) and linked with the lock
(`CallSpec.pwpAt_link`, `Lock.implements`): a closed program at every level `b` above `r`. -/
theorem client_linked [HasRank (counterRes (B := B) (GF := GF) c) r] (hr : r₀ ≤ r) (hrb : r < b) :
    isLock r N l (counterRes (B := B) (GF := GF) c) ⊢
      pwpAt b ∅ ⊥ (cut b) (clientE l c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hl
  iapply CallSpec.pwpAt_link hrb implements (union_cut_nspace_subset_cut hrb)
  isplitr
  · iexact Hl
  iapply pwpAt_mono hr (Iface.le_refl _) (cut_mono hr)
  iapply client_spec (S := cut r₀) (J := lockIface l (counterRes c)) (E := cut r₀)

/-- The main program returns `#()`, at every level `b` above the rank `r` of a lock in the
namespace `N`: allocate the counter and the lock cell, allocate the lock invariant (its body
mentions the counter, allocated before it), and run the client part, verified at the level
`r₀ ≤ r` and linked with the lock (`client_linked`). -/
theorem main_spec (hr : r₀ ≤ r) (hrb : r < b) (hN : NSet.Infinite N) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&mainV) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  have hNS : NSet.Subset (nspace r N) (cut b) := nspace_subset_cut hrb
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply newLock_spec
  iintro %lc Hl
  hl_pures
  haveI : HasRank (counterRes (B := B) (GF := GF) c) r := ⟨fits_counterRes r c⟩
  imod isLock_alloc (D := LabelGS.interp) (r := r) (P := counterRes c) (c := lc) hN hNS $$ [Hl Hc]
    with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists 0
      iexact Hc
  iapply client_linked (r₀ := r₀) (l := hl_val(#lc)) (c := c) hr hrb
  iexact Hlock

end Link

/-! ## Linking at the same level

The names of the lock invariant need not be new to the client's world: a lock of rank `r` below
`b` has its names in the cut at `b` (`nspace_subset_cut`), and a client at the level `b` against
the interface of the lock is linked with it into a closed program at the level `b` itself, at
every mask that contains the names of the lock (`CallSpec.pwpAt_link_same_level`). The whole main
program then lives at one level: it allocates the lock invariant at `b` and links the client
there. -/

section SameWorld

variable [LabelGS I B GF U] {r b : I} {N : Name → Prop} {c : Loc}

/-- **Linking at the same level.** A client at the level `b` against the interface of a lock of
rank `r < b`, whose names are in `cut b` already, linked with the lock: a closed program at the
level `b`, at a mask `E` that contains the names of the lock. -/
theorem link_same_world [HasRank P r] (hr : r < b) {E : NSet (IName I)}
    (hE : NSet.Subset (nspace r N) E) {e : Exp} {Φ : Val → QProp I B GF} :
    isLock r N l P ∗ pwpAt b (lockIface l P) ⊥ E e Φ ⊢ pwpAt b ∅ ⊥ E e Φ :=
  CallSpec.pwpAt_link_same_level hr implements hE

/-- The client part of the main program, verified at the level `b` against the interface of the
lock and linked with a lock of rank `r < b` at the same level: a closed program at the level `b`
at the mask `cut b`. -/
theorem client_same_world [HasRank (counterRes (B := B) (GF := GF) c) r] (hr : r < b) :
    isLock r N l (counterRes (B := B) (GF := GF) c) ⊢
      pwpAt b ∅ ⊥ (cut b) (clientE l c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hl
  iapply link_same_world hr (nspace_subset_cut hr)
  isplitr
  · iexact Hl
  iapply client_spec (S := cut b) (J := lockIface l (counterRes c)) (E := cut b)

/-- The main program returns `#()`, at the level `b`: the lock invariant, of rank `r < b`, is
allocated at `b`, and the client part is linked with the lock at that level
(`client_same_world`). -/
theorem main_spec_same_world (hr : r < b) (hN : NSet.Infinite N) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&mainV) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply newLock_spec
  iintro %lc Hl
  hl_pures
  haveI : HasRank (counterRes (B := B) (GF := GF) c) r := ⟨fits_counterRes r c⟩
  imod isLock_alloc (D := LabelGS.interp) (r := r) (P := counterRes c) (c := lc) hN
    (nspace_subset_cut hr) $$ [Hl Hc] with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists 0
      iexact Hc
  iapply client_same_world (N := N) (l := hl_val(#lc)) (c := c) hr
  iexact Hlock

end SameWorld

/-! ## The closed world -/

/-- The closed-world statement: from the empty heap, however the main thread and the two forked
threads interleave, no thread of `main #()` is ever stuck, and if the main thread returns, it
returns `#()` (`pwpAt_adequacy_noLabels (GF := Over NoLabels RegF)`, at the base `QBase`, at the
ranks `Nat` with no names, at the level `2`, with the client verified at the level `0` and the
lock at rank `1`, in the namespace of all the local names). -/
theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) :=
  pwpAt_adequacy_noLabels (I := Nat) (b := 2) (GF := Over NoLabels RegF)
    (main_spec (B := QBase) (r₀ := 0) (r := 1) (N := fun _ => True) (Nat.zero_le 1) Nat.one_lt_two
      NSet.infinite_univ) es' σ' hsteps

/-! ## The pass-through: the lock stays in the residual interface of another link -/

section Pass

variable {C₁ : CallSpec (QProp I B GF) (IName I) Exp Val} {S T E : NSet (IName I)}
  {d : Label I B GF U → QProp I B GF} {R : QProp I B GF} [Persistent R] {e : Exp}
  {Φ : Val → QProp I B GF}

/-- **The pass-through.** Linking any other library `C₁`, implemented by the handles `R` for
clients against the interface of `C₁ ∪ lockCalls l P` (so a callback of `C₁` may use the lock)
by programs against the interface of the lock (so the implementation of `C₁` may use it too),
leaves the calls of the lock in the residual interface: they pass through the link untouched,
because the call specification of the lock is first order (`CallSpec.pwp_link_residual`). -/
theorem pass (h₁ : C₁.Implements S d (C₁ ∪ lockCalls l P).iface T R (lockIface l P)) :
    R ∗ pwp S d (C₁ ∪ lockCalls l P).iface ⊥ E e Φ ⊢
      pwp (NSet.union S T) d (lockIface l P) ⊥ (NSet.union E T) e Φ :=
  CallSpec.pwp_link_residual h₁ (Iface.le_refl _)

/-- Linking in two stages: first another library `C₁` (the lock passes through, `Lock.pass`), then
the lock (`Lock.implements`), into a closed program over the union of the domains. -/
theorem pass_link {D : (r : I) → U (Carrier B GF r) → QProp I B GF} {r : I}
    {N : Name → Prop} [HasRank P r]
    (h₁ : C₁.Implements S (dec D) (C₁ ∪ lockCalls l P).iface T R (lockIface l P)) :
    isLock r N l P ∗ R ∗ pwp S (dec D) (C₁ ∪ lockCalls l P).iface ⊥ E e Φ ⊢
      pwp (NSet.union (NSet.union S T) (nspace r N)) (dec D) ∅ ⊥
        (NSet.union (NSet.union E T) (nspace r N)) e Φ :=
  (sep_mono_right (pass h₁)).trans (CallSpec.pwp_link_implements implements)

end Pass

end Lock
end NoStepIndex

end
