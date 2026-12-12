module

public import NoStepIndex.Examples.ProgramLogic.Library.Lock
public import NoStepIndex.Model.Tokens.InvFam
public import NoStepIndex.ProgramLogic.Level.Licence

/-! # The lock as a static library: creation is a call, the resources come from a table

The interface of the lock of `Examples/ProgramLogic/Library/Lock.lean` is *per instance*, and an instance of a
lock is not first-order data: `lockCalls l P` mentions the run-time value `l` of the lock and the
resource `P` that it protects, a proposition. Here the lock is a *static library*, in the form of
the queue of `Examples/ProgramLogic/Static/TaskQueueStatic.lean`: one interface, fixed before the program runs,
in which creation is an operation and each lock is used through a persistent ghost token. The
resource of a lock is an entry of a *table* fixed by the development,

    Res : Val → QProp I B GF        -- Res x: the resource of a lock created at the entry `x`

(every entry of one rank `r`, `[∀ x, HasRank (Res x) r]`), and an instance is the pair of the
lock's value `l` and the entry `x`: its token is `tok γ (l, x)`, the pair as a value (the base `B`
has a registry of values, `TokenIn Val B`, next to its heap). So a lock may protect any resource of
the table, chosen at run time. The code of the lock does not change (`newLockV`, `acquireV`,
`releaseV`).

**The interface** (`lockLib γ Res`, over the registry `γ` of the token interface `TokenG`):

    newLock #()    at any mask, takes `Res x` (an entry `x` chosen by the caller),
                   returns some `l` with `tok γ (l, x)`                     (`newLockCalls γ Res`)
    acquire l      given `tok γ (l, x)`: the call `acquire` of `lockCalls l (Res x)`
    release l      given `tok γ (l, x)`: the call `release` of `lockCalls l (Res x)`

The second and third lines are the family over the instances `p = (l, x) : Val × Val`, with the
token `lockTok γ p = tok γ (p.1, p.2)`, of `λ p, lockCalls p.1 (Res p.2)` (`lockFamily`,
`CallSpec.family`, which is generic in the index type and the token). Every call is first order
(`firstOrder_lockLib`), so the interface frames persistent propositions, and it preserves fitting
at every rank at which every entry of the table fits (`lockLib_fitsAt_of_fits`; at the rank of the
table and above, `lockLib_fitsAt_of_le`, the instance `lockLib_fitsAt`). The rank is not a
parameter of the interface: nothing in the calls of a lock depends on it.

**The rules of the clients**, against any ambient interface `J` that contains the interface of the
library, over any domain, at any coinduction hypothesis: `pwp_newLock` (the call takes the entry
and returns a lock with its token), `pwp_acquire_tok` and `pwp_release_tok` (the rules of the
per-instance interface, with the token); and the bridge `pwp_of_lock`, for an ambient interface
that frames persistent propositions:

    tok γ (l, x) ∗ pwp S d (lockIface l (Res x) ∪ J) X E e Φ  ⊢  pwp S d J X E e Φ

(`CallSpec.gwp_of_instance`), after which the per-instance rules (`pwp_acquire`, `pwp_release`)
and every client lemma stated against every interface that contains `lockIface l P` apply as they
are.

**The handle** of the library is one *master invariant* that holds the handles of all registered
locks, an invariant family over the tokens of `γ` (`Model/Tokens/InvFam.lean`):

    lockFam r N M γ Res  :=  invFam M γ (λ k, ∃ l x, ⌜k = (l, x)⌝ ∗ isLock r N l (Res x))

The handle `isLock r N l (Res x)` of a lock has the rank `Rank.succ r`; the master invariant is in
the namespace `M` at that rank, and `lockFam` has the rank `Rank.succ (Rank.succ r)`.

**The implementation, stated once** (`lockLib_implements`): for every client domain `S`, every
decoder, every client interface `J` and every residual interface `J'`, the master invariant
implements the calls of the library with the names `nspace r N ∪ nspace (Rank.succ r) M`, in every
larger linking context. It is the union (`Implements.union_shared`) of

* the family part (`lockFamily_implements`): `Implements.family` from the per-instance
  `Lock.implements` (raised to the common names by `Implements.mono`), with the lookup that opens
  the master invariant with the token of `(l, x)` (`invFam_lookup`) and finds the handle of the
  lock by the injectivity of pairing;
* creation (`newLockCalls_implements`), proved directly: run `newLock` (`newLock_spec`), allocate
  the lock invariant over the new cell with the resource `Res x` handed over by the caller
  (`isLock_alloc`), register `(l, x)` (`invFam_register`, which gives the token) and return the
  lock with its token. It runs no client code, so it is closed (`Implements.of_closed`), and,
  unlike the creation of a queue, it asks nothing of the ambient interface.

**Linking** (`lockLib_link`, by `CallSpec.pwpAt_link_names`): a client at any level `a` against the
interface of the library, with the master invariant, is a closed program at every level `b ≥ a`
above `Rank.succ r`. With the allocation of the master invariant (`lockFam_alloc`):
`lockLib_closed`, from `tokAuth γ []`. Two static libraries in one program, the queue and this
lock, are `Examples/ProgramLogic/Static/TaskQueueLockStatic.lean`.

## What is shown

* The interface: `lockTok`, `newLockCalls`, `lockFamily`, `lockLib`, `lockLibIface`; first order
  (`firstOrder_newLockCalls`, `firstOrder_lockLib`), framing, fitting (`newLockCalls_fitsAt`,
  `lockLib_fitsAt_of_fits`, `lockLib_fitsAt_of_le`, the instance `lockLib_fitsAt`).
* The rules of the clients: `pwp_newLock`, `pwp_acquire_tok`, `pwp_release_tok`; the bridge
  `pwp_of_lock` (with `sub_lockFamily`, the containment of the family in the ambient interface).
* The handle `lockFam` (persistent, of rank `Rank.succ (Rank.succ r)`) and its allocation
  `lockFam_alloc`.
* The implementation: `newLockCalls_implements`, `lockFamily_implements`, `lockLib_implements`.
* Linking: `lockLib_link`, `lockLib_closed`.

## What is not shown

* **The resources of the locks come from a table fixed per development.** The entry is chosen at
  run time (in `Examples/ProgramLogic/Static/TaskQueueLockStatic.lean` it is the location of a counter allocated
  at run time, so that every counter has its lock), but every resource a lock protects is `Res x`
  for a value `x`, and the map `Res` is fixed before the program runs, as a definition of the
  development. A resource built at run time that is not an entry of the table (a proposition
  handed over by a higher-order client, say) cannot be protected. A table of *saved* propositions
  (`Model/Saved/Saved.lean`) would lift this: an entry that names a saved proposition by its
  ghost name, `Res x := ∃ γ P, ⌜x names γ⌝ ∗ savedProp D s γ P ∗ P` with `P` ranging over the
  propositions of a rank `s`, lets the client choose the resource at run time (allocate
  `savedProp D s γ P` by a basic update, create the lock at the entry of `γ`) and recover exactly
  `P` from the entry by agreement (`savedProp_agree`, no later), since it keeps the persistent
  `savedProp D s γ P` next to the token. The cost: the entries then have the rank `Rank.succ s`
  of `savedProp` (a lock is one rank above the resources it protects), the world must have saved
  propositions as a component (`[GhostIn (GNamed (Over U SavedF)) GF]`), and ghost names must
  be encoded into the values that index the table.
* One library has one rank `r` and one namespace `N` for all its locks; tables of another rank
  are another library (another registry name `γ`).
* A token is never revoked and a lock is never deallocated (`invFam` has no removal).
* Safety only (partial `pwp`): `acquire` may spin for ever. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace LockStatic
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QProp Cfg QIface acquireV releaseV)
open Lock

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The static call specification -/

/-- The token of the lock instance `p = (l, x)`, the lock `l` created at the entry `x` of the
table: the pair value `(l, x)` registered in `γ`. -/
abbrev lockTok (γ : Nat) (p : Val × Val) : QProp I B GF := tok γ hl_val((&p.1, &p.2))

/-- The token of a lock instance has the least rank: it is ownership of the base. -/
example (γ : Nat) (p : Val × Val) : HasRank (lockTok γ p : QProp I B GF) Rank.zero ∧
    Persistent (lockTok γ p : QProp I B GF) :=
  ⟨inferInstance, inferInstance⟩

/-- Creation as a call: `newLock #()` takes the resource `Res x` of an entry `x` of the table,
chosen by the caller, and returns a lock `l` with the token of `(l, x)`. -/
def newLockCalls (γ : Nat) (Res : Val → QProp I B GF) :
    CallSpec (QProp I B GF) (IName I) Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&newLockV) #())⌝ ∗
    ∃ x, Res x ∗ ∀ l, tok γ hl_val((&l, &x)) -∗ Q l)
  mono _ _ _ _ _ _ := .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%h, %x, HR, HQ⟩, HQQ⟩
    isplitr
    · ipureintro; exact h
    · iexists x
      isplitl [HR]
      · iexact HR
      · iintro %l #Htok
        iapply HQQ
        iapply HQ
        iexact Htok
  not_value := by
    intro W E e Q
    iintro ⟨%h, -⟩
    ipureintro; rw [h]; rfl
  mask_mono _ _ _ _ _ _ := .rfl

variable {γ : Nat} {Res : Val → QProp I B GF}

omit [HeapIn Loc (Option Val) B] in
/-- The creation call, unfolded. -/
theorem newLockCalls_spec {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → QProp I B GF} :
    (newLockCalls γ Res).spec W E e Q = iprop(⌜e = hl(v(&newLockV) #())⌝ ∗
      ∃ x, Res x ∗ ∀ l, tok γ hl_val((&l, &x)) -∗ Q l) :=
  rfl

/-- The creation call is first order. -/
instance firstOrder_newLockCalls : (newLockCalls γ Res).FirstOrder :=
  ⟨fun _ _ _ _ _ => .rfl⟩

/-- The calls of every registered lock: the family, over the instances `(l, x)`, of the calls of
the lock `l` protecting the entry `Res x`, each under the token of `(l, x)`. -/
abbrev lockFamily (γ : Nat) (Res : Val → QProp I B GF) :
    CallSpec (QProp I B GF) (IName I) Exp Val :=
  CallSpec.family (lockTok γ) fun p => lockCalls p.1 (Res p.2)

/-- The lock library over the table `Res`: creation, and the calls of every registered lock. -/
def lockLib (γ : Nat) (Res : Val → QProp I B GF) : CallSpec (QProp I B GF) (IName I) Exp Val :=
  newLockCalls γ Res ∪ lockFamily γ Res

omit [HeapIn Loc (Option Val) B] in
/-- The lock library, unfolded: a creation call, or a call of a lock whose token is given. -/
theorem lockLib_spec {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → QProp I B GF} :
    (lockLib γ Res).spec W E e Q =
      iprop((newLockCalls γ Res).spec W E e Q ∨
        ∃ p : Val × Val, lockTok γ p ∗ (lockCalls p.1 (Res p.2)).spec W E e Q) :=
  rfl

/-- The interface of the lock library: its calls, in any evaluation context. -/
abbrev lockLibIface (γ : Nat) (Res : Val → QProp I B GF) : QIface I B GF := (lockLib γ Res).iface

/-- The lock library is first order: no call takes a callback. -/
instance firstOrder_lockLib : (lockLib γ Res).FirstOrder :=
  CallSpec.firstOrder_union

/-- The lock library frames persistent propositions, as every first-order specification does, and
so does its interface. -/
example : (lockLib γ Res).PersFrame ∧ (lockLibIface γ Res).PersFrame :=
  ⟨inferInstance, inferInstance⟩

omit [HeapIn Loc (Option Val) B] in
/-- The creation call preserves fitting at every rank at which every entry of the table fits. -/
theorem newLockCalls_fitsAt {b : I} (hRes : ∀ x, Fits b (Res x)) :
    (newLockCalls γ Res).FitsAt b :=
  ⟨fun _ _ _ _ _ _ hQ => (fits_pure _ _).sep
    (Fits.exists fun x => (hRes x).sep (Fits.forall fun l => (fits_tok b γ _).wand (hQ l)))⟩

omit [HeapIn Loc (Option Val) B] in
/-- The lock library preserves fitting at every rank at which every entry of the table fits. -/
theorem lockLib_fitsAt_of_fits {b : I} (hRes : ∀ x, Fits b (Res x)) :
    (lockLib γ Res).FitsAt b :=
  haveI := newLockCalls_fitsAt (γ := γ) hRes
  haveI : ∀ p : Val × Val, (lockCalls (B := B) (GF := GF) p.1 (Res p.2)).FitsAt b :=
    fun p => lockCalls_fitsAt (hRes p.2)
  CallSpec.FitsAt.union (h₂ := CallSpec.FitsAt.family fun _ => fits_tok b γ _)

omit [HeapIn Loc (Option Val) B] in
/-- The lock library over a table of rank `r` preserves fitting at every rank from `r` on. -/
theorem lockLib_fitsAt_of_le {r b : I} [∀ x, HasRank (Res x) r] (h : r ≤ b) :
    (lockLib γ Res).FitsAt b :=
  lockLib_fitsAt_of_fits fun _ => HasRank.fits_of_le h

/-- The lock library over a table of rank `r` preserves fitting at `r`; so does its interface, by
instance search. -/
instance lockLib_fitsAt {r : I} [∀ x, HasRank (Res x) r] : (lockLib γ Res).FitsAt r :=
  lockLib_fitsAt_of_le Rank.le_rfl

/-! ## The rules of the clients -/

section Client

variable {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {J : QIface I B GF}
  {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp} {Φ : Val → QProp I B GF}

variable (Res) in
/-- The rule of `newLock` for the clients of the library, over any domain, against an ambient
interface that contains the interface of the library, at any mask and any coinduction
hypothesis: the call takes the resource of an entry `x` and returns a lock `l` with the token of
`(l, x)`. -/
theorem pwp_newLock [Iface.Sub (lockLibIface γ Res) J] (x : Val) :
    Res x ∗ (∀ l, tok γ hl_val((&l, &x)) -∗ Φ l) ⊢ pwp S d J X E hl(v(&newLockV) #()) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := lockLib γ Res))
  rw [lockLib_spec, newLockCalls_spec]
  iintro ⟨HR, HΦ⟩
  ileft
  isplitr
  · ipureintro; rfl
  iexists x
  isplitl [HR]
  · iexact HR
  · iexact HΦ

variable (Res) in
/-- The rule of `acquire` for the clients of the library: the token of the lock `l` created at
the entry `x`; the call returns `#()` with `Res x`. -/
theorem pwp_acquire_tok [Iface.Sub (lockLibIface γ Res) J] {l x : Val} :
    tok γ hl_val((&l, &x)) ∗ (Res x -∗ Φ hl_val(#())) ⊢ pwp S d J X E hl(v(&acquireV) v(&l)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := lockLib γ Res))
  rw [lockLib_spec]
  refine Entails.trans ?_ or_intro_r
  refine Entails.trans ?_ (exists_intro (l, x))
  rw [lockCalls_spec]
  iintro ⟨#Htok, HΦ⟩
  isplitr
  · iexact Htok
  ileft
  isplitr
  · ipureintro; rfl
  · iexact HΦ

variable (Res) in
/-- The rule of `release` for the clients of the library: the token of the lock `l` created at
the entry `x`; the call takes `Res x` and returns `#()`. -/
theorem pwp_release_tok [Iface.Sub (lockLibIface γ Res) J] {l x : Val} :
    tok γ hl_val((&l, &x)) ∗ Res x ∗ Φ hl_val(#()) ⊢ pwp S d J X E hl(v(&releaseV) v(&l)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := lockLib γ Res))
  rw [lockLib_spec]
  refine Entails.trans ?_ or_intro_r
  refine Entails.trans ?_ (exists_intro (l, x))
  rw [lockCalls_spec]
  iintro ⟨#Htok, HR, HΦ⟩
  isplitr
  · iexact Htok
  iright
  isplitr
  · ipureintro; rfl
  isplitl [HR]
  · iexact HR
  · iexact HΦ

/-- The family of the locks' calls is contained in every interface that contains the interface
of the library. -/
instance sub_lockFamily [h : Iface.Sub (lockLibIface γ Res) J] :
    Iface.Sub (lockFamily γ Res).iface J :=
  ⟨Iface.le_trans CallSpec.iface_le_union_right h.le⟩

variable (Res) in
/-- **The bridge of the library.** Given the token of the lock `l` created at the entry `x`, a
weakest precondition against the per-instance interface `lockIface l (Res x)` joined with an
ambient interface `J` that contains the interface of the library and frames persistent
propositions is one against `J` (`CallSpec.gwp_of_instance`). So the per-instance rules
(`pwp_acquire`, `pwp_release`) and every client lemma proved against every interface that
contains `lockIface l P` apply to the static interface. -/
theorem pwp_of_lock [Iface.Sub (lockLibIface γ Res) J] [J.PersFrame] {l x : Val} :
    tok γ hl_val((&l, &x)) ∗ pwp S d (lockIface l (Res x) ∪ J) X E e Φ ⊢ pwp S d J X E e Φ :=
  CallSpec.gwp_of_instance (tok := lockTok γ) (C := fun p => lockCalls p.1 (Res p.2)) (h := (l, x))

end Client

/-! ## The handle: one master invariant -/

section Handle

/-- The handle of the library: one master invariant, in the namespace `M` at the rank
`Rank.succ r`, that holds, for every registered pair `(l, x)`, the handle `isLock r N l (Res x)`
of the lock `l` protecting the entry `Res x` (an invariant family over the tokens of the
registry `γ`, `invFam`). -/
abbrev lockFam (r : I) (N M : Name → Prop) (γ : Nat) (Res : Val → QProp I B GF)
    [∀ x, HasRank (Res x) r] : QProp I B GF :=
  invFam M γ (fun k => iprop(∃ l x, ⌜k = hl_val((&l, &x))⌝ ∗ isLock r N l (Res x)))
    (r := Rank.succ r)

/-- The handle of the library is persistent, of rank `Rank.succ (Rank.succ r)`. -/
example {r : I} {N M : Name → Prop} [∀ x, HasRank (Res x) r] :
    Persistent (lockFam r N M γ Res) ∧ HasRank (lockFam r N M γ Res) (Rank.succ (Rank.succ r)) :=
  ⟨inferInstance, inferInstance⟩

end Handle

/-! ## The implementation, stated once -/

section Impl

variable {r : I} {N M : Name → Prop} [∀ x, HasRank (Res x) r] {S : NSet (IName I)}
  {D : (r : I) → U (Carrier B GF r) → QProp I B GF}

/-- **The implementation of creation.** For every client domain `S`, every client interface `J`
and every residual interface `J'`, the master invariant implements the creation call, with the
names of the locks' invariants and of the master invariant: run `newLock`, allocate the lock
invariant over the new cell with the resource `Res x` handed over by the caller
(`isLock_alloc`), register `(l, x)` in the master invariant (`invFam_register`, which gives the
token) and return the lock with its token. It runs no client code: it is closed
(`Implements.of_closed`). -/
theorem newLockCalls_implements {J J' : QIface I B GF} (hN : NSet.Infinite N) :
    (newLockCalls γ Res).Implements S (dec D) J
      (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (lockFam r N M γ Res) J' := by
  refine CallSpec.Implements.of_closed fun E e Q hE => ?_
  have hNS : NSet.Subset (nspace r N)
      (NSet.union S (NSet.union (nspace r N) (nspace (Rank.succ r) M))) :=
    fun k hk => Or.inr (Or.inl hk)
  have hMS : NSet.Subset (nspace (Rank.succ r) M)
      (NSet.union S (NSet.union (nspace r N) (nspace (Rank.succ r) M))) :=
    fun k hk => Or.inr (Or.inr hk)
  have hME : NSet.Subset (nspace (Rank.succ r) M) E := fun k hk => hE k (Or.inr hk)
  rw [newLockCalls_spec]
  iintro ⟨#Hfam, %he, %x, HR, HQ⟩
  subst he
  iapply pwp_fupd
  iapply newLock_spec
  iintro %c Hc
  imod isLock_alloc (D := D) (r := r) (N := N) (P := Res x) (c := c) hN hNS $$ [Hc HR]
    with #Hlock
  · isplitl [Hc]
    · iexact Hc
    · iexact HR
  imod invFam_register (D := D) hMS hME hl_val((#c, &x)) $$ [Hfam Hlock] with #Htok
  · isplitl []
    · iexact Hfam
    · iexists hl_val(#c), x
      isplitr
      · ipureintro; rfl
      · iexact Hlock
  imodintro
  iapply HQ
  iexact Htok

/-- **The implementation of the locks' calls.** The family of the calls of the registered locks
is implemented by the master invariant (`Implements.family`): the per-instance `Lock.implements`,
raised to the common names, with the lookup of the lock's handle from the master invariant and
the token of `(l, x)` (`invFam_lookup`, then the injectivity of pairing). -/
theorem lockFamily_implements {J J' : QIface I B GF} :
    (lockFamily γ Res).Implements S (dec D) J
      (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (lockFam r N M γ Res) J' := by
  refine CallSpec.Implements.family (Rh := fun p => isLock r N p.1 (Res p.2))
    (fun p => (Lock.implements (l := p.1) (P := Res p.2)).mono (fun _ hk => Or.inl hk) .rfl
      (Iface.le_refl J')) ?_
  rintro ⟨l, x⟩ T E hT hE
  iintro H
  imod invFam_lookup (D := D) (NSet.Subset.trans (fun k hk => hT k (Or.inr hk))
      (NSet.subset_union_right _ _)) (fun k hk => hE k (hT k (Or.inr hk))) $$ H
    with ⟨%l', %x', %hk, #Hl⟩
  cases hk
  imodintro
  iexact Hl

/-- **The implementation of the library, stated once.** For every client domain `S`, every client
interface `J` and every residual interface `J'`, the master invariant implements the calls of the
library, with the names of the locks' invariants (`nspace r N`) and of the master invariant
(`nspace (Rank.succ r) M`): the union (`Implements.union_shared`) of creation
(`newLockCalls_implements`) and of the family of the locks' calls (`lockFamily_implements`). -/
theorem lockLib_implements {J J' : QIface I B GF} (hN : NSet.Infinite N) :
    (lockLib γ Res).Implements S (dec D) J
      (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (lockFam r N M γ Res) J' :=
  CallSpec.Implements.union_shared (newLockCalls_implements hN) lockFamily_implements

end Impl

/-! ## Linking, and the master invariant -/

section Link

variable [LabelGS I B GF U] {a r b : I} {N M : Name → Prop} [∀ x, HasRank (Res x) r]

/-- Allocation of the master invariant, at a level `b` above its rank `Rank.succ r`: from the
authority of the empty registry `γ`. -/
theorem lockFam_alloc (hb : Rank.succ r < b) (hM : NSet.Infinite M)
    {E : NSet (IName I)} :
    tokAuth γ [] ⊢ fupd (cut b) (dec LabelGS.interp) E E (lockFam r N M γ Res) :=
  invFam_alloc_level hb hM

/-- **Linking the library.** A client at any level `a` against the interface of the library,
with the master invariant, is a closed program at every level `b ≥ a` above the rank
`Rank.succ r` of the master invariant (`CallSpec.pwpAt_link_names`). -/
theorem lockLib_link (ha : a ≤ b) (hb : Rank.succ r < b)
    (hN : NSet.Infinite N) {e : Exp} {Φ : Val → QProp I B GF} :
    lockFam r N M γ Res ∗ pwpAt a (lockLibIface γ Res) ⊥ (cut a) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  have hrb : r < b := Rank.lt_trans (Rank.lt_succ r) hb
  have hT : NSet.Subset (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (cut b) :=
    fun k hk => hk.elim (nspace_subset_cut hrb k) (nspace_subset_cut hb k)
  CallSpec.pwpAt_link_names ha hT (lockLib_implements hN)
    fun k hk => hk.elim (cut_mono ha k) (hT k)

/-- **A closed program from a client of the library.** From the authority of the empty registry
`γ`, a client at any level `a` against the interface of the library is a closed program at every
level `b ≥ a` above `Rank.succ r`: allocate the master invariant (`lockFam_alloc`) and link
(`lockLib_link`). -/
theorem lockLib_closed (ha : a ≤ b) (hb : Rank.succ r < b)
    (hN : NSet.Infinite N) (hM : NSet.Infinite M)
    {e : Exp} {Φ : Val → QProp I B GF} :
    tokAuth γ [] ∗ pwpAt a (lockLibIface γ Res) ⊥ (cut a) e Φ ⊢ pwpAt b ∅ ⊥ (cut b) e Φ := by
  iintro ⟨Hauth, Hwp⟩
  iapply fupd_gwp
  imod lockFam_alloc (N := N) (Res := Res) hb hM $$ Hauth with #Hfam
  imodintro
  iapply lockLib_link ha hb hN
  isplitr
  · iexact Hfam
  · iexact Hwp

end Link

/-! ## Handles indexed by the protected proposition

The rules above name an entry `x` of the table, and the resource they move is `Res x`, equal to
the proposition the client has in mind only after unfolding the table (`counterTab #c` and
`counterRes c` in `Examples/ProgramLogic/Static/TaskQueueLockStatic.lean`). Here a lock is used, as in Iris's
`is_lock γ l P`, through a persistent handle indexed by the proposition `P` itself:

    isLockAt γ Res l P  :=  ∃ x, tok γ (l, x) ∗ ⌜Res x ⊣⊢ P⌝

It is persistent and of rank zero (`hasRank_isLockAt`: a token and a pure fact), so it fits at
every rank: it can be given to tasks and stored in invariants of any rank. The rules
(`pwp_newLock_at`, `pwp_acquire_at`, `pwp_release_at`, against every interface that contains the
interface of the library, over every domain, at every hypothesis) never mention an entry: the only
static condition is, at creation, that `P` is (equivalent to) an entry of the table, a class
(`InTable Res P`) found by instance search. The bridge `pwp_of_lock_at` removes the per-instance
interface `lockIface l P`, for any `P` with a handle, so the per-instance rules and client lemmas
stated against every interface that contains `lockIface l P` apply as they are: the handle is the
generic handle of the family (`isLockAt_handle`, `CallSpec.handle`,
`ProgramLogic/Judgment/Licence.lean`), since the calls of `lockCalls l P` are those of
`lockCalls l (Res x)` when `Res x ⊣⊢ P` (`lockIface_le_of_equiv`).

Tables are built from combinators whose entries are found by instance search: `Table.ofLoc F`
(the entry at `#c` is `F c`), `Table.sum R₁ R₂` (the entries of `R₁` at `injl x`, those of `R₂`
at `injr x`) and `Table.const P` (every entry is `P`). Every other entry is `True`, which fits at
every rank; the tables fit where their parts do (`Table.fits_ofLoc`, `Table.fits_sum`, and the
instances `Table.hasRank_ofLoc`, `Table.hasRank_sum`, `Table.hasRank_const`, which give the
library its rank, `lockLib_fitsAt`). -/

section AtHandle

/-- The handle of a lock of the library over the table `Res`, indexed by the proposition `P` that
it protects: the token of the lock `l` created at some entry `x` of the table that is `P` up to
equivalence. -/
def isLockAt (γ : Nat) (Res : Val → QProp I B GF) (l : Val) (P : QProp I B GF) : QProp I B GF :=
  iprop(∃ x, tok γ hl_val((&l, &x)) ∗ ⌜Res x ⊣⊢ P⌝)

variable {l : Val} {P P' : QProp I B GF}

omit [HeapIn Loc (Option Val) B] in
/-- The handle, unfolded. -/
theorem isLockAt_eq :
    isLockAt γ Res l P = iprop(∃ x, tok γ hl_val((&l, &x)) ∗ ⌜Res x ⊣⊢ P⌝) :=
  rfl

/-- The handle is persistent. -/
instance persistent_isLockAt : Persistent (isLockAt γ Res l P) := by
  rw [isLockAt_eq]
  infer_instance

/-- The handle has the least rank: a token and a pure fact. It fits at every rank. -/
instance hasRank_isLockAt : HasRank (isLockAt γ Res l P) Rank.zero :=
  ⟨Fits.exists fun _ => (fits_tok _ γ _).sep (fits_pure _ _)⟩

omit [HeapIn Loc (Option Val) B] in
/-- The token of the lock `l` created at the entry `x` gives the handle indexed by every
proposition equivalent to the entry. -/
theorem isLockAt_intro {x : Val} (h : Res x ⊣⊢ P) :
    tok γ hl_val((&l, &x)) ⊢ isLockAt γ Res l P := by
  rw [isLockAt_eq]
  iintro #Htok
  iexists x
  isplitl []
  · iexact Htok
  · ipureintro; exact h

omit [HeapIn Loc (Option Val) B] in
/-- The handle indexed by `P` is one indexed by every proposition equivalent to `P`. -/
theorem isLockAt_congr (h : P ⊣⊢ P') : isLockAt γ Res l P ⊢ isLockAt γ Res l P' := by
  rw [isLockAt_eq, isLockAt_eq]
  iintro ⟨%x, #Htok, %hx⟩
  iexists x
  isplitl []
  · iexact Htok
  · ipureintro; exact hx.trans h

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- The calls of the lock `l` protecting `P` are those of the lock `l` protecting an equivalent
proposition. -/
theorem lockCalls_spec_of_equiv (h : P ⊣⊢ P') {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)}
    {e : Exp} {Q : Val → QProp I B GF} :
    (lockCalls l P).spec W E e Q ⊢ (lockCalls l P').spec W E e Q := by
  rw [lockCalls_spec, lockCalls_spec]
  iintro (⟨%he, HQ⟩ | ⟨%he, HP, HQ⟩)
  · ileft
    isplitr
    · ipureintro; exact he
    · iintro HP'
      iapply HQ
      iapply h.2 $$ HP'
  · iright
    isplitr
    · ipureintro; exact he
    isplitl [HP]
    · iapply h.1 $$ HP
    · iexact HQ

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- The interface of the lock `l` protecting `P` is contained in that of the lock `l` protecting
an equivalent proposition. -/
theorem lockIface_le_of_equiv (h : P ⊣⊢ P') : lockIface l P ≤ lockIface (B := B) (GF := GF) l P' :=
  CallSpec.iface_le_of_spec fun _ _ _ _ => lockCalls_spec_of_equiv h

omit [HeapIn Loc (Option Val) B] in
/-- The handle indexed by `P` is the generic handle (`CallSpec.handle`) of an instance of the
family of the locks' calls presented by `lockCalls l P`. -/
theorem isLockAt_handle :
    isLockAt γ Res l P ⊢
      CallSpec.handle (lockTok γ) (fun p => lockCalls p.1 (Res p.2)) (lockCalls l P) := by
  rw [isLockAt_eq]
  iintro ⟨%x, #Htok, %hx⟩
  iapply CallSpec.handle_intro (h := (l, x)) (lockIface_le_of_equiv hx.symm)
  iexact Htok

/-- The proposition `P` is (equivalent to) an entry of the table `Res`: the static condition of
the creation of a lock protecting `P` (`pwp_newLock_at`). Found by instance search for the tables
built from `Table.ofLoc`, `Table.sum` and `Table.const`. -/
class InTable (Res : Val → QProp I B GF) (P : QProp I B GF) : Prop where
  /-- An entry of the table is equivalent to `P`. -/
  mem : ∃ x, Res x ⊣⊢ P

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- A proposition equivalent to an entry of the table is an entry of the table. -/
theorem InTable.of_equiv [h : InTable Res P] (hP : P ⊣⊢ P') : InTable Res P' :=
  ⟨let ⟨x, hx⟩ := h.mem; ⟨x, hx.trans hP⟩⟩

section Client

variable {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {J : QIface I B GF}
  {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp} {Φ : Val → QProp I B GF}

variable (P) in
/-- The rule of `newLock` with a handle indexed by the proposition: the call takes `P`, an entry
of the table up to equivalence (found by instance search), and returns a lock `l` with the handle
`isLockAt γ Res l P`. -/
theorem pwp_newLock_at [Iface.Sub (lockLibIface γ Res) J] [hP : InTable Res P] :
    P ∗ (∀ l, isLockAt γ Res l P -∗ Φ l) ⊢ pwp S d J X E hl(v(&newLockV) #()) Φ := by
  obtain ⟨x, hx⟩ := hP.mem
  iintro ⟨HP, HΦ⟩
  iapply pwp_newLock Res (γ := γ) x
  isplitl [HP]
  · iapply hx.2 $$ HP
  · iintro %l #Htok
    iapply HΦ
    iapply isLockAt_intro hx $$ Htok

/-- The rule of `acquire` with a handle indexed by the proposition: the call returns `#()` with
`P`. -/
theorem pwp_acquire_at [Iface.Sub (lockLibIface γ Res) J] :
    isLockAt γ Res l P ∗ (P -∗ Φ hl_val(#())) ⊢ pwp S d J X E hl(v(&acquireV) v(&l)) Φ := by
  rw [isLockAt_eq]
  iintro ⟨⟨%x, #Htok, %hx⟩, HΦ⟩
  iapply pwp_acquire_tok Res (γ := γ) (l := l) (x := x)
  isplitl []
  · iexact Htok
  · iintro HR
    iapply HΦ
    iapply hx.1 $$ HR

/-- The rule of `release` with a handle indexed by the proposition: the call takes `P` and returns
`#()`. -/
theorem pwp_release_at [Iface.Sub (lockLibIface γ Res) J] :
    isLockAt γ Res l P ∗ P ∗ Φ hl_val(#()) ⊢ pwp S d J X E hl(v(&releaseV) v(&l)) Φ := by
  rw [isLockAt_eq]
  iintro ⟨⟨%x, #Htok, %hx⟩, HP, HΦ⟩
  iapply pwp_release_tok Res (γ := γ) (l := l) (x := x)
  isplitl []
  · iexact Htok
  isplitl [HP]
  · iapply hx.2 $$ HP
  · iexact HΦ

/-- **The bridge from a handle indexed by the proposition.** Given the handle `isLockAt γ Res l P`,
a weakest precondition against the per-instance interface `lockIface l P` joined with an ambient
interface `J` that contains the interface of the library and frames persistent propositions is
one against `J` (`isLockAt_handle`, then `CallSpec.gwp_of_handle`). So every client lemma stated
against every interface that contains `lockIface l P` applies, for any `P` with a handle. -/
theorem pwp_of_lock_at [Iface.Sub (lockLibIface γ Res) J] [J.PersFrame] :
    isLockAt γ Res l P ∗ pwp S d (lockIface l P ∪ J) X E e Φ ⊢ pwp S d J X E e Φ :=
  (sep_mono_left isLockAt_handle).trans CallSpec.gwp_of_handle

end Client

/-! ### Tables -/

namespace Table

/-- The table whose entry at a location value `#c` is `F c`; every other entry is `True`. -/
def ofLoc (F : Loc → QProp I B GF) : Val → QProp I B GF
  | .lit (.loc c) => F c
  | _ => iprop(True)

/-- The table whose entry at `injl x` is the entry of `R₁` at `x` and whose entry at `injr x` is
the entry of `R₂` at `x`; every other entry is `True`. -/
def sum (R₁ R₂ : Val → QProp I B GF) : Val → QProp I B GF
  | .injL x => R₁ x
  | .injR x => R₂ x
  | _ => iprop(True)

/-- The table whose every entry is `P`. -/
def const (P : QProp I B GF) : Val → QProp I B GF := fun _ => P

variable {F : Loc → QProp I B GF} {R₁ R₂ : Val → QProp I B GF}

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- The entry of `ofLoc F` at a location value, by definition. -/
theorem ofLoc_loc (c : Loc) : ofLoc F hl_val(#c) = F c :=
  rfl

/-- `F c` is an entry of `ofLoc F`, at `#c`. -/
instance inTable_ofLoc {c : Loc} : InTable (ofLoc F) (F c) :=
  ⟨⟨hl_val(#c), .rfl⟩⟩

/-- An entry of `R₁` is an entry of `sum R₁ R₂`. -/
instance inTable_sum_left [h : InTable R₁ P] : InTable (sum R₁ R₂) P :=
  ⟨let ⟨x, hx⟩ := h.mem; ⟨.injL x, hx⟩⟩

/-- An entry of `R₂` is an entry of `sum R₁ R₂`. -/
instance inTable_sum_right [h : InTable R₂ P] : InTable (sum R₁ R₂) P :=
  ⟨let ⟨x, hx⟩ := h.mem; ⟨.injR x, hx⟩⟩

/-- `P` is an entry of `const P`. -/
instance inTable_const : InTable (const P) P :=
  ⟨⟨hl_val(#()), .rfl⟩⟩

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- The table `ofLoc F` fits at every rank at which every `F c` fits. -/
theorem fits_ofLoc {b : I} (hF : ∀ c, Fits b (F c)) (x : Val) : Fits b (ofLoc F x) := by
  unfold ofLoc
  split
  · exact hF _
  · exact fits_true b

omit [HeapIn Loc (Option Val) B] [TokenIn Val B] in
/-- The table `sum R₁ R₂` fits at every rank at which both tables fit. -/
theorem fits_sum {b : I} (h₁ : ∀ x, Fits b (R₁ x)) (h₂ : ∀ x, Fits b (R₂ x)) (x : Val) :
    Fits b (sum R₁ R₂ x) := by
  unfold sum
  split
  · exact h₁ _
  · exact h₂ _
  · exact fits_true b

/-- The rank of `ofLoc F` is the rank found for the `F c`. -/
instance hasRank_ofLoc {s : I} [∀ c, HasRank (F c) s] (x : Val) : HasRank (ofLoc F x) s :=
  ⟨fits_ofLoc (fun _ => HasRank.fits) x⟩

/-- The rank of `sum R₁ R₂` is the maximum of the ranks found for the two tables. -/
instance hasRank_sum {s₁ s₂ t : I} [∀ x, HasRank (R₁ x) s₁] [∀ x, HasRank (R₂ x) s₂]
    [e : RankEq (Rank.max s₁ s₂) t] (x : Val) : HasRank (sum R₁ R₂ x) t :=
  ⟨e.eq ▸ fits_sum (fun _ => HasRank.fits_of_le (Rank.le_max_left s₁ s₂))
    (fun _ => HasRank.fits_of_le (Rank.le_max_right s₁ s₂)) x⟩

/-- The rank of `const P` is the rank found for `P`. -/
instance hasRank_const {s : I} [HasRank P s] (x : Val) : HasRank (const P x) s :=
  ⟨HasRank.fits (P := P)⟩

end Table

end AtHandle

end LockStatic
end NoStepIndex

end

end
