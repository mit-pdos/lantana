module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Tokens.TokensTower

/-! # Invariant families

An *invariant family* is one invariant that holds the bodies of all the registered instances of a
static family `P : H → IProp I B GF` of propositions of one rank `r`, indexed by first-order data
`h : H`. The instances are registered in a registry `γ` of the token interface `TokenG`
(`NoStepIndex/Model/Tokens/Tokens.lean`):

* `invFam N γ P := invP N (∃ hs, tokAuth γ hs ∗ [∗list] h ∈ hs, P h)`, the *family handle*. Its
  body has the rank `r` of the family (found by instance search, through `HasRank.exists`,
  `HasRank.sep`, `HasRank.bigSepL` and `RankEq.max_zero_left`), so the handle has rank
  `Rank.succ r` (`HasRank.invFam`), and it is persistent.
* `tok γ h`, the token of the instance `h`: plain base ghost state, of rank zero.

The pair "family handle + token of `h`" behaves like the handle `invP N (P h)` of one instance:
the accessor `invFam_acc` has exactly the shape of `invP_acc` for `invP N (P h)`. This is the
analogue of Iris's split of `wsat` and `inv` for a static family: the token is what low-rank code
holds and passes around; the family handle, of rank `Rank.succ r`, is held only by the code that
opens it.

What is shown, for any domain `S` that contains the names `nspace r N` and any interpretation `D`
of the names of the signature (decoder `dec D`), in the style of `invP_alloc` and `invP_acc`:

* `invFam_alloc`: the authority of an empty registry gives the family handle (no instance yet);
* `invFam_alloc_of`: so does the authority of a registry with instances, given their bodies;
* `invFam_register`: the body of an instance gives its token, at a mask that contains the names
  of the family (an instance may be registered twice: its body is then held twice);
* `invFam_register_fresh`: with tickets (`TicketG`), the bodies of the instances that satisfy a
  condition give an instance that satisfies it, registered for the first time, with its token and
  its ticket (the instance is chosen outside the registered ones);
* `invFam_acc`: the handle and a token open the body of the instance, with the way back;
* `invFam_lookup`: for a persistent family, the handle and a token give the body.

The level forms (`invFam_alloc_level`, `invFam_register_level`, `invFam_register_fresh_level`,
`invFam_acc_level`, `invFam_lookup_level`) are these over the cut at a level `b` above `r`, at the
decoder of the development (`LabelGS`, `NoStepIndex/Model/Ghost/Labels.lean`), in the style of
`invP_alloc_level` and `invP_acc_level` (`NoStepIndex/Model/InvTower/Invariants.lean`).

Everything is stated over any base `B` with a token interface whose authority has rank zero (the
instance hypothesis `∀ γ hs, HasRank (tokAuth γ hs) Rank.zero`); every base that has the tokens
as a component (`TokenIn H B`, `NoStepIndex/Model/Tokens/TokensTower.lean`) is one. The last
section is a sanity test on such a base: the family of heap cells `cellAt l := ∃ v, l ↦ v`, of
rank zero, is allocated from the free registries, a location is registered, and the token of a
location and the family handle show that the location is allocated in the heap.

What is not here: removing an instance from a family (a token is never revoked), and families
whose instances have ranks that depend on the instance (the rank of the body would have to bound
them all, as for any binder, `NoStepIndex/Model/Tower/HasRank.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Pred Registry

universe u v w

section
/- The authority is written `TokenG.tokAuth` here: the binder is elaborated again in every
declaration, and inside `HasRank.invFam` the bare `tokAuth` would also name the instance
`HasRank.tokAuth` of `NoStepIndex/Model/Tokens/TokensTower.lean`. -/
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {H : Type w}
  [TokenG (IProp I B GF) H]
  [∀ γ (hs : List H), HasRank (TokenG.tokAuth γ hs : IProp I B GF) Rank.zero]

/-- The invariant of a family: the bodies of all registered instances. -/
def invFam (N : Name → Prop) (γ : Nat) (P : H → IProp I B GF) {r : I} [∀ h, HasRank (P h) r] :
    IProp I B GF :=
  invP N iprop(∃ hs : List H, tokAuth γ hs ∗ [∗list] h ∈ hs, P h) (r := r)

variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {S E : NSet (IName I)}
  {N : Name → Prop} {γ : Nat} {P : H → IProp I B GF} {r : I} [∀ h, HasRank (P h) r]

/-- The unfolding of the family handle: an invariant handle, at the rank `r` of the family. -/
theorem invFam_eq :
    invFam N γ P = invP N iprop(∃ hs : List H, tokAuth γ hs ∗ [∗list] h ∈ hs, P h) (r := r) :=
  rfl

/-- The family handle is persistent. -/
instance invFam_persistent : Persistent (invFam N γ P) := invP_persistent

/-- The family handle of a family of rank `r` has rank `Rank.succ r` (computed through `RankEq`,
as for `invP`). -/
instance HasRank.invFam {t : I} [RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invFam N γ P) t :=
  HasRank.invP

/-- Allocation with initial instances: the authority of a registry whose instances are `hs`,
with their bodies, gives the handle of the family. With `TokenG.tokAuth_alloc_list` the bodies
of the initial instances are proved under the tokens of all of them. -/
theorem invFam_alloc_of (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (hs : List H) :
    iprop(TokenG.tokAuth γ hs ∗ [∗list] h ∈ hs, P h) ⊢ fupd S (dec D) E E (invFam N γ P) := by
  refine Entails.trans ?_ (invP_alloc hN hS)
  iintro ⟨Hauth, Hbig⟩
  iexists hs
  isplitl [Hauth]
  · iexact Hauth
  · iexact Hbig

/-- Allocation: the authority of an empty registry `γ` gives the family handle, over any domain
`S` that contains the names of rank `r` in `N`, for a namespace `N` with infinitely many names
(`invFam_alloc_of` with no instance). -/
theorem invFam_alloc (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    tokAuth γ [] ⊢ fupd S (dec D) E E (invFam N γ P) :=
  (sep_emp.2.trans (sep_mono_right BigSepL.bigSepL_nil.2)).trans (invFam_alloc_of hN hS [])

/-- Registration: the body of the instance `h` gives its token, at a mask `E` that contains the
names of the family. -/
theorem invFam_register (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E)
    (h : H) : invFam N γ P ∗ P h ⊢ fupd S (dec D) E E (tok γ h) := by
  rw [invFam_eq]
  iintro ⟨#Hinv, HP⟩
  imod invP_acc (D := D) hS hE $$ Hinv with ⟨⟨%hs, Hauth, Hbig⟩, Hclose⟩
  imod TokenG.tokAuth_alloc h $$ Hauth with ⟨Hauth, #Htok⟩
  imod Hclose $$ [Hauth HP Hbig]
  · iexists (h :: hs)
    isplitl [Hauth]
    · iexact Hauth
    · iapply BigSepL.bigSepL_cons.2
      isplitl [HP]
      · iexact HP
      · iexact Hbig
  imodintro
  iexact Htok

/-- **Registration of a fresh instance, with its ticket.** For a condition `C` that some
instance outside every list of instances satisfies (`hC`), the family handle and the bodies of
all the instances that satisfy `C` give an instance `h` that satisfies `C`, registered for the
first time, with its token and its ticket (`TicketG.tokAuth_alloc_tkt`), at a mask `E` that
contains the names of the family. The instance is chosen when the family is opened, outside the
registered ones; only its body is stored. -/
theorem invFam_register_fresh [TicketG (IProp I B GF) H] {C : H → Prop}
    (hC : ∀ hs : List H, ∃ h, h ∉ hs ∧ C h) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invFam N γ P ∗ (∀ h, ⌜C h⌝ -∗ P h) ⊢
      fupd S (dec D) E E iprop(∃ h, ⌜C h⌝ ∗ tok γ h ∗ tkt γ h) := by
  rw [invFam_eq]
  iintro ⟨#Hinv, HP⟩
  imod invP_acc (D := D) hS hE $$ Hinv with ⟨⟨%hs, Hauth, Hbig⟩, Hclose⟩
  obtain ⟨h, hh, hCh⟩ := hC hs
  imod TicketG.tokAuth_alloc_tkt hh $$ Hauth with ⟨Hauth, #Htok, Htkt⟩
  imod Hclose $$ [Hauth HP Hbig]
  · iexists (h :: hs)
    isplitl [Hauth]
    · iexact Hauth
    · iapply BigSepL.bigSepL_cons.2
      isplitl [HP]
      · iapply HP
        ipureintro
        exact hCh
      · iexact Hbig
  imodintro
  iexists h
  isplitr
  · ipureintro
    exact hCh
  isplitr
  · iexact Htok
  · iexact Htkt

/-- **The accessor.** Opening the family handle with the token of `h`, at a mask `E` that contains
the names of the family, yields the body `P h` itself (no later) and a way to close it with
`P h`: the shape of `invP_acc` for `invP N (P h)`. -/
theorem invFam_acc (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E)
    {h : H} :
    invFam N γ P ∗ tok γ h ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(P h ∗ (P h -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  rw [invFam_eq]
  iintro ⟨#Hinv, #Htok⟩
  imod invP_acc (D := D) hS hE $$ Hinv with ⟨⟨%hs, Hauth, Hbig⟩, Hclose⟩
  ihave ⟨Hauth, %hmem⟩ := TokenG.tokAuth_tok_mem $$ [Hauth]
  · isplitl [Hauth]
    · iexact Hauth
    · iexact Htok
  icases BigSepL.bigSepL_mem_acc hmem $$ Hbig with ⟨HP, Hback⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · iintro HP
    iapply Hclose
    iexists hs
    isplitl [Hauth]
    · iexact Hauth
    · iapply Hback
      iexact HP

/-- Lookup: for a persistent family, the family handle and the token of `h` give the body
`P h`, at a mask `E` that contains the names of the family. -/
theorem invFam_lookup [∀ h, Persistent (P h)] (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) {h : H} :
    invFam N γ P ∗ tok γ h ⊢ fupd S (dec D) E E (P h) := by
  iintro H
  imod invFam_acc (D := D) hS hE $$ H with ⟨#HP, Hclose⟩
  imod Hclose $$ HP
  imodintro
  iexact HP

/-! ## At a level -/

variable [LabelGS I B GF U] {b : I}

/-- Allocation at a level: the authority of an empty registry gives the handle of a family of a
rank `r` below the level `b`, for a namespace with infinitely many names. -/
theorem invFam_alloc_level (hb : r < b) (hN : NSet.Infinite N) :
    tokAuth γ [] ⊢ fupd (cut b) (dec LabelGS.interp) E E (invFam N γ P) :=
  invFam_alloc hN (nspace_subset_cut hb)

/-- Allocation with initial instances at a level (`invFam_alloc_of`). -/
theorem invFam_alloc_of_level (hb : r < b) (hN : NSet.Infinite N)
    (hs : List H) :
    iprop(tokAuth γ hs ∗ [∗list] h ∈ hs, P h) ⊢
      fupd (cut b) (dec LabelGS.interp) E E (invFam N γ P) :=
  invFam_alloc_of hN (nspace_subset_cut hb) hs

/-- Registration at a level: the body of the instance `h` of a family of a rank `r` below the
level `b` gives its token, at a mask that contains the names of the family. -/
theorem invFam_register_level (hb : r < b) (hE : NSet.Subset (nspace r N) E) (h : H) :
    invFam N γ P ∗ P h ⊢ fupd (cut b) (dec LabelGS.interp) E E (tok γ h) :=
  invFam_register (nspace_subset_cut hb) hE h

/-- Registration of a fresh instance with its ticket at a level (`invFam_register_fresh`). -/
theorem invFam_register_fresh_level [TicketG (IProp I B GF) H] {C : H → Prop} (hb : r < b)
    (hC : ∀ hs : List H, ∃ h, h ∉ hs ∧ C h) (hE : NSet.Subset (nspace r N) E) :
    invFam N γ P ∗ (∀ h, ⌜C h⌝ -∗ P h) ⊢
      fupd (cut b) (dec LabelGS.interp) E E iprop(∃ h, ⌜C h⌝ ∗ tok γ h ∗ tkt γ h) :=
  invFam_register_fresh hC (nspace_subset_cut hb) hE

/-- The accessor at a level: opening the handle of a family of a rank `r` below the level `b`
with the token of `h`, at a mask `E` that contains its names, yields the body `P h` and a way to
close it with `P h`. -/
theorem invFam_acc_level (hb : r < b) (hE : NSet.Subset (nspace r N) E) {h : H} :
    invFam N γ P ∗ tok γ h ⊢ fupd (cut b) (dec LabelGS.interp) E (NSet.diff E (nspace r N))
      iprop(P h ∗ (P h -∗ fupd (cut b) (dec LabelGS.interp) (NSet.diff E (nspace r N)) E emp)) :=
  invFam_acc (nspace_subset_cut hb) hE

/-- Lookup at a level: for a persistent family of a rank `r` below the level `b`, the family
handle and the token of `h` give the body `P h`. -/
theorem invFam_lookup_level [∀ h, Persistent (P h)] (hb : r < b)
    (hE : NSet.Subset (nspace r N) E) {h : H} :
    invFam N γ P ∗ tok γ h ⊢ fupd (cut b) (dec LabelGS.interp) E E (P h) :=
  invFam_lookup (nspace_subset_cut hb) hE

end

/-! ## Sanity test: a family of heap cells

On the base `HeapCam Loc Val × RegCam Loc`, which has the heap and the tokens as components
(`NoStepIndex/Model/Tokens/TokensTower.lean`), the family `cellAt l := ∃ v, l ↦ v` of heap cells,
indexed by locations, at rank zero. -/

namespace InvFamTest

variable {I : Type u} [Rank I] {Loc Val : Type v} {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The base of the test: the heap, with a registry of locations. -/
abbrev Base (Loc Val : Type u) : Type u := HeapCam Loc Val × RegCam Loc

/-- The family of heap cells: the location `l` holds some value. -/
abbrev cellAt (l : Loc) : IProp I (Base Loc Val) GF := iprop(∃ v, HeapG.pointsTo l v)

variable {D : (r : I) → U (Carrier (Base Loc Val) GF r) → IProp I (Base Loc Val) GF}
  {S E : NSet (IName I)} {N : Name → Prop}

/-- The rank of the family is found: the handle has rank `Rank.succ Rank.zero`. -/
example (γ : Nat) :
    HasRank (invFam N γ (cellAt (I := I) (Loc := Loc) (Val := Val) (GF := GF)))
      (Rank.succ Rank.zero) :=
  inferInstance

/-- Allocate the family from the free registries (taking the registry `0`), and register the
cell `l`. -/
example (hN : NSet.Infinite N) (hS : NSet.Subset (nspace Rank.zero N) S)
    (hE : NSet.Subset (nspace Rank.zero N) E) (l : Loc) (v : Val) :
    (tokFree [] ∗ HeapG.pointsTo l v : IProp I (Base Loc Val) GF) ⊢
      fupd S (dec D) E E iprop(tokFree [0] ∗ invFam N 0 (cellAt (Val := Val)) ∗ tok 0 l) := by
  iintro ⟨Hfree, Hl⟩
  ihave ⟨Hfree, Hauth⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  imod invFam_alloc (D := D) (E := E) (P := cellAt (Val := Val)) hN hS $$ Hauth with #Hinv
  imod invFam_register (D := D) hS hE l $$ [Hl] with #Htok
  · isplitr
    · iexact Hinv
    · iexists v
      iexact Hl
  imodintro
  isplitl [Hfree]
  · iexact Hfree
  · isplitr
    · iexact Hinv
    · iexact Htok

/-- Access: with the family handle, the token of `l` shows that `l` is allocated in the heap. -/
example (hS : NSet.Subset (nspace Rank.zero N) S) (hE : NSet.Subset (nspace Rank.zero N) E)
    (σ : Heap Loc Val) (γ : Nat) (l : Loc) :
    (HeapG.heapInterp σ ∗ invFam N γ (cellAt (Val := Val)) ∗ tok γ l : IProp I (Base Loc Val) GF) ⊢
      fupd S (dec D) E E iprop(HeapG.heapInterp σ ∗ ⌜∃ v, σ l = some v⌝) := by
  iintro ⟨Hσ, #Hinv, #Htok⟩
  imod invFam_acc (D := D) (γ := γ) (P := cellAt (Val := Val)) (h := l) hS hE $$ [Hinv Htok]
    with ⟨⟨%v, Hl⟩, Hclose⟩
  · isplitl
    · iexact Hinv
    · iexact Htok
  ihave ⟨%hv, Hσ, Hl⟩ :
      iprop(⌜σ l = some v⌝ ∧ (HeapG.heapInterp σ ∗ HeapG.pointsTo l v)) $$ [Hσ Hl]
  · isplit
    · iapply HeapG.pointsTo_lookup
      isplitl [Hσ]
      · iexact Hσ
      · iexact Hl
    · isplitl [Hσ]
      · iexact Hσ
      · iexact Hl
  imod Hclose $$ [Hl]
  · iexists v
    iexact Hl
  imodintro
  isplitl [Hσ]
  · iexact Hσ
  · ipureintro
    exact ⟨v, hv⟩

/-- A persistent family at a level: the handles `invP N' (cellAt l)` of the invariants of the
cells, of rank `Rank.succ Rank.zero`. The token of `l` (rank zero) and the family handle (rank
`Rank.succ (Rank.succ Rank.zero)`) give the handle of the cell `l`, at any level above the rank of
the family. -/
example [LabelGS I (Base Loc Val) GF U] {b : I} {N' : Name → Prop}
    (hb : Rank.succ Rank.zero < b) (hE : NSet.Subset (nspace (Rank.succ Rank.zero) N) E)
    (γ : Nat) (l : Loc) :
    (invFam N γ (fun l => invP N' (cellAt (Val := Val) l)) ∗ tok γ l :
        IProp I (Base Loc Val) GF) ⊢
      fupd (cut b) (dec LabelGS.interp) E E (invP N' (cellAt l)) :=
  invFam_lookup_level hb hE

end InvFamTest

end NoStepIndex

end

end
