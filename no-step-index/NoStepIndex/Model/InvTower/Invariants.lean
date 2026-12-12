import NoStepIndex.Model.Tower.Cut

/-! # Invariants of the tower: what the client writes

The invariant library (`NoStepIndex/Model/Inv/Invariants.lean`) instantiated in the tower at the
decoder `dec D` (`NoStepIndex/Model/Tower/Decoder.lean`), in the form a client uses
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §3–§4):

* `invP N P`: the invariant with body `P` in the namespace `N` of local names. Its rank `r` is the
  one found for `P` by instance search (`HasRank P r`); its name is a fresh name of rank `r` in
  `N` (`nspace r N`), registered with the native label of the representative of `P`. The handle
  has rank `Rank.succ r` (`HasRank.invP`), so it can itself be stored in an invariant above `r`.
* `invP_alloc` and `invP_acc`: allocation from the body, and the accessor (`invP_alloc_open`:
  allocation with the body given at the closing). Opening yields `P`
  itself; there is no later. Both hold over any domain that contains the invariant's names (a cut
  above `r`, or the whole domain `NSet.univ`) and at any interpretation `D` of the application
  labels. Allocation needs an infinite namespace (`NSet.Infinite N`: a fresh name outside any
  list); the namespace of all the local names is one (`NSet.infinite_univ`), and so are those of
  the even and of the odd local names (`NSet.infinite_even`, `NSet.infinite_odd`).
* `tag_native_agree`: two native tags of one name agree exactly on their propositions (a saved
  proposition with exact agreement, no later); so do two handles in a namespace of one name
  (`invP_agree_single`).
* In the model, the point world of the tag of one name owns the handle of its body and no handle
  of another body (`invP_holds_cell`, `eq_of_invP_holds_cell`): handles of different bodies do
  not entail each other, even when one body entails the other (`not_invP_entails`).
* `invU N r u`: the invariant of the application label `u : U (Carrier B U r)` of rank `r` (which
  may carry raw predicates of rank `r`), whose body is `D r u` (`invU_alloc`, `invU_acc`;
  `invU_alloc_open`: allocation with the body given at the closing; `invU_alloc_self`:
  allocation from a body that may use the handle of the invariant itself).
* `inv_nspace`: an invariant in a namespace of rank `r` is a tag at some name `(r, i)`.
* `invU_alloc_dep`: a fresh name `(r, i)` registered with an application label `u i` that
  mentions the name itself, the body being established after the tag is known
  (`docs/positive-recursion-and-wp-inside-invariants.md`, §3; used for self-referential lookups
  in `NoStepIndex/Examples/Model/Labels/Lookup.lean`).
* Handles and floors: the handle of an invariant whose body has the rank `r` owns a tag of a name
  of rank `r` (`invP_entails_exists_tag`), so its floor at `r` is `False` (`floor_invP`) and it
  does not fit at `r` (`not_fits_invP`). This is the restriction that keeps storage well
  founded: the proof of a proposition stored at `r` cannot assume the handle of the invariant that
  stores it.
* The decoder of the development: the class `InvGS I B U` fixes once a stratified interpretation
  of the application labels, which every judgment of the development uses (like Iris's `Σ`, it is
  chosen at adequacy). At a level `b` (the cut `cut b` at the decoder `dec InvGS.interp`),
  invariants of a rank below `b` are allocated and opened with no condition on the domain
  (`invP_alloc_level`, `invP_acc_level`).

This file builds on the invariant library (`NoStepIndex/Model/Inv/Invariants.lean`), the decoder of
the tower and what fits at a cut (`NoStepIndex/Model/Tower/Cut.lean`); it mentions no program. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry

universe u v

/-! ## Namespaces of a rank -/

section nspace

variable {I : Type u}

/-- The names of rank `r` whose local name is in `N`. -/
def nspace (r : I) (N : Name → Prop) : NSet (IName I) := fun k => k.1 = r ∧ N k.2

variable {r s : I} {N M : Name → Prop}

/-- Every namespace is in the whole domain (`NSet.subset_univ`). -/
theorem nspace_subset_univ : NSet.Subset (nspace r N) NSet.univ :=
  NSet.subset_univ _

/-- Namespaces of different ranks are disjoint. -/
theorem nspace_disjoint_of_ne (h : r ≠ s) : NSet.Disjoint (nspace r N) (nspace s M) :=
  fun _ hr hs => h (hr.1.symm.trans hs.1)

/-- The names of two namespaces of rank `r` are the names of one namespace of rank `r`, whose
local names are those of either. -/
theorem nspace_union (r : I) (N₁ N₂ : Name → Prop) :
    NSet.union (nspace r N₁) (nspace r N₂) = nspace r (fun i => N₁ i ∨ N₂ i) := by
  funext k
  exact propext ⟨fun h => h.elim (fun h => ⟨h.1, .inl h.2⟩) (fun h => ⟨h.1, .inr h.2⟩),
    fun h => h.2.elim (fun h' => .inl ⟨h.1, h'⟩) (fun h' => .inr ⟨h.1, h'⟩)⟩

variable [Rank I] {a b : I}

/-- The names of rank `r` are below every rank above `r`. -/
theorem nspace_subset_cut (h : r < b) : NSet.Subset (nspace r N) (cut b) :=
  fun k hk => show k.1 < b from hk.1 ▸ h

/-- The names of rank `r` are in the interval of the names of rank in `[a, b)` when
`a ≤ r < b`. -/
theorem nspace_subset_diff_cut (h₁ : a ≤ r) (h₂ : r < b) :
    NSet.Subset (nspace r N) (NSet.diff (cut b) (cut a)) :=
  fun k hk => ⟨nspace_subset_cut h₂ k hk,
    fun h => Rank.not_lt_of_le h₁ (hk.1 ▸ show k.1 < a from h)⟩

/-- The names of a nonempty namespace of rank `r` are not all below `b` when `b ≤ r`. -/
theorem nspace_not_subset_cut (hN : ∃ i, N i) (h : b ≤ r) :
    ¬NSet.Subset (nspace r N) (cut b) :=
  fun hS => let ⟨i, hi⟩ := hN; Rank.not_lt_of_le h (hS (r, i) ⟨rfl, hi⟩)

/-- The namespace of rank `r` is in the cut at `b` with the namespace of another rank removed. -/
theorem nspace_subset_cut_diff (h : r < b) (hrs : r ≠ s) :
    NSet.Subset (nspace r N) (NSet.diff (cut b) (nspace s M)) :=
  NSet.subset_diff_of_disjoint (nspace_subset_cut h) (nspace_disjoint_of_ne hrs)

end nspace

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

/-! ## Invariants with a native body -/

/-- The invariant with body `P` in the namespace `N` of local names; its rank is the one found
for `P`. The registered label is the representative of `P` (native storage). -/
def invP (N : Name → Prop) (P : IProp I B U) {r : I} [HasRank P r] : IProp I B U :=
  inv (nspace r N) ⟨r, .inl (repr r P)⟩

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {S E : NSet (IName I)} {N : Name → Prop}
  {P Q : IProp I B U} {r : I}

/-- The invariant handle is persistent. -/
instance invP_persistent [HasRank P r] : Persistent (invP N P (r := r)) :=
  inv_persistent _ _

/-- The invariant handle of a body of rank `r` has rank `Rank.succ r` (computed through `RankEq`,
as for a cell, so that it can be ranked under a binder). -/
instance HasRank.invP {t : I} [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invP N P (r := r)) t :=
  ⟨e.eq ▸ fits_inv (nspace_subset_cut (Rank.lt_succ r))⟩

/-- The native label of a body decodes to the body. -/
theorem dec_invP_label [HasRank P r] : dec D ⟨r, .inl (repr r P)⟩ = P :=
  dec_native HasRank.fits

/-- A namespace with infinitely many names has a fresh name of rank `r` outside any list,
admitting any label of rank `r` that depends on the local name. -/
theorem nspace_fresh_dep (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (x : Name → LabelAt B U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B U) k ⟨r, x k.2⟩ := by
  intro l
  obtain ⟨i, hi, hNi⟩ := hN (l.map Prod.snd)
  exact ⟨(r, i), fun hl => hi (List.mem_map.mpr ⟨_, hl, rfl⟩), hS _ ⟨rfl, hNi⟩,
    ⟨rfl, hNi⟩, rfl⟩

/-- A namespace with infinitely many names has a fresh name of rank `r` outside any list,
admitting any label of rank `r` (`nspace_fresh_dep` at a constant label). -/
theorem nspace_fresh (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (x : LabelAt B U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B U) k ⟨r, x⟩ :=
  nspace_fresh_dep hN hS fun _ => x

/-- Allocation: the body `P` gives the invariant `invP N P`, over any domain `S` that contains
the names of rank `r` in `N`, for a namespace `N` with infinitely many names. -/
theorem invP_alloc [HasRank P r] (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) : P ⊢ fupd S (dec D) E E (invP N P) := by
  have h := inv_alloc (S := S) (d := dec D) (E := E) (N := nspace r N)
    (c := ⟨r, .inl (repr r P)⟩) (nspace_fresh hN hS _)
  rwa [dec_invP_label] at h

/-- Allocation of an open invariant: `invP N P` with its names removed from the mask `E`, and the
body `P` given when it is closed. -/
theorem invP_alloc_open [HasRank P r] (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(invP N P ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  have h := inv_alloc_open (S := S) (d := dec D) (E := E) (N := nspace r N)
    (c := ⟨r, .inl (repr r P)⟩) (nspace_fresh hN hS _) hE
  rwa [dec_invP_label] at h

/-- The accessor: opening `invP N P` at a mask `E` containing its names yields the body `P` itself
(no later) and a way to close it with `P`, over any domain `S` that contains its names. -/
theorem invP_acc [HasRank P r] (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invP N P ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(P ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  have h := inv_acc (S := S) (d := dec D) (E := E) (N := nspace r N)
    (c := ⟨r, .inl (repr r P)⟩) hS hE
  rwa [dec_invP_label] at h

/-! ## Higher-order ghost state: native tags agree exactly -/

/-- Two native tags of one name agree on their propositions, exactly: a saved proposition with
no later. -/
theorem tag_native_agree {k : IName I} (hP : Fits r P) (hQ : Fits r Q) :
    Registry.tag k ⟨r, .inl (repr r P)⟩ ∗ Registry.tag k ⟨r, .inl (repr r Q)⟩ ⊢
      (iprop(⌜P = Q⌝) : IProp I B U) :=
  tag_agree.trans <| pure_mono fun h => repr_inj hP hQ <| by
    simpa using h

/-- Two handles in a namespace of one local name `i` agree exactly on their bodies (of one rank):
both are tags of the one name `(r, i)`. -/
theorem invP_agree_single [HasRank P r] [HasRank Q r] {i : Name} :
    invP (· = i) P ∗ invP (· = i) Q ⊢ (iprop(⌜P = Q⌝) : IProp I B U) := by
  unfold invP inv
  iintro ⟨⟨%k, %hk, Hk⟩, ⟨%k', %hk', Hk'⟩⟩
  obtain rfl : k = k' := Prod.ext (hk.1.trans hk'.1.symm) (hk.2.trans hk'.2.symm)
  iapply tag_native_agree HasRank.fits HasRank.fits
  isplitl [Hk]
  · iexact Hk
  · iexact Hk'

/-! ## The handle in the model

A handle is a tag of some name of its namespace, so the point world of the tag of one name
(`World.cell`) owns the handle of that tag's body and no handle of another body
(`not_invP_entails`). -/

/-- The tag of a name `i ∈ N` carrying the representative of `P` gives the handle `invP N P`. -/
theorem invP_of_tagAt [HasRank P r] {i : Name} (hi : N i) :
    tagAt r i (.inl (repr r P)) ⊢ invP N P := by
  unfold invP inv
  iintro #H
  iexists (r, i)
  isplitr
  · ipureintro; exact ⟨rfl, hi⟩
  · iapply tag_mk.2; iexact H

/-- The handle `invP N P` is the tag of some name `i ∈ N` carrying the representative of `P`. -/
theorem invP_exists_tagAt [HasRank P r] :
    invP N P ⊢ ∃ i, ⌜N i⌝ ∧ tagAt r i (.inl (repr r P)) := by
  unfold invP inv
  iintro ⟨%k, %hk, H⟩
  obtain ⟨s, i⟩ := k
  obtain ⟨rfl, hi⟩ := hk
  iexists i
  isplit
  · ipureintro; exact hi
  · iapply tag_mk.1; iexact H

/-- The handle `invP N P` holds at the point world of its label at a name `i ∈ N`. -/
theorem invP_holds_cell [HasRank P r] {i : Name} (hi : N i) :
    (invP N P).holds (World.cell r i (Cell.tag (.inl (repr r P)))) :=
  invP_of_tagAt hi _ tagAt_holds_cell

/-- A handle of a body `Q` of rank `r` holding at the point world of the label of a body `P` of
rank `r` has the body `P`. -/
theorem eq_of_invP_holds_cell [HasRank P r] [HasRank Q r] {i : Name}
    (h : (invP N Q).holds (World.cell r i (Cell.tag (.inl (repr r P))))) : Q = P := by
  obtain ⟨j, -, hj⟩ := Pred.exists_holds.1 (invP_exists_tagAt _ h)
  exact repr_inj HasRank.fits HasRank.fits (Sum.inl.inj (eq_of_tagAt_holds_cell hj).2)

/-- A handle does not entail the handle of another body of the same rank, in any namespace: the
point world of its label owns the first and not the second. (Exact agreement distinguishes
unequal bodies, even when one entails the other.) -/
theorem not_invP_entails {N' : Name → Prop} [HasRank P r] [HasRank Q r] (hN : ∃ i, N i)
    (hPQ : P ≠ Q) : ¬(invP N P ⊢ invP N' Q) := fun h =>
  let ⟨_, hi⟩ := hN
  hPQ (eq_of_invP_holds_cell (h _ (invP_holds_cell hi))).symm

/-! ## Invariants with an application label -/

/-- The invariant of the application label `u` of rank `r` in the namespace `N`; its body is
`D r u` for the interpretation `D` of the world satisfaction it is opened against. -/
def invU (N : Name → Prop) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
  inv (nspace r N) ⟨r, .inr u⟩

/-- The invariant handle is persistent. -/
instance invU_persistent (u : U (Carrier B U r)) : Persistent (invU (B := B) N r u) :=
  inv_persistent _ _

/-- The invariant handle of an application label of rank `r` has rank `Rank.succ r`. -/
instance HasRank.invU {t : I} (u : U (Carrier B U r)) [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invU (B := B) N r u) t :=
  ⟨e.eq ▸ fits_inv (nspace_subset_cut (Rank.lt_succ r))⟩

/-- Allocation from the interpretation `D r u` of the label. -/
theorem invU_alloc (u : U (Carrier B U r)) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) : D r u ⊢ fupd S (dec D) E E (invU N r u) :=
  inv_alloc (S := S) (d := dec D) (E := E) (N := nspace r N) (c := ⟨r, .inr u⟩)
    (nspace_fresh hN hS _)

/-- Allocation of an open invariant of an application label: `invU N r u` with its names removed
from the mask `E`, and the interpretation `D r u` given when it is closed. -/
theorem invU_alloc_open (u : U (Carrier B U r)) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(invU N r u ∗ (D r u -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  inv_alloc_open (S := S) (d := dec D) (E := E) (N := nspace r N) (c := ⟨r, .inr u⟩)
    (nspace_fresh hN hS _) hE

/-- The accessor: opening yields the interpretation `D r u` of the label. -/
theorem invU_acc (u : U (Carrier B U r)) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invU N r u ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(D r u ∗ (D r u -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  inv_acc (S := S) (d := dec D) (E := E) (N := nspace r N) (c := ⟨r, .inr u⟩) hS hE

/-! ## Names in a namespace of a rank, and labels that depend on them -/

/-- An invariant in a namespace of rank `r` is a tag at a name `(r, i)` with `i` in the
namespace: the rank of the name is known, only its local name is hidden. -/
theorem inv_nspace (c : Label I B U) :
    inv (PROP := IProp I B U) (nspace r N) c ⊣⊢ iprop(∃ i, ⌜N i⌝ ∗ Registry.tag (r, i) c) := by
  unfold inv
  constructor
  · iintro ⟨%k, %hk, #Ht⟩
    obtain ⟨s, i⟩ := k
    obtain ⟨hs, hi⟩ := hk
    cases hs
    iexists i
    isplitr
    · ipureintro; exact hi
    · iexact Ht
  · iintro ⟨%i, %hi, #Ht⟩
    iexists (r, i)
    isplitr
    · ipureintro; exact ⟨rfl, hi⟩
    · iexact Ht

/-- An invariant with a native body is a tag at a name `(r, i)` with `i` in the namespace. -/
theorem invP_nspace [HasRank P r] :
    invP N P ⊣⊢ iprop(∃ i, ⌜N i⌝ ∗ Registry.tag (r, i) ⟨r, .inl (repr r P)⟩) :=
  inv_nspace _

/-- An invariant with an application label is a tag at a name `(r, i)` with `i` in the
namespace. -/
theorem invU_nspace (u : U (Carrier B U r)) :
    invU N r u ⊣⊢ iprop(∃ i, ⌜N i⌝ ∗ Registry.tag (r, i) ⟨r, .inr u⟩) :=
  inv_nspace _

/-- Name-dependent allocation of an application label: a fresh name `(r, i)` with `i` in the
namespace `N` is registered with the application label `u i`, which may mention the local name
`i` itself; the body `D r (u i)` is established after the name and its tag are known. -/
theorem invU_alloc_dep (u : Name → U (Carrier B U r)) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    (∀ i, ⌜N i⌝ -∗ Registry.tag (r, i) ⟨r, .inr (u i)⟩ -∗ D r (u i)) ⊢
      fupd S (dec D) E E iprop(∃ i, ⌜N i⌝ ∗ Registry.tag (r, i) ⟨r, .inr (u i)⟩) := by
  have h := inv_alloc_dep (S := S) (d := dec D) (E := E) (N := nspace r N)
    (fun k => ⟨r, .inr (u k.2)⟩) (nspace_fresh_dep hN hS fun i => .inr (u i))
  refine Entails.trans ?_ (h.trans (fupd_mono ?_))
  · show _ ⊢ ∀ k, ⌜nspace r N k⌝ -∗ Registry.tag k ⟨r, .inr (u k.2)⟩ -∗ D r (u k.2)
    iintro Hd %k %hk Ht
    obtain ⟨s, i⟩ := k
    obtain ⟨hs, hi⟩ := hk
    cases hs
    iapply Hd $$ %i %hi Ht
  · iintro ⟨%k, %hk, #Ht⟩
    obtain ⟨s, i⟩ := k
    obtain ⟨hs, hi⟩ := hk
    cases hs
    iexists i
    isplitr
    · ipureintro; exact hi
    · iexact Ht

/-- **Allocation from the handle.** The invariant of an application label from an interpretation
that may use the handle of that invariant: the name is registered first, and the body is
established with its tag at hand (`invU_alloc_dep` at a constant label). No mask is asked for. -/
theorem invU_alloc_self (u : U (Carrier B U r)) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    (invU N r u -∗ D r u) ⊢ fupd S (dec D) E E (invU N r u) := by
  refine Entails.trans ?_ ((invU_alloc_dep (D := D) (E := E) (fun _ => u) hN hS).trans
    (fupd_mono (invU_nspace u).2))
  iintro Hd %i %hi #Ht
  iapply Hd
  iapply (invU_nspace u).2
  iexists i
  isplitr
  · ipureintro; exact hi
  · iexact Ht

/-! ## Handles and floors

The truncation below `r` erases the registry cells of rank `r`, so the floor at `r` of a
proposition that owns a tag of a name of rank `r` is `False` (`floor_of_entails_exists_tag`,
`NoStepIndex/Model/Tower/Cut.lean`). The handle of an invariant whose body has the rank `r` is such a
proposition. -/

/-- The handle of an invariant whose body has the rank `r` owns a tag of a name of rank `r`. -/
theorem invP_entails_exists_tag [HasRank P r] :
    invP N P ⊢ ∃ (k : IName I) (c : Label I B U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro Hinv
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- **The floor at `r` of the handle of an invariant of rank `r` is `False`.** Storing a handle
as its floor at the rank of its body is possible and useless. -/
theorem floor_invP [HasRank P r] : floor r (invP N P) ⊢ iprop(False) :=
  floor_of_entails_exists_tag invP_entails_exists_tag

/-- **The handle of an invariant of rank `r` does not fit at `r`** (for a nonempty namespace): it
would be its own floor (`Fits.iff_floor_eq`), which is `False` (`floor_invP`), while it holds at
the point world of its tag. -/
theorem not_fits_invP [HasRank P r] (hN : ∃ i, N i) : ¬Fits r (invP N P) := fun hF => by
  obtain ⟨i, hi⟩ := hN
  have h := floor_invP (N := N) (P := P)
  rw [Fits.iff_floor_eq.1 hF] at h
  exact Pred.false_holds (h _ (invP_holds_cell hi))

end

/-! ## The decoder of the development -/

/-- The interpretation of the application labels of the development: the one decoder that every
judgment of the development uses. -/
class InvGS (I : Type u) [Rank I] (B : Type v) [UCMRA B] (U : Type (max u v) → Type (max u v)) where
  /-- The interpretation of the application labels. -/
  interp : (r : I) → U (Carrier B U r) → IProp I B U
  /-- The interpretation is stratified: an application label of rank `r` fits at
  `Rank.succ r`. -/
  [stratified : Stratified interp]

attribute [instance] InvGS.stratified

section level

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
  [InvGS I B U]
  {N : Name → Prop} {P : IProp I B U} {E : NSet (IName I)} {r b : I}

/-- Allocation at a level: the body `P`, of a rank `r` below the level `b`, gives the invariant
`invP N P` over the cut at `b`, at the decoder of the development, for a namespace with infinitely
many names (`invP_alloc`). -/
theorem invP_alloc_level [HasRank P r] (h : r < b) (hN : NSet.Infinite N) :
    P ⊢ fupd (cut b) (dec InvGS.interp) E E (invP N P) :=
  invP_alloc hN (nspace_subset_cut h)

/-- The accessor at a level: opening `invP N P`, of a rank `r` below the level `b`, over the cut
at `b`, at the decoder of the development, at a mask `E` that contains its names, yields the body
`P` and a way to close it with `P` (`invP_acc`). -/
theorem invP_acc_level [HasRank P r] (h : r < b) (hE : NSet.Subset (nspace r N) E) :
    invP N P ⊢ fupd (cut b) (dec InvGS.interp) E (NSet.diff E (nspace r N))
      iprop(P ∗ (P -∗ fupd (cut b) (dec InvGS.interp) (NSet.diff E (nspace r N)) E emp)) :=
  invP_acc (nspace_subset_cut h) hE

end level

end NoStepIndex

end
