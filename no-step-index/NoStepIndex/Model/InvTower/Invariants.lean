import NoStepIndex.Model.InvTower.Below

/-! # Invariants of the tower: what the client writes

The invariant library (`Model/Inv/Invariants.lean`) instantiated in the tower at the decoder
`dec D` (`Model/Ghost/Labels.lean`), in the form a client uses (`docs/two-foundations.md` §2):

* `invP N P`: the invariant with body `P` in the namespace `N` of local names. Its rank `r` is the
  one found for `P` by instance search (`HasRank P r`); its name is a fresh name of rank `r` in
  `N` (`nspace r N`), registered with the native label of the representative of `P`. The handle
  has rank `Rank.succ r` (`HasRank.invP`), so it can itself be stored in an invariant above `r`.
* `invP_alloc` and `invP_acc`: allocation from the body, and the accessor. Opening yields `P`
  itself; there is no later. Both hold over any domain that contains the invariant's names (the
  names below a rank above `r`, or the whole domain `NSet.univ`) and at any interpretation `D` of
  the names. Allocation needs an infinite namespace (`NSet.Infinite N`: a fresh name outside any
  list); the namespace of all the local names is one (`NSet.infinite_univ`), and so is that of
  the even local names (`NSet.infinite_even`).
* In the model, the point world of the tag of one name owns the handle of its body
  (`invP_holds_cell`).
* `invU N r u`: the invariant of the name `u : U (Carrier B GF r)` of rank `r` (which may carry
  raw predicates of rank `r`), whose body is `D r u` (`invU_alloc`, `invU_acc`;
  `invU_alloc_self`: allocation from a body that may use the handle of the invariant itself).
* `inv_nspace`: an invariant in a namespace of rank `r` is a tag at some name `(r, i)`.
* `invU_alloc_dep`: a fresh name `(r, i)` registered with a name `u i` of the signature that
  mentions the local name `i` itself, the body being established after the tag is known.
* Handles and floors: the handle of an invariant whose body has the rank `r` owns a tag of a name
  of rank `r` (`invP_entails_exists_tag`), so its floor at `r` is `False` (`floor_invP`); it holds
  at the point world of its tag and not at the unit world, so it does not fit at `r`
  (`not_fits_invP`). This is the restriction that keeps storage well founded: the proof of a
  proposition stored at `r` cannot assume the handle of the invariant that stores it.
* Over `below b`, at any decoder `dec D`, invariants of a rank below `b` are allocated and
  opened with no condition on the domain (`invP_alloc_level`, `invP_acc_level`). -/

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

/-- Namespaces of different ranks are disjoint. -/
theorem nspace_disjoint_of_ne (h : r ≠ s) : NSet.Disjoint (nspace r N) (nspace s M) :=
  fun _ hr hs => h (hr.1.symm.trans hs.1)

variable [Rank I] {a b : I}

/-- The names of rank `r` are below every rank above `r`. -/
theorem nspace_subset_below (h : r < b) : NSet.Subset (nspace r N) (below b) :=
  fun k hk => show k.1 < b from hk.1 ▸ h

/-- The names of rank `r` are in the interval of the names of rank in `[a, b)` when
`a ≤ r < b`. -/
theorem nspace_subset_diff_below (h₁ : a ≤ r) (h₂ : r < b) :
    NSet.Subset (nspace r N) (NSet.diff (below b) (below a)) :=
  fun k hk => ⟨nspace_subset_below h₂ k hk,
    fun h => Std.not_lt_of_ge h₁ (hk.1 ▸ show k.1 < a from h)⟩

/-- The names of a nonempty namespace of rank `r` are not all below `b` when `b ≤ r`. -/
theorem nspace_not_subset_below (hN : ∃ i, N i) (h : b ≤ r) :
    ¬NSet.Subset (nspace r N) (below b) :=
  fun hS => let ⟨i, hi⟩ := hN; Std.not_lt_of_ge h (hS (r, i) ⟨rfl, hi⟩)

/-- The namespace of rank `r` is in `below b` with the namespace of another rank removed. -/
theorem nspace_subset_below_diff (h : r < b) (hrs : r ≠ s) :
    NSet.Subset (nspace r N) (NSet.diff (below b) (nspace s M)) :=
  NSet.subset_diff_of_disjoint (nspace_subset_below h) (nspace_disjoint_of_ne hrs)

end nspace

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Invariants with a native body -/

/-- The invariant with body `P` in the namespace `N` of local names; its rank is the one found
for `P`. The registered label is the representative of `P` (native storage). -/
def invP (N : Name → Prop) (P : IProp I B GF) {r : I} [HasRank P r] : IProp I B GF :=
  inv (nspace r N) ⟨r, .inl (repr r P)⟩

variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {S E : NSet (IName I)} {N : Name → Prop}
  {P Q : IProp I B GF} {r : I}

/-- The invariant handle is persistent. -/
instance invP_persistent [HasRank P r] : Persistent (invP N P (r := r)) :=
  inv_persistent _ _

/-- The invariant handle of a body of rank `r` has rank `Rank.succ r` (computed through `RankEq`,
as for ownership at a rank, so that it can be ranked under a binder). -/
instance HasRank.invP {t : I} [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invP N P (r := r)) t :=
  ⟨e.eq ▸ fits_inv (nspace_subset_below (Rank.lt_succ r))⟩

omit [InvIn GF U] in
/-- The native label of a body decodes to the body. -/
theorem dec_invP_label [HasRank P r] : dec D ⟨r, .inl (repr r P)⟩ = P :=
  dec_native HasRank.fits

/-- A namespace with infinitely many names has a fresh name of rank `r` outside any list,
admitting any label of rank `r` that depends on the local name. -/
theorem nspace_fresh_dep (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (x : Name → LabelAt B GF U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B GF) k ⟨r, x k.2⟩ := by
  intro l
  obtain ⟨i, hi, hNi⟩ := hN (l.map Prod.snd)
  exact ⟨(r, i), fun hl => hi (List.mem_map.mpr ⟨_, hl, rfl⟩), hS _ ⟨rfl, hNi⟩,
    ⟨rfl, hNi⟩, rfl⟩

/-- A namespace with infinitely many names has a fresh name of rank `r` outside any list,
admitting any label of rank `r` (`nspace_fresh_dep` at a constant label). -/
theorem nspace_fresh (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (x : LabelAt B GF U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B GF) k ⟨r, x⟩ :=
  nspace_fresh_dep hN hS fun _ => x

/-- Allocation: the body `P` gives the invariant `invP N P`, over any domain `S` that contains
the names of rank `r` in `N`, for a namespace `N` with infinitely many names. -/
theorem invP_alloc [HasRank P r] (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) : P ⊢ fupd S (dec D) E E (invP N P) := by
  have h := inv_alloc (S := S) (d := dec D) (E := E) (N := nspace r N)
    (c := ⟨r, .inl (repr r P)⟩) (nspace_fresh hN hS _)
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

/-! ## The handle in the model

A handle is a tag of some name of its namespace, so the point world of the tag of one name
(`World.tagPoint`) owns the handle of that tag's body. -/

/-- The tag of a name `i ∈ N` carrying the representative of `P` gives the handle `invP N P`. -/
theorem invP_of_tagAt [HasRank P r] {i : Name} (hi : N i) :
    tagAt r i (.inl (repr r P)) ⊢ invP N P := by
  unfold invP inv
  iintro #H
  iexists (r, i)
  isplitr
  · ipureintro; exact ⟨rfl, hi⟩
  · iapply tag_mk.2; iexact H

/-- The handle `invP N P` holds at the point world of its label at a name `i ∈ N`. -/
theorem invP_holds_cell [HasRank P r] {i : Name} (hi : N i) :
    (invP N P).holds (World.tagPoint r i (.inl (repr r P))) :=
  invP_of_tagAt hi _ tagAt_holds_point

/-! ## Invariants of a name of the signature -/

/-- The invariant of the name `u` of rank `r` in the namespace `N`; its body is
`D r u` for the interpretation `D` of the world satisfaction it is opened against. -/
def invU (N : Name → Prop) (r : I) (u : U (Carrier B GF r)) : IProp I B GF :=
  inv (nspace r N) ⟨r, .inr u⟩

/-- The invariant handle is persistent. -/
instance invU_persistent (u : U (Carrier B GF r)) : Persistent (invU (B := B) N r u) :=
  inv_persistent _ _

/-- The invariant handle of a name of rank `r` has rank `Rank.succ r`. -/
instance HasRank.invU {t : I} (u : U (Carrier B GF r)) [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invU (B := B) N r u) t :=
  ⟨e.eq ▸ fits_inv (nspace_subset_below (Rank.lt_succ r))⟩

/-- Allocation from the interpretation `D r u` of the label. -/
theorem invU_alloc (u : U (Carrier B GF r)) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) : D r u ⊢ fupd S (dec D) E E (invU N r u) :=
  inv_alloc (S := S) (d := dec D) (E := E) (N := nspace r N) (c := ⟨r, .inr u⟩)
    (nspace_fresh hN hS _)

/-- The accessor: opening yields the interpretation `D r u` of the label. -/
theorem invU_acc (u : U (Carrier B GF r)) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invU N r u ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(D r u ∗ (D r u -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  inv_acc (S := S) (d := dec D) (E := E) (N := nspace r N) (c := ⟨r, .inr u⟩) hS hE

/-! ## Names in a namespace of a rank, and labels that depend on them -/

/-- An invariant in a namespace of rank `r` is a tag at a name `(r, i)` with `i` in the
namespace: the rank of the name is known, only its local name is hidden. -/
theorem inv_nspace (c : Label I B GF U) :
    inv (PROP := IProp I B GF) (nspace r N) c ⊣⊢ iprop(∃ i, ⌜N i⌝ ∗ Registry.tag (r, i) c) := by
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

/-- An invariant of a name of the signature is a tag at a name `(r, i)` with `i` in the
namespace. -/
theorem invU_nspace (u : U (Carrier B GF r)) :
    invU N r u ⊣⊢ iprop(∃ i, ⌜N i⌝ ∗ Registry.tag (r, i) ⟨r, .inr u⟩) :=
  inv_nspace _

/-- Name-dependent allocation of a name of the signature: a fresh name `(r, i)` with `i` in the
namespace `N` is registered with the name `u i` of the signature, which may mention the local
name `i` itself; the body `D r (u i)` is established after the name and its tag are known. -/
theorem invU_alloc_dep (u : Name → U (Carrier B GF r)) (hN : NSet.Infinite N)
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

/-- **Allocation from the handle.** The invariant of a name of the signature from an
interpretation that may use the handle of that invariant: the name is registered first, and the
body is established with its tag at hand (`invU_alloc_dep` at a constant label). No mask is asked
for. -/
theorem invU_alloc_self (u : U (Carrier B GF r)) (hN : NSet.Infinite N)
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
`Model/InvTower/Below.lean`). The handle of an invariant whose body has the rank `r` is
such a proposition. -/

/-- The handle of an invariant whose body has the rank `r` owns a tag of a name of rank `r`. -/
theorem invP_entails_exists_tag [HasRank P r] :
    invP N P ⊢ ∃ (k : IName I) (c : Label I B GF U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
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

/-- The unit world owns no label. -/
theorem tagAt_not_holds_unit {i : Name} {x : LabelAt B GF U r} :
    ¬(tagAt r i x).holds (unit : World I B GF) := fun h => by
  have h₁ := (World.ord_iff.mp h.2).2 r
  change (World.point _ _).2 _ ≼ₒ _ at h₁
  rw [World.point_snd_self, World.unit_snd,
    ← Component.inj_unit (A := Over U RegF (Carrier B GF r)) (B := GF (Carrier B GF r))] at h₁
  have h₂ := Component.ord_of_inj_ord h₁ i
  rw [Slots.single_self] at h₂
  exact Cell.not_tag_ord_unit x h₂

/-- **The handle of an invariant of rank `r` does not fit at `r`** (for a nonempty namespace): it
holds at the point world of its tag (`invP_holds_cell`) and not at the unit world, which owns no
label (`tagAt_not_holds_unit`). -/
theorem not_fits_invP [HasRank P r] (hN : ∃ i, N i) : ¬Fits r (invP N P) := by
  obtain ⟨i, hi⟩ := hN
  refine not_fits_of_point (invP_holds_cell hi) fun hu => ?_
  have hE : invP N P ⊢ ∃ j, tagAt r j (.inl (repr r P)) :=
    invP_nspace.1.trans (exists_mono fun _ => sep_elim_right.trans tag_mk.1)
  obtain ⟨j, hj⟩ := Pred.exists_holds.mp (hE _ hu)
  exact tagAt_not_holds_unit hj

end

section level

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
  {N : Name → Prop} {P : IProp I B GF} {E : NSet (IName I)} {r b : I}

/-- Allocation at a level: the body `P`, of a rank `r` below the level `b`, gives the invariant
`invP N P` over the names below `b`, at the decoder `dec D`, for a namespace with infinitely many
names (`invP_alloc`). -/
theorem invP_alloc_level [HasRank P r] (h : r < b) (hN : NSet.Infinite N) :
    P ⊢ fupd (below b) (dec D) E E (invP N P) :=
  invP_alloc hN (nspace_subset_below h)

/-- The accessor at a level: opening `invP N P`, of a rank `r` below the level `b`, over the names
below `b`, at the decoder `dec D`, at a mask `E` that contains its names, yields the body `P` and a
way to close it with `P` (`invP_acc`). -/
theorem invP_acc_level [HasRank P r] (h : r < b) (hE : NSet.Subset (nspace r N) E) :
    invP N P ⊢ fupd (below b) (dec D) E (NSet.diff E (nspace r N))
      iprop(P ∗ (P -∗ fupd (below b) (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  invP_acc (nspace_subset_below h) hE

end level

end NoStepIndex

end
