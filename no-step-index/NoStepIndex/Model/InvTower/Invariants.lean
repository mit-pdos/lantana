import NoStepIndex.Model.InvTower.Below

/-! # Invariants of the tower: what the client writes

The invariant library (`Model/Inv/Invariants.lean`) instantiated in the tower at the decoder
`dec D` (`Model/Ghost/Labels.lean`), in the form a client uses (`docs/two-foundations.md` §2). An
invariant is a registered label and its meaning:

* `invAt N r x`: the invariant at the label `x` of rank `r` in the namespace `N` of local names:
  some name of rank `r` in `N` (`nspace r N`) is registered with `x`. Its body is the decoded
  label `dec D ⟨r, x⟩`, for the interpretation `D` of the world satisfaction it is opened against.
  The handle has rank `Rank.succ r` (`HasRank.invAt`), so it can itself be stored in an invariant
  above `r`.
* `invAt_alloc` and `invAt_acc`: allocation from a body that may use the handle itself (the name
  is registered first), and opening, which yields the body itself; there is no later. Both hold
  over any domain that contains the invariant's names (the names below a rank above `r`, or the
  whole domain `NSet.univ`) and at any interpretation `D`. Allocation needs an infinite namespace
  (`NSet.Infinite N`: a fresh name outside any list, `nspace_fresh`); the namespace of all the
  local names is one (`NSet.infinite_univ`), and so is that of the even local names
  (`NSet.infinite_even`). `invAt_alloc_dep` allocates at a label that depends on the fresh name
  (`nspace_fresh_dep`), from a body established after the name and its tag are known.
* The two kinds of label. `invP N P` is the invariant at the native label of the representative
  of a body `P` whose rank `r` is found by instance search (`HasRank P r`); the label decodes to
  `P` (`dec_invP_label`). `invU N r u` is the invariant at a name `u : U (Carrier B GF r)` of the
  signature, which may carry raw predicates of rank `r`; the label decodes to `D r u`. Their
  allocation from the body and their opening are `invP_alloc`, `invP_acc`, `invU_alloc`,
  `invU_acc`; `invU_alloc_self` is the allocation from the handle with the body `D r u`.
* Handles and floors: the handle owns a tag of a name of rank `r`, so its floor at `r` is `False`
  (`floor_invAt`); it holds at the point world of its tag (`invAt_holds_cell`) and not at the unit
  world, so it does not fit at `r` (`not_fits_invAt`). This is the restriction that keeps storage
  well founded: the proof of a proposition stored at `r` cannot assume the handle of the invariant
  that stores it. -/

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

/-! ## The invariant at a label -/

/-- The invariant at the label `x` of rank `r` in the namespace `N` of local names: some name of
rank `r` in `N` is registered with `x`. Its body is `dec D ⟨r, x⟩` for the interpretation `D` of
the world satisfaction it is opened against. -/
def invAt (N : Name → Prop) (r : I) (x : LabelAt B GF U r) : IProp I B GF :=
  inv (nspace r N) ⟨r, x⟩

variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {S E : NSet (IName I)} {N : Name → Prop}
  {r : I} {x : LabelAt B GF U r}

/-- The invariant handle is persistent. -/
instance invAt_persistent : Persistent (invAt N r x) := inv_persistent _ _

/-- The invariant handle at a label of rank `r` has rank `Rank.succ r` (computed through `RankEq`,
as for ownership at a rank, so that it can be ranked under a binder). -/
instance HasRank.invAt {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invAt N r x) t :=
  ⟨e.eq ▸ fits_inv (nspace_subset_below (Rank.lt_succ r))⟩

/-- A namespace with infinitely many names has a fresh name of rank `r` outside any list,
admitting any label of rank `r` that depends on the local name. -/
theorem nspace_fresh_dep (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S)
    (x : Name → LabelAt B GF U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B GF) k ⟨r, x k.2⟩ := by
  intro l
  obtain ⟨i, hi, hNi⟩ := hN (l.map Prod.snd)
  exact ⟨(r, i), fun hl => hi (List.mem_map.mpr ⟨_, hl, rfl⟩), hS _ ⟨rfl, hNi⟩,
    ⟨rfl, hNi⟩, rfl⟩

/-- A namespace with infinitely many names has a fresh name of rank `r` outside any list,
admitting any label of rank `r` (`nspace_fresh_dep` at a constant label). -/
theorem nspace_fresh (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S)
    (x : LabelAt B GF U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B GF) k ⟨r, x⟩ :=
  nspace_fresh_dep hN hS fun _ => x

/-- **Allocation from the handle**: the invariant at the label `x`, from a body that may use the
handle of the invariant itself (`inv_alloc_self`), over any domain `S` that contains the names of
rank `r` in `N`, for a namespace `N` with infinitely many names. -/
theorem invAt_alloc (x : LabelAt B GF U r) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    (invAt N r x -∗ dec D ⟨r, x⟩) ⊢ fupd S (dec D) E E (invAt N r x) :=
  inv_alloc_self (nspace_fresh hN hS x)

/-- **Allocation at a label that depends on the name** (`inv_alloc_dep`): a fresh local name `i`
of `N` is registered at rank `r` with the label `x i`, which may mention `i`, native or a name of
the signature; the body `dec D ⟨r, x i⟩` is established after the name and its tag are known.
Over any domain `S` that contains the names of rank `r` in `N`, for a namespace `N` with
infinitely many names. The tag gives the handle `invAt N r (x i)` (`invAt_of_tagAt`). -/
theorem invAt_alloc_dep (x : Name → LabelAt B GF U r) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    (∀ i, ⌜N i⌝ -∗ tagAt r i (x i) -∗ dec D ⟨r, x i⟩) ⊢
      fupd S (dec D) E E iprop(∃ i, ⌜N i⌝ ∗ tagAt r i (x i)) := by
  refine Entails.trans ?_ ((inv_alloc_dep (fun k => ⟨r, x k.2⟩) (nspace_fresh_dep hN hS x)).trans
    (fupd_mono ?_))
  · iintro Hd %k %hk #Ht
    obtain ⟨s, i⟩ := k
    obtain ⟨rfl, hi⟩ := hk
    iapply Hd $$ %i %hi
    iapply tag_mk.1
    iexact Ht
  · iintro ⟨%k, %hk, #Ht⟩
    obtain ⟨s, i⟩ := k
    obtain ⟨rfl, hi⟩ := hk
    iexists i
    isplitr
    · ipureintro; exact hi
    · iapply tag_mk.1
      iexact Ht

/-- **Opening**: opening the invariant at the label `x` at a mask `E` containing its names yields
the body `dec D ⟨r, x⟩` itself (no later) and a way to close it with the body, over any domain `S`
that contains its names (`inv_acc`). -/
theorem invAt_acc (x : LabelAt B GF U r) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invAt N r x ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(dec D ⟨r, x⟩ ∗ (dec D ⟨r, x⟩ -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  inv_acc hS hE

/-! ## Invariants with a native body -/

/-- The invariant with body `P` in the namespace `N`: the invariant at the native label of the
representative of `P`, at the rank found for `P`. -/
abbrev invP (N : Name → Prop) (P : IProp I B GF) {r : I} [HasRank P r] : IProp I B GF :=
  invAt N r (.inl (repr r P))

variable {P : IProp I B GF}

omit [InvIn GF U] in
/-- The native label of a body decodes to the body. -/
theorem dec_invP_label [HasRank P r] : dec D ⟨r, .inl (repr r P)⟩ = P :=
  dec_native HasRank.fits

/-- Allocation: the body `P` gives the invariant `invP N P` (`invAt_alloc`, the logic being
affine). -/
theorem invP_alloc [HasRank P r] (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S) :
    P ⊢ fupd S (dec D) E E (invP N P) := by
  have h := invAt_alloc (D := D) (E := E) (.inl (repr r P)) hN hS
  rw [dec_invP_label] at h
  exact (wand_intro sep_elim_left).trans h

/-- The accessor: opening `invP N P` yields the body `P` itself and a way to close it with `P`
(`invAt_acc`). -/
theorem invP_acc [HasRank P r] (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invP N P ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(P ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  have h := invAt_acc (D := D) (.inl (repr r P)) hS hE
  rwa [dec_invP_label] at h

/-! ## Invariants of a name of the signature -/

/-- The invariant of the name `u` of rank `r` in the namespace `N`: the invariant at the label
`u`, whose body is `D r u`. -/
abbrev invU (N : Name → Prop) (r : I) (u : U (Carrier B GF r)) : IProp I B GF :=
  invAt N r (.inr u)

/-- Allocation from an interpretation `D r u` of the name that may use the handle of the
invariant itself (`invAt_alloc`). -/
theorem invU_alloc_self (u : U (Carrier B GF r)) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    (invU N r u -∗ D r u) ⊢ fupd S (dec D) E E (invU N r u) :=
  invAt_alloc (.inr u) hN hS

/-- Allocation from the interpretation `D r u` of the name (`invAt_alloc`, the logic being
affine). -/
theorem invU_alloc (u : U (Carrier B GF r)) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) : D r u ⊢ fupd S (dec D) E E (invU N r u) :=
  (wand_intro sep_elim_left).trans (invU_alloc_self u hN hS)

/-- The accessor: opening yields the interpretation `D r u` of the name (`invAt_acc`). -/
theorem invU_acc (u : U (Carrier B GF r)) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invU N r u ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(D r u ∗ (D r u -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  invAt_acc (.inr u) hS hE

/-! ## Handles and floors

A handle is a tag of some name of its namespace, so the point world of the tag of one name
(`World.tagPoint`) owns the handle. The truncation below `r` erases the registry cells of rank
`r`, so the floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`
(`floor_of_entails_exists_tag`, `Model/InvTower/Below.lean`). -/

/-- The tag of a name `i ∈ N` with the label `x` gives the handle `invAt N r x`. -/
theorem invAt_of_tagAt {i : Name} (hi : N i) : tagAt r i x ⊢ invAt N r x := by
  unfold invAt inv
  iintro #H
  iexists (r, i)
  isplitr
  · ipureintro; exact ⟨rfl, hi⟩
  · iapply tag_mk.2; iexact H

/-- The handle `invAt N r x` holds at the point world of its label at a name `i ∈ N`. -/
theorem invAt_holds_cell {i : Name} (hi : N i) : (invAt N r x).holds (World.tagPoint r i x) :=
  invAt_of_tagAt hi _ tagAt_holds_point

/-- **The floor at `r` of the handle of an invariant at a label of rank `r` is `False`.** Storing
a handle as its floor at the rank of its label is possible and useless. -/
theorem floor_invAt : floor r (invAt N r x) ⊢ iprop(False) := by
  refine floor_of_entails_exists_tag ?_
  unfold invAt inv
  iintro ⟨%k, %hk, #Ht⟩
  iexists k, _
  isplit
  · ipureintro; exact hk.1
  · iexact Ht

/-- **The handle of an invariant at a label of rank `r` does not fit at `r`** (for a nonempty
namespace): it holds at the point world of its tag (`invAt_holds_cell`) and not at the unit
world, which owns no label (`tagAt_not_holds_unit`). -/
theorem not_fits_invAt (hN : ∃ i, N i) : ¬Fits r (invAt N r x) := by
  obtain ⟨i, hi⟩ := hN
  refine not_fits_of_point (invAt_holds_cell hi) fun hu => ?_
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp hu
  have h : iprop(⌜nspace r N k⌝ ∗ tag k ⟨r, x⟩) ⊢ tagAt r k.2 x := sep_elim_right.trans and_elim_r
  exact tagAt_not_holds_unit (h _ hk)

end

end NoStepIndex

end
