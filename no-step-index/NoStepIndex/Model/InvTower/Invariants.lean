module

public import NoStepIndex.Model.InvTower.Below

/-! # Invariants of the tower

The invariant library (`Model/Inv/Invariants.lean`) at the decoder `dec D`, in the form a client
writes (`docs/two-foundations.md` §2). `invAt N r x` is the invariant at a label `x` of rank `r`
in the namespace `N`; its handle has rank `Rank.succ r`, so it can be stored above `r`.
Allocation may use the handle or give the body only at the closing, and opening yields the body
with no later, at every decoder and every family of labels. `invP N P` is the invariant at the
native label of `P` (rank inferred), for a family with native labels, opened and allocated with
`P` itself under an interpretation that reads them; `invU N r a` is the invariant at a label `a`
of `U'` in `WithNative U'`. A handle does not fit at the rank of its label (`not_fits_invAt`): the
proof of a proposition stored at `r` cannot assume the handle of the invariant that stores it.

## Main statements
`invAt_alloc`, `invAt_alloc_dep`, `invAt_alloc_open`, `invAt_acc`, `invP_alloc`, `invP_acc`,
`not_fits_invAt` -/

@[expose] public noncomputable section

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

theorem nspace_disjoint_of_ne (h : r ≠ s) : NSet.Disjoint (nspace r N) (nspace s M) :=
  fun _ hr hs => h (hr.1.symm.trans hs.1)

variable [Rank I] {a b : I}

theorem nspace_subset_below (h : r < b) : NSet.Subset (nspace r N) (below b) :=
  fun k hk => show k.1 < b from hk.1 ▸ h

theorem nspace_subset_diff_below (h₁ : a ≤ r) (h₂ : r < b) :
    NSet.Subset (nspace r N) (NSet.diff (below b) (below a)) :=
  fun k hk => ⟨nspace_subset_below h₂ k hk,
    fun h => Std.not_lt_of_ge h₁ (hk.1 ▸ show k.1 < a from h)⟩

theorem nspace_not_subset_below (hN : ∃ i, N i) (h : b ≤ r) :
    ¬NSet.Subset (nspace r N) (below b) :=
  fun hS => let ⟨i, hi⟩ := hN; Std.not_lt_of_ge h (hS (r, i) ⟨rfl, hi⟩)

theorem nspace_subset_below_diff (h : r < b) (hrs : r ≠ s) :
    NSet.Subset (nspace r N) (NSet.diff (below b) (nspace s M)) :=
  NSet.subset_diff_of_disjoint (nspace_subset_below h) (nspace_disjoint_of_ne hrs)

end nspace

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## The invariant at a label -/

/-- The invariant at the label `x` of rank `r` in the namespace `N` of local names: some name of
rank `r` in `N` is registered with `x`. Its body is `dec D ⟨r, x⟩` for the interpretation `D` of
the world satisfaction it is opened against. -/
def invAt (N : Name → Prop) (r : I) (x : LabelAt B GF U r) : IProp I B GF :=
  inv (nspace r N) ⟨r, x⟩

variable {D : (r : I) → LabelAt B GF U r → IProp I B GF} {S E : NSet (IName I)}
  {N : Name → Prop} {r : I} {x : LabelAt B GF U r}

instance invAt_persistent : Persistent (invAt N r x) := inv_persistent _ _

instance HasRank.invAt {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invAt N r x) t :=
  ⟨e.eq ▸ fits_inv (nspace_subset_below (Rank.lt_succ r))⟩

theorem nspace_fresh_dep (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S)
    (x : Name → LabelAt B GF U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B GF) k ⟨r, x k.2⟩ := by
  intro l
  obtain ⟨i, hi, hNi⟩ := hN (l.map Prod.snd)
  exact ⟨(r, i), fun hl => hi (List.mem_map.mpr ⟨_, hl, rfl⟩), hS _ ⟨rfl, hNi⟩,
    ⟨rfl, hNi⟩, rfl⟩

theorem nspace_fresh (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S)
    (x : LabelAt B GF U r) :
    ∀ l : List (IName I), ∃ k, k ∉ l ∧ S k ∧ nspace r N k ∧
      admits (PROP := IProp I B GF) k ⟨r, x⟩ :=
  nspace_fresh_dep hN hS fun _ => x

/-- Allocation from a body that may use the handle of the invariant itself, over any domain that
contains the names of rank `r` in `N`. -/
theorem invAt_alloc (x : LabelAt B GF U r) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    (invAt N r x -∗ dec D ⟨r, x⟩) ⊢ fupd S (dec D) E E (invAt N r x) :=
  inv_alloc_self (nspace_fresh hN hS x)

/-- Allocation at a label `x i` that may mention the fresh name `i`: the body is established
after the name and its tag are known. The tag gives the handle (`invAt_of_tagAt`). -/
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

/-- Opening yields the body itself, with no later, and a way to close it with the body. -/
theorem invAt_acc (x : LabelAt B GF U r) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invAt N r x ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(dec D ⟨r, x⟩ ∗ (dec D ⟨r, x⟩ -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  inv_acc hS hE

/-- Allocation of an open invariant at a label `x i` that may mention the fresh name `i`: the tag
at once, the body only when it is closed. -/
theorem invAt_alloc_open_dep (x : Name → LabelAt B GF U r) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    ⊢ fupd S (dec D) E (NSet.diff E (nspace r N)) iprop(∃ i, ⌜N i⌝ ∗ tagAt r i (x i) ∗
      (dec D ⟨r, x i⟩ -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  refine (inv_alloc_open_dep (fun k => ⟨r, x k.2⟩) (nspace_fresh_dep hN hS x) hE).trans
    (fupd_mono ?_)
  iintro ⟨%k, %hk, #Ht, Hclose⟩
  obtain ⟨s, i⟩ := k
  obtain ⟨rfl, hi⟩ := hk
  iexists i
  isplitr
  · ipureintro; exact hi
  isplitr [Hclose]
  · iapply tag_mk.1
    iexact Ht
  · iexact Hclose

/-- Allocation of an open invariant: the handle at once, the body only when it is closed. -/
theorem invAt_alloc_open (x : LabelAt B GF U r) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(invAt N r x ∗ (dec D ⟨r, x⟩ -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  inv_alloc_open (nspace_fresh hN hS x) hE

/-! ## Invariants with a native body -/

section Native
variable [NativeLabel U]

/-- The invariant with body `P` in the namespace `N`: the invariant at the native label of the
representative of `P`, at the rank found for `P`. -/
abbrev invP (N : Name → Prop) (P : IProp I B GF) {r : I} [HasRank P r] : IProp I B GF :=
  invAt N r (NativeLabel.encode (U := U) (repr r P))

variable {P : IProp I B GF} [ReadsNative D]

omit [InvIn GF U] in
theorem dec_invP_label [HasRank P r] :
    dec D ⟨r, NativeLabel.encode (U := U) (repr r P)⟩ = P :=
  dec_native HasRank.fits

/-- Allocation of the invariant with body `P` from `P`. -/
theorem invP_alloc [HasRank P r] (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S) :
    P ⊢ fupd S (dec D) E E (invP N P) := by
  have h := invAt_alloc (D := D) (E := E) (NativeLabel.encode (U := U) (repr r P)) hN hS
  rw [dec_invP_label] at h
  exact (wand_intro sep_elim_left).trans h

/-- Opening the invariant with body `P` yields `P` itself and a way to close it with `P`. -/
theorem invP_acc [HasRank P r] (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invP N P ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(P ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  have h := invAt_acc (D := D) (NativeLabel.encode (U := U) (repr r P)) hS hE
  rwa [dec_invP_label] at h

end Native

/-! ## Invariants of a label beside the native labels -/

section WithNative
omit [InvIn GF U]
variable {U' : Type (max u v) → Type (max u v)} [InvIn GF (WithNative U')]
  {D' : (r : I) → LabelAt B GF U' r → IProp I B GF}

/-- The invariant of the label `a` of `U'` of rank `r` in the namespace `N`, in the family
`WithNative U'`: its body is `D' r a` under the extension of `D'`. -/
abbrev invU (N : Name → Prop) (r : I) (a : LabelAt B GF U' r) : IProp I B GF :=
  invAt N r (.inr a : LabelAt B GF (WithNative U') r)

theorem invU_alloc_self (a : LabelAt B GF U' r) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    (invU N r a -∗ D' r a) ⊢ fupd S (dec (WithNative.extend D')) E E (invU N r a) :=
  invAt_alloc (D := WithNative.extend D') (.inr a) hN hS

theorem invU_alloc (a : LabelAt B GF U' r) (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    D' r a ⊢ fupd S (dec (WithNative.extend D')) E E (invU N r a) :=
  (wand_intro sep_elim_left).trans (invU_alloc_self a hN hS)

theorem invU_acc (a : LabelAt B GF U' r) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invU N r a ⊢ fupd S (dec (WithNative.extend D')) E (NSet.diff E (nspace r N))
      iprop(D' r a ∗ (D' r a -∗
        fupd S (dec (WithNative.extend D')) (NSet.diff E (nspace r N)) E emp)) :=
  invAt_acc (D := WithNative.extend D') (.inr a) hS hE

end WithNative

/-! ## Handles and floors -/

theorem invAt_of_tagAt {i : Name} (hi : N i) : tagAt r i x ⊢ invAt N r x := by
  unfold invAt inv
  iintro #H
  iexists (r, i)
  isplitr
  · ipureintro; exact ⟨rfl, hi⟩
  · iapply tag_mk.2; iexact H

theorem invAt_holds_cell {i : Name} (hi : N i) : (invAt N r x).holds (World.tagPoint r i x) :=
  invAt_of_tagAt hi _ tagAt_holds_point

/-- Storing a handle as its floor at the rank of its label is possible and useless. -/
theorem floor_invAt : floor r (invAt N r x) ⊢ iprop(False) := by
  refine floor_of_entails_exists_tag ?_
  unfold invAt inv
  iintro ⟨%k, %hk, #Ht⟩
  iexists k, _
  isplit
  · ipureintro; exact hk.1
  · iexact Ht

/-- The handle of an invariant at a label of rank `r` does not fit at `r`: it holds at the point
world of its tag and not at the unit world. -/
theorem not_fits_invAt (hN : ∃ i, N i) : ¬Fits r (invAt N r x) := by
  obtain ⟨i, hi⟩ := hN
  refine not_fits_of_point (invAt_holds_cell hi) fun hu => ?_
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp hu
  have h : iprop(⌜nspace r N k⌝ ∗ tag k ⟨r, x⟩) ⊢ tagAt r k.2 x := sep_elim_right.trans and_elim_r
  exact tagAt_not_holds_unit (h _ hk)

end NoStepIndex

end

end
