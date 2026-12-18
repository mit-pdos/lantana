module

public import NoStepIndex.Model.InvTower.Below

/-! # Invariants of the tower

The invariant library (`Model/Inv/Invariants.lean`) at the decoder `dec D`, in the form a client
writes (`docs/two-foundations.md` §2). `invAt N r x` is the invariant at a label `x` of rank `r`
in the namespace `N`, a set of names: some cell `(r, i)` with `i ∈ N` holds `x`. Its handle has
rank `Rank.succ r`, so it can be stored above `r`. The rules are stated under a bound `β`, with
two side conditions: `N ⊆ E` on the mask, and `RankIn r β`, found by instance search, that the
bound contains the rank of the invariant; under the top it always holds. Allocation is from the
body, from a body that may use the handle, or open with the body given only at the closing, and
opening yields the body with no later, at every interpretation and every family of labels.
`invP N P` is the invariant at the native label of `P` (rank inferred), for a family with native
labels, opened and allocated with `P` itself under an interpretation that reads them. A handle
does not fit at the rank of its label (`not_fits_invAt`): the proof of a proposition stored at
`r` cannot assume the handle of the invariant that stores it.

## Main statements
`invAt_alloc`, `invAt_alloc_self`, `invAt_alloc_dep`, `invAt_alloc_open`, `invAt_acc`,
`invP_alloc`, `invP_acc`, `not_fits_invAt` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry Iris.Std.LawfulSet

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## The invariant at a label -/

/-- The invariant at the label `x` of rank `r` in the namespace `N`: some cell of rank `r` whose
name is in `N` is registered with `x`. Its body is `D r x` for the interpretation `D` of the
world satisfaction it is opened against. -/
def invAt (N : NSet Name) (r : I) (x : LabelAt B GF U r) : IProp I B GF :=
  inv N ⟨r, x⟩

variable {D : (r : I) → LabelAt B GF U r → IProp I B GF} {β : Bound I} {E : NSet Name}
  {N : NSet Name} {r : I} {x : LabelAt B GF U r}

instance invAt_persistent : Persistent (invAt N r x) := inv_persistent _ _

instance HasRank.invAt {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invAt N r x) t :=
  ⟨e.eq ▸ fits_inv (Rank.lt_succ r)⟩

/-- A handle names a cell of rank `r` whose name is in `N`. -/
theorem invAt_name : invAt N r x ⊢ ∃ k : IName I, ⌜k.1 = r ∧ k.2 ∈ N⌝ := by
  rw [invAt, inv_eq]
  iintro ⟨%k, %hk, #Ht⟩
  ihave %hr := tag_admits $$ Ht
  iexists k
  ipureintro
  exact ⟨hr.symm, hk⟩

/-- Under a bound that contains the rank `r`, a fresh cell of rank `r` with a name in `N` is found
for every list of cells, when `N` is infinite. -/
theorem fresh_cell_dep [RankIn r β] (hN : PredInfinite (· ∈ N)) (x : Name → LabelAt B GF U r) :
    PredInfinite fun k : IName I => k ∈ below β ∧ name (PROP := IProp I B GF) k ∈ N ∧
      admits (PROP := IProp I B GF) k ⟨r, x k.2⟩ := by
  intro l
  obtain ⟨i, hNi, hi⟩ := hN (l.map Prod.snd)
  exact ⟨(r, i), ⟨RankIn.mem i, hNi, rfl⟩, fun hl => hi (List.mem_map.mpr ⟨_, hl, rfl⟩)⟩

theorem fresh_cell [RankIn r β] (hN : PredInfinite (· ∈ N)) (x : LabelAt B GF U r) :
    PredInfinite fun k : IName I => k ∈ below β ∧ name (PROP := IProp I B GF) k ∈ N ∧
      admits (PROP := IProp I B GF) k ⟨r, x⟩ :=
  fresh_cell_dep hN fun _ => x

/-- Allocation from a body that may use the handle of the invariant itself. -/
theorem invAt_alloc_self (x : LabelAt B GF U r) [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    (invAt N r x -∗ D r x) ⊢ fupd (below β) (dec D) E E (invAt N r x) :=
  inv_alloc_self (d := dec D) (fresh_cell hN x)

/-- Allocation from the body. -/
theorem invAt_alloc (x : LabelAt B GF U r) [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    D r x ⊢ fupd (below β) (dec D) E E (invAt N r x) :=
  inv_alloc (d := dec D) (fresh_cell hN x)

/-- Allocation at a label `x i` that may mention the name `i` of the fresh cell: the body is
established after the cell and its tag are known. The tag gives the handle (`invAt_of_tagAt`). -/
theorem invAt_alloc_dep (x : Name → LabelAt B GF U r) [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    (∀ i, ⌜i ∈ N⌝ -∗ tagAt r i (x i) -∗ D r (x i)) ⊢
      fupd (below β) (dec D) E E iprop(∃ i, ⌜i ∈ N⌝ ∗ tagAt r i (x i)) := by
  refine Entails.trans ?_ ((inv_alloc_dep (fun k => ⟨r, x k.2⟩) (fresh_cell_dep hN x)).trans
    (fupd_mono ?_))
  · iintro Hd %k %hk #Ht
    obtain ⟨s, i⟩ := k
    ihave %hs := tag_admits $$ Ht
    change r = s at hs
    subst hs
    isimp only [dec_mk]
    iapply Hd $$ %i %hk
    iapply tag_mk.1 $$ Ht
  · iintro ⟨%k, %hk, #Ht⟩
    obtain ⟨s, i⟩ := k
    ihave %hs := tag_admits $$ Ht
    change r = s at hs
    subst hs
    iexists i
    iframe %hk
    iapply tag_mk.1 $$ Ht

/-- Opening yields the body itself, with no later, and a way to close it with the body. -/
theorem invAt_acc (x : LabelAt B GF U r) [RankIn r β] (hNE : N ⊆ E) :
    invAt N r x ⊢ fupd (below β) (dec D) E (E \ N)
      iprop(D r x ∗ (D r x -∗ fupd (below β) (dec D) (E \ N) E emp)) :=
  inv_acc (fun _ hk => RankIn.mem_of_eq hk) hNE

/-- Allocation of an open invariant at a label `x i` that may mention the name `i` of the fresh
cell: the tag at once, the body only when it is closed. -/
theorem invAt_alloc_open_dep (x : Name → LabelAt B GF U r) [RankIn r β]
    (hN : PredInfinite (· ∈ N)) (hNE : N ⊆ E) :
    ⊢ fupd (below β) (dec D) E (E \ N) iprop(∃ i, ⌜i ∈ N⌝ ∗ tagAt r i (x i) ∗
      (D r (x i) -∗ fupd (below β) (dec D) (E \ N) E emp)) := by
  refine (inv_alloc_open_dep (fun k => ⟨r, x k.2⟩) (fresh_cell_dep hN x) hNE).trans
    (fupd_mono ?_)
  iintro ⟨%k, %hk, #Ht, Hclose⟩
  obtain ⟨s, i⟩ := k
  ihave %hs := tag_admits $$ Ht
  change r = s at hs
  subst hs
  isimp only [dec_mk] at Hclose
  iexists i
  iframe %hk Hclose
  iapply tag_mk.1 $$ Ht

/-- Allocation of an open invariant: the handle at once, the body only when it is closed. -/
theorem invAt_alloc_open (x : LabelAt B GF U r) [RankIn r β] (hN : PredInfinite (· ∈ N))
    (hNE : N ⊆ E) :
    ⊢ fupd (below β) (dec D) E (E \ N)
      iprop(invAt N r x ∗ (D r x -∗ fupd (below β) (dec D) (E \ N) E emp)) :=
  inv_alloc_open (fresh_cell hN x) hNE

/-! ## Invariants with a native body -/

section Native
variable [NativeLabel U]

/-- The invariant with body `P` in the namespace `N`: the invariant at the native label of the
representative of `P`, at the rank found for `P`. -/
abbrev invP (N : NSet Name) (P : IProp I B GF) {r : I} [HasRank P r] : IProp I B GF :=
  invAt N r (NativeLabel.native (repr r P))

variable {P : IProp I B GF} [ReadsNative D]

/-- Allocation of the invariant with body `P` from `P`. -/
theorem invP_alloc [HasRank P r] [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    P ⊢ fupd (below β) (dec D) E E (invP N P) := by
  have h := invAt_alloc (D := D) (β := β) (E := E) (NativeLabel.native (repr r P)) hN
  rwa [ReadsNative.read_repr (D := D) HasRank.fits] at h

/-- Opening the invariant with body `P` yields `P` itself and a way to close it with `P`. -/
theorem invP_acc [HasRank P r] [RankIn r β] (hNE : N ⊆ E) :
    invP N P ⊢ fupd (below β) (dec D) E (E \ N)
      iprop(P ∗ (P -∗ fupd (below β) (dec D) (E \ N) E emp)) := by
  have h := invAt_acc (D := D) (β := β) (NativeLabel.native (repr r P)) hNE
  rwa [ReadsNative.read_repr (D := D) HasRank.fits] at h

end Native

/-! ## Handles -/

theorem invAt_of_tagAt {i : Name} (hi : i ∈ N) : tagAt r i x ⊢ invAt N r x := by
  rw [invAt, inv_eq]
  iintro #H
  iexists (r, i)
  isplitr
  · ipureintro; exact hi
  · iapply tag_mk.2 $$ H

theorem invAt_holds_cell {i : Name} (hi : i ∈ N) : (invAt N r x).holds (World.tagPoint r i x) :=
  invAt_of_tagAt hi _ tagAt_holds_point

/-- The handle of an invariant at a label of rank `r` does not fit at `r`: it holds at the point
world of its tag and not at the unit world. -/
theorem not_fits_invAt (hN : ∃ i, i ∈ N) : ¬Fits r (invAt N r x) := by
  obtain ⟨i, hi⟩ := hN
  refine not_fits_of_point (invAt_holds_cell hi) fun hu => ?_
  rw [invAt, inv_eq] at hu
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp hu
  rw [tag_eq] at hk
  exact tagAt_not_holds_unit ((sep_elim_right.trans and_elim_r : _ ⊢ tagAt r k.2 x) _ hk)

end NoStepIndex

end
