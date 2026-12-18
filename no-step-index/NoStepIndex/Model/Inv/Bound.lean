module

public import Iris.Std.GenSets
public import NoStepIndex.Model.Tower.HasRank

/-! # Invariants over the tower: names, cells and bounds

`Model/Inv/` is the library of invariants, built on the tower (`Model/Tower/`) and its ghost state
(`Model/Ghost/`) as Iris-Lean's (`Iris/Instances/Lib/WSat.lean`, `FUpd.lean`, `Invariants.lean`)
is built on `IProp GF`: plain definitions in the logic `IProp I B GF`, and one class, `InvIn GF U`,
that the world has the ghost state of invariants. An invariant is opened with its body itself, with
no later (`docs/two-foundations.md` §2): an invariant of rank `r` holds a label of rank `r`, whose
reading by a decoder is its body, and what can be stored at a rank is what fits there.

The words of the library are defined here.
- A *name* (`Name`, a natural number) is what masks and namespaces contain. A *mask* is a set of
  names (`NSet Name`), those whose invariants may be opened; the full mask is `NSet.univ`. A
  *namespace* is a set of names too, in which an invariant is allocated at a name it does not
  choose: it is infinite (`InfiniteNames N`), so that it has a name outside every finite set,
  which instance search finds for the full mask (`InfiniteNames.univ`) and for every namespace of
  Iris-Lean (`InfiniteNames.nclose`, `Model/Inv/Namespaces.lean`).
- A *cell* (`IName I`, a rank and a name) is where an invariant is registered: the cell `(r, i)`
  holds an invariant of rank `r` and name `i`. The cells of one name at every rank are guarded by
  that name.
- A *bound* (`Bound I`, a rank `.rank b` or the top `⊤`) is what a statement is under: `below β`
  is the set of the cells of rank below `β`, every cell under the top. Two classes, found by
  instance search, are the side conditions of the rules: `RankIn r β`, the bound contains the
  rank `r`, under which an invariant of rank `r` is allocated and opened; and `BoundLe β β'`, the
  bound `β'` is at least `β`, under which what is stated under `β` is used. Under the top every
  `RankIn` holds, so a closed proof writes no rank.

One enabled token per name, for its cells at every rank, is sound as Iris's enabled tokens are:
world satisfaction keeps the enabled token of the name of every open cell, and the token is
exclusive, so at most one cell of a name is open at a time, and opening a cell whose name is
enabled finds it closed. A mask says nothing of the rank of an invariant, so two invariants open
at once have disjoint namespaces, whatever their ranks.

World satisfaction is over a set of cells (`wsat S d`, `Model/Inv/WSat.lean`), so that it splits
along a disjoint union (`wsat_union`): the cells under a bound are those under a smaller bound and
the rest, which is how a masked update under a bound is one under every larger bound
(`fupd_mono_bound`). Every statement above world satisfaction is under a bound,
`fupd β d E₁ E₂ P` (`Model/Inv/FUpd.lean`): a user writes `fupd ⊤ …` or `fupd (.rank 3) …`, never
a set of cells. Under `.rank b` a masked update fits at `b` (`fits_fupd`), so it can be stored
there; under the top it fits at no rank (`not_fits_fupd_top`).

The files, in reading order: this one; `Cells.lean`, the resource algebra of the cells;
`WSat.lean`, the ghost state of invariants, its atoms and world satisfaction; `FUpd.lean`, the
masked update under a bound; `Fits.lean`, what fits under a rank; `Invariants.lean`, the
invariant at a label and at a proposition; `FUpdLe.lean`, a larger bound and another decoder;
`Soundness.lean`, the model half of adequacy; `Limits.lean`, what fits at no rank;
`Namespaces.lean`, Iris-Lean's namespaces read as sets of names; `Ordinals.lean`, the ordinals as
ranks and rank inference at their numerals.

The masks, the namespaces and the sets of cells are of the package's type `NSet α` of sets as
predicates, since the cells under a bound are any predicate, where Iris-Lean's instances hold sets
of positives (`CoPset`) or finite sets (`ExtTreeSet`). Its operations are an instance of Iris-Lean's
interface of sets (`LawfulSet`), whose notation (`∈ ⊆ ∪ \ ∅ {k} ##`) and lemmas the package uses,
and freshness is Iris-Lean's `PredInfinite`. `below` is a plain definition, so that instance search
keys on it. -/

@[expose] public section

namespace NoStepIndex
open Iris.Std Iris.Std.LawfulSet

universe u

/-! ## Sets as predicates -/

/-- Sets of names or of cells, as predicates. A definition, not an abbreviation, so that the
instance of the interface of sets is on this type alone and not on every predicate type. -/
def NSet (α : Type _) := α → Prop

namespace NSet
variable {α : Type _}

instance instLawfulSet : LawfulSet (NSet α) α where
  mem S k := S k
  singleton k := fun k' => k' = k
  union S T := fun k => S k ∨ T k
  inter S T := fun k => S k ∧ T k
  sdiff S T := fun k => S k ∧ ¬ T k
  emptyCollection := fun _ => False
  ext h := funext fun k => propext (h k)
  mem_empty h := h
  mem_singleton := .rfl
  mem_union := .rfl
  mem_inter := .rfl
  mem_diff := .rfl

/-- The set of all elements: the full mask, when they are names. -/
def univ : NSet α := fun _ => True

theorem mem_univ (k : α) : k ∈ (univ : NSet α) :=
  trivial

theorem subset_univ (S : NSet α) : S ⊆ univ :=
  fun k _ => mem_univ k

/-- The full mask is written `⊤`, as in Iris. -/
instance : Iris.Std.Top (NSet α) := ⟨univ⟩

theorem top_eq_univ : (⊤ : NSet α) = univ :=
  rfl

theorem singleton_subset {S : NSet α} {k : α} (h : k ∈ S) : {k} ⊆ S :=
  fun _ h' => LawfulSet.mem_singleton.1 h' ▸ h

theorem subset_diff_of_disjoint {S T U : NSet α} (hST : S ⊆ T) (hSU : S ## U) : S ⊆ T \ U :=
  fun k hk => LawfulSet.mem_diff.2 ⟨hST k hk, fun hkU => hSU k ⟨hk, hkU⟩⟩

end NSet

/-! ## Names, cells and bounds -/

/-- A name: what a mask and a namespace contain. A name guards its cell at every rank. -/
abbrev Name := Nat

/-- The set of names `N` is infinite, so that an invariant is allocated in it at a fresh name:
the hypothesis of the rules of allocation, found by instance search. -/
class InfiniteNames (N : NSet Name) : Prop where
  /-- Outside every list of names there is a name of `N`. -/
  predInfinite : PredInfinite (· ∈ N)

/-- The full mask is infinite. -/
instance InfiniteNames.univ : InfiniteNames NSet.univ :=
  ⟨PredInfinite.true⟩

/-- A cell: a rank and a name. The cell `(r, i)` is where an invariant of rank `r` with the name
`i` is registered. -/
abbrev IName (I : Type u) : Type u := I × Name

/-- A bound on the ranks of the cells that world satisfaction owns: a rank, or no bound. -/
inductive Bound (I : Type u) where
  /-- The cells of rank below `b`: the bound of an update that is stored at `b`. -/
  | rank (b : I)
  /-- Every cell: the bound of a closed proof. -/
  | top

instance {I : Type u} : Iris.Std.Top (Bound I) := ⟨.top⟩

section Below
variable {I : Type u} [Rank I]

/-- The cells of rank below the bound. Not reducible: the instances that compare bounds are keyed
on it, and a reducible definition by cases would be keyed on its match, which is never tried. -/
def below : Bound I → NSet (IName I)
  | .rank b => fun k => k.1 < b
  | .top => NSet.univ

variable {b b' : I} {k : IName I}

theorem mem_below_rank : k ∈ below (.rank b) ↔ k.1 < b :=
  .rfl

theorem below_top : below (⊤ : Bound I) = NSet.univ :=
  rfl

theorem below_mono (h : b ≤ b') : below (.rank b) ⊆ below (.rank b') :=
  fun _ hk => Std.lt_of_lt_of_le hk h

end Below

/-! ## Ranks in a bound -/

section RankIn
variable {I : Type u} [Rank I]

/-- The bound contains the rank `r`: invariants of rank `r` are allocated and opened under it. -/
class RankIn (r : I) (β : Bound I) : Prop where
  /-- Every cell of rank `r` is under the bound. -/
  mem : ∀ i : Name, (r, i) ∈ below β

namespace RankIn

instance top (r : I) : RankIn r (⊤ : Bound I) := ⟨fun _ => NSet.mem_univ _⟩

instance rank {r b : I} [h : RankLe (Rank.succ r) b] : RankIn r (.rank b) :=
  ⟨fun _ => mem_below_rank.2 (Rank.succ_le_iff.1 h.le)⟩

theorem lt {r b : I} [h : RankIn r (.rank b)] : r < b :=
  mem_below_rank.1 (h.mem 0)

/-- A bound that contains `s` contains every rank below `s`. -/
theorem of_le {r s : I} {β : Bound I} (h : r ≤ s) [hs : RankIn s β] : RankIn r β := by
  cases β with
  | top => exact RankIn.top r
  | rank b => exact ⟨fun _ => mem_below_rank.2 (Std.lt_of_le_of_lt h (RankIn.lt (h := hs)))⟩

/-- A bound that has a cell contains the rank of the cell. -/
theorem of_mem {β : Bound I} {k : IName I} (hk : k ∈ below β) : RankIn k.1 β := by
  cases β with
  | top => exact RankIn.top _
  | rank b => exact ⟨fun _ => mem_below_rank.2 (mem_below_rank.1 hk)⟩

end RankIn

end RankIn

/-! ## The order of bounds -/

section BoundLe
variable {I : Type u} [Rank I]

/-- The bound `β'` is at least `β`: what is stated under `β` is used under `β'`. -/
class BoundLe (β β' : Bound I) : Prop where
  /-- The cells under `β` are under `β'`. -/
  subset : below β ⊆ below β'

namespace BoundLe

instance refl (β : Bound I) : BoundLe β β := ⟨subset_refl⟩

instance top (β : Bound I) : BoundLe β ⊤ := ⟨NSet.subset_univ _⟩

instance rank {b b' : I} [h : RankLe b b'] : BoundLe (.rank b) (.rank b') :=
  ⟨below_mono h.le⟩

/-- A bound that contains the rank `b` is at least the bound `.rank b`: what is stored at `b` is
used under every bound that contains `b`. Low priority, after the comparison of two ranks
(`BoundLe.rank`), which asks less. -/
instance (priority := low) of_rankIn {b : I} {β : Bound I} [h : RankIn b β] :
    BoundLe (.rank b) β := by
  cases β with
  | top => exact BoundLe.top _
  | rank b' =>
    exact ⟨fun _ hk => mem_below_rank.2 (Std.lt_trans (mem_below_rank.1 hk) RankIn.lt)⟩

/-- A bound that contains the rank `r` is at least the bound `.rank (Rank.succ r)`: what a cell of
the rank `r` stores is used under every bound under which the cell is opened. -/
instance (priority := low) succ_of_rankIn {r : I} {β : Bound I} [h : RankIn r β] :
    BoundLe (.rank (Rank.succ r)) β := by
  cases β with
  | top => exact BoundLe.top _
  | rank b => exact ⟨below_mono (Rank.succ_le_iff.2 RankIn.lt)⟩

end BoundLe

end BoundLe

end NoStepIndex

end
