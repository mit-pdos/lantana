module

public import Iris.Std.GenSets
public import NoStepIndex.Model.Tower.HasRank

/-! # Invariants over the tower: names, cells and bounds

The words of the library of invariants, built on the tower as Iris-Lean's is on `IProp GF`. A mask
and a namespace are sets of names (`NSet Name`); a cell (`IName I`, a rank and a name) is where an
invariant is registered, and the cells of one name at every rank are guarded by its one enabled
token. A bound (`Bound I`, a rank or the top) is what a statement is under, its cells those of rank
below it. The side conditions of the rules, `RankIn` and `BoundLe`, are found by instance search;
under the top every `RankIn` holds, so a closed proof writes no rank. See
`docs/two-foundations.md` §2, "Invariants".

## Main statements
`NSet`, `Bound`, `below`, `RankIn`, `BoundLe` -/

@[expose] public section

namespace NoStepIndex
open Iris.Std Iris.Std.LawfulSet

universe u

/-! ## Sets as predicates -/

/-- Sets of names or of cells, as predicates, since the cells under a bound are any predicate. A
definition, not an abbreviation, so that the instance of Iris-Lean's interface of sets (`LawfulSet`)
is on this type alone and not on every predicate type. -/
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

/-- The set of all elements is written `⊤`, as the full mask is in Iris. -/
instance : Iris.Std.Top (NSet α) := ⟨univ⟩

theorem mem_univ (k : α) : k ∈ (⊤ : NSet α) :=
  trivial

theorem subset_univ (S : NSet α) : S ⊆ ⊤ :=
  fun k _ => mem_univ k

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

instance InfiniteNames.univ : InfiniteNames ⊤ :=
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
  | .top => ⊤

variable {b b' : I} {k : IName I}

theorem mem_below_rank : k ∈ below (.rank b) ↔ k.1 < b :=
  .rfl

theorem below_top : below (⊤ : Bound I) = ⊤ :=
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

theorem of_le {r s : I} {β : Bound I} (h : r ≤ s) [hs : RankIn s β] : RankIn r β := by
  cases β with
  | top => exact RankIn.top r
  | rank b => exact ⟨fun _ => mem_below_rank.2 (Std.lt_of_le_of_lt h (RankIn.lt (h := hs)))⟩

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

/-- Low priority, after the comparison of two ranks (`BoundLe.rank`), which asks less. -/
instance (priority := low) of_rankIn {b : I} {β : Bound I} [h : RankIn b β] :
    BoundLe (.rank b) β := by
  cases β with
  | top => exact BoundLe.top _
  | rank b' =>
    exact ⟨fun _ hk => mem_below_rank.2 (Std.lt_trans (mem_below_rank.1 hk) RankIn.lt)⟩

/-- What a cell of rank `r` stores is used under every bound under which the cell is opened. -/
instance (priority := low) succ_of_rankIn {r : I} {β : Bound I} [h : RankIn r β] :
    BoundLe (.rank (Rank.succ r)) β := by
  cases β with
  | top => exact BoundLe.top _
  | rank b => exact ⟨below_mono (Rank.succ_le_iff.2 RankIn.lt)⟩

end BoundLe

end BoundLe

end NoStepIndex

end
