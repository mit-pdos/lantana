module

public import NoStepIndex.Model.Inv.NSet
public import NoStepIndex.Model.Ghost.In

/-! # Cells, names and bounds of the tower

The registry of the tower (`Model/InvTower/Registry.lean`) has a cell `(r, i) : IName I` for every
rank `r` and name `i : Name`: the cells of one name at all ranks are guarded by that name. A
domain of the tower is given by a bound `β : Bound I`, a rank or the top: `below β` is the set of
cells of rank below the bound, every cell at the top. Two classes, found by instance search, are
the side conditions of the rules: `RankIn r β`, the bound contains the rank `r`, under which an
invariant of rank `r` is allocated and opened; and `BoundLe β β'`, the bound `β'` is at least
`β`, under which what is stated under `β` is used. Under the top every `RankIn` holds, so a closed
proof writes no rank. `below` is a plain definition, so that instance search keys on it. -/

@[expose] public section

namespace NoStepIndex
open Iris.Std.LawfulSet

universe u

/-- A name: what a mask and a namespace contain. A name guards its cell at every rank. -/
abbrev Name := Nat

/-- A cell of the tower: a rank and a name. The cell `(r, i)` is where an invariant of rank `r`
with the name `i` is registered. -/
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

/-- The cells that hold a label of rank `r` are under every bound that contains `r`. -/
theorem mem_of_eq {r : I} {β : Bound I} [h : RankIn r β] {k : IName I} (hk : r = k.1) :
    k ∈ below β := by
  obtain ⟨s, i⟩ := k
  dsimp only at hk
  subst hk
  exact h.mem i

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

end BoundLe

end BoundLe

end NoStepIndex

end
