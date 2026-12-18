module

public import Ordinals.Ordinal.Basic
public import Ordinals.Ordinal.Constructions
public import NoStepIndex.Model.Inv.Bound

/-! # The ordinals as ranks

The ordinals of the package `Ordinals`, which Iris-Lean imports, are a rank order (`Rank`): the
instance at which the program logic is stated (`IProp.lean`), with the limit ranks that the
naturals lack.

The instances of rank inference (`Model/Tower/HasRank.lean`, `Model/Inv/Bound.lean`) compare ranks
written with `Rank.zero`, `Rank.succ`, `max` and variables. At the ordinals a numeral `n` is the
ordinal `ofNat n` (`Ordinals.Ordinal.ofNat`), which instance search does not unfold, so those
instances compare no two numerals, and a finite rank written as a successor is not the numeral it
equals. This file reads a finite ordinal off its syntax, a numeral, `ofNat n`, `Rank.zero` or
`Rank.succ` of one, as the natural number it is (`OrdNat`), and compares two of them as natural
numbers (`NatLe`), structurally, as a numeral unifies with `n + 1`. With it instance search finds
that a finite rank is below another (`RankLe.of_ordNat`) and below `ω` (`RankLe.le_omega`), that a
bound that contains `ω` contains every finite rank (`RankIn.of_omega`), and computes a finite rank
as a numeral (`RankEq.of_ordNat`), so that a hypothesis on the numeral applies to a rank written as
a successor. The comparison is bounded by the depth of instance search, as at the naturals; `ω` is
not finite, and at a variable rank these instances find nothing. The tests are those of the
ordinals in `Examples/Model/Ranks/RankInference.lean`.

## Main statements

`RankLe.of_ordNat`, `RankLe.le_omega`, `RankIn.of_omega`, `RankEq.of_ordNat` -/

@[expose] public section

namespace NoStepIndex
open Ordinals Ordinals.Ordinal

universe w

/-! ## The ordinals are a rank order -/

/-- The ordinals are a rank order: well-founded, with the successor `succ` and the least rank
`0`. -/
instance : Rank Ordinal.{w} where
  lt_wf := Ordinal.lt_wf
  succ := Ordinal.succ
  lt_succ := Ordinal.lt_succ
  succ_le_of_lt := Ordinal.succ_le_of_lt
  zero := 0
  zero_le := Ordinal.zero_le

/-! ## Natural numbers and finite ordinals -/

/-- The comparison `m ≤ n` of two natural numbers, by instance search. -/
class NatLe (m n : Nat) : Prop where
  /-- The comparison. -/
  le : m ≤ n

namespace NatLe

instance zero (n : Nat) : NatLe 0 n := ⟨Nat.zero_le n⟩

instance succ {m n : Nat} [h : NatLe m n] : NatLe (m + 1) (n + 1) :=
  ⟨Nat.succ_le_succ h.le⟩

end NatLe

/-- The ordinal `r` is the finite ordinal `n`, read off its syntax. -/
class OrdNat (r : Ordinal.{w}) (n : outParam Nat) : Prop where
  /-- The ordinal is the natural number. -/
  eq : r = ofNat n

namespace OrdNat

/-- A numeral. The discrimination tree keys the numeral `OfNat.ofNat _ 3 _` as the literal `3`,
which a pattern with a variable in its place does not match, so the pattern is not indexed. -/
instance numeral (n : Nat) : OrdNat (no_index (OfNat.ofNat n : Ordinal.{w})) n := ⟨rfl⟩

instance ofNat (n : Nat) : OrdNat (Ordinal.ofNat n : Ordinal.{w}) n := ⟨rfl⟩

instance zero : OrdNat (Rank.zero : Ordinal.{w}) 0 := ⟨rfl⟩

instance succ {r : Ordinal.{w}} {n : Nat} [h : OrdNat r n] : OrdNat (Rank.succ r) (n + 1) :=
  ⟨by rw [h.eq]; rfl⟩

end OrdNat

/-! ## Rank inference -/

/-- Two finite ranks compare as the natural numbers they are. Low priority: after the instances of
`Model/Tower/HasRank.lean`, which compare the syntax. -/
instance (priority := low) RankLe.of_ordNat {r s : Ordinal.{w}} {m n : Nat} [hr : OrdNat r m]
    [hs : OrdNat s n] [h : NatLe m n] : RankLe r s :=
  ⟨by rw [hr.eq, hs.eq]; exact ofNat_le_ofNat_iff.2 h.le⟩

/-- A finite rank is below `ω`. -/
instance RankLe.le_omega {r : Ordinal.{w}} {n : Nat} [hr : OrdNat r n] : RankLe r ω :=
  ⟨hr.eq ▸ Std.le_of_lt (ofNat_lt_omega n)⟩

/-- A bound that contains `ω` contains every finite rank. Low priority: it asks `RankIn ω β`. -/
instance (priority := low) RankIn.of_omega {r : Ordinal.{w}} {n : Nat} [hr : OrdNat r n]
    {β : Bound Ordinal.{w}} [RankIn ω β] : RankIn r β :=
  RankIn.of_le (hr.eq ▸ Std.le_of_lt (ofNat_lt_omega n))

/-- A finite rank is computed as a numeral: the rank `Rank.succ 2` found for the handle of an
invariant whose body has the rank `2` is computed as the numeral `2 + 1`, so that a hypothesis
`[RankIn 3 β]` applies to it. Tried before `RankEq.refl`; it fails at once on a rank that is not
finite by its syntax. -/
instance RankEq.of_ordNat {r : Ordinal.{w}} {n : Nat} [hr : OrdNat r n] :
    RankEq r (OfNat.ofNat n) :=
  ⟨hr.eq⟩

end NoStepIndex

end
