module

public import Ordinals.Ordinal.Basic
public import Ordinals.Ordinal.Constructions
public import NoStepIndex.Model.Inv.Bound

/-! # The ordinals as ranks

The ordinals of the package `Ordinals` are a rank order, with the limit ranks that the naturals
lack: the ranks of the program logic. A numeral `n` is the ordinal `ofNat n`, which instance search
does not unfold, so a finite ordinal is read off its syntax as the natural number it is (`OrdNat`)
and two are compared as natural numbers (`NatLe`): rank inference compares numerals and
successors, and a bound that contains `ω` contains every finite rank.

## Main statements
`RankLe.of_ordNat`, `RankLe.le_omega`, `RankIn.of_omega`, `RankEq.of_ordNat` -/

@[expose] public section

namespace NoStepIndex
open Ordinals Ordinals.Ordinal

universe w

/-! ## The ordinals are a rank order -/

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

/-- Low priority: after the instances of `Model/Tower/HasRank.lean`, which compare the syntax. -/
instance (priority := low) RankLe.of_ordNat {r s : Ordinal.{w}} {m n : Nat} [hr : OrdNat r m]
    [hs : OrdNat s n] [h : NatLe m n] : RankLe r s :=
  ⟨by rw [hr.eq, hs.eq]; exact ofNat_le_ofNat_iff.2 h.le⟩

instance RankLe.le_omega {r : Ordinal.{w}} {n : Nat} [hr : OrdNat r n] : RankLe r ω :=
  ⟨hr.eq ▸ Std.le_of_lt (ofNat_lt_omega n)⟩

/-- Low priority: it asks `RankIn ω β`. -/
instance (priority := low) RankIn.of_omega {r : Ordinal.{w}} {n : Nat} [hr : OrdNat r n]
    {β : Bound Ordinal.{w}} [RankIn ω β] : RankIn r β :=
  RankIn.of_le (hr.eq ▸ Std.le_of_lt (ofNat_lt_omega n))

/-- The rank `Rank.succ 2` is computed as the numeral `2 + 1`, so that a hypothesis `[RankIn 3 β]`
applies to it. Tried before `RankEq.refl`; it fails at once on a rank not finite by its syntax. -/
instance RankEq.of_ordNat {r : Ordinal.{w}} {n : Nat} [hr : OrdNat r n] :
    RankEq r (OfNat.ofNat n) :=
  ⟨hr.eq⟩

end NoStepIndex

end
