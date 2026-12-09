/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.FUpd

/-! # Closed worlds

`NatRank`, the rank order of closed programs, with numerals, `+`, `max`, decidable comparisons
and the `simp` lemmas `rank_zero`, `rank_succ`, `rank_max`; `WorldSig.closed G`, the world
signature of the cameras `G` at the ranks `NatRank` with no application labels, with the same
structure at its ranks, its full invariant state `WorldSig.closed.invGS` (below the invariant
state of a `ModelGS` in context) and `FullDomain`; `rank_decide` for comparisons of ranks. -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

universe u

/-! ## The rank order -/

/-- The rank order of closed programs: the natural numbers, in the universe of the cameras. -/
abbrev NatRank : Type u := ULift.{u} Nat

instance : Add NatRank.{u} := ⟨fun a b => ⟨a.down + b.down⟩⟩

instance : Max NatRank.{u} := ⟨fun a b => ⟨Nat.max a.down b.down⟩⟩

namespace NatRank

/-- Equality of ranks is equality of numbers, which `decide` evaluates (the derived instance of
`ULift` does not reduce). -/
instance decidableEq : DecidableEq NatRank.{u} := fun a b =>
  decidable_of_iff (a.down = b.down) ⟨congrArg ULift.up, congrArg ULift.down⟩

@[simp] theorem rank_zero : (Rank.zero : NatRank.{u}) = 0 := rfl

@[simp] theorem rank_succ (a : NatRank.{u}) : Rank.succ a = a + 1 := rfl

@[simp] theorem rank_max (a b : NatRank.{u}) : Rank.max a b = max a b :=
  Rank.max_eq_ulift_nat_max a b

end NatRank

/-! ## The world signature -/

/-- The closed world signature of the cameras `G`: the ranks `NatRank`, no application labels.
A `def`, so that the instances stated over a world signature are found at it. -/
def WorldSig.closed (G : GSig.{u}) : WorldSig.{u} where
  I := NatRank.{u}
  G := G
  U := fun _ => PEmpty

namespace WorldSig.closed

variable {G : GSig.{u}}

/-! The structure of `NatRank`, at the rank order of a closed world. -/

instance (n : Nat) : OfNat (closed G).I n := inferInstanceAs (OfNat NatRank n)

instance : DecidableEq (closed G).I := NatRank.decidableEq

instance (a b : (closed G).I) : Decidable (a < b) := instDecidableLtULiftNat a b

instance (a b : (closed G).I) : Decidable (a ≤ b) := instDecidableLeULiftNat a b

instance : Add (closed G).I := inferInstanceAs (Add NatRank)

instance : Max (closed G).I := inferInstanceAs (Max NatRank)

@[simp] theorem rank_zero : (Rank.zero : (closed G).I) = 0 := rfl

@[simp] theorem rank_succ (a : (closed G).I) : Rank.succ a = a + 1 := rfl

@[simp] theorem rank_max (a b : (closed G).I) : Rank.max a b = max a b :=
  NatRank.rank_max a b

/-- Instance search computes a maximum of ranks by `max`, which reduces. -/
instance (priority := default + 1) rankEq_max (a b : (closed G).I) :
    RankEq (Rank.max a b) (max a b) :=
  ⟨rank_max a b⟩

/-! ## The invariant state -/

/-- No application labels: the empty interpretation. -/
def interp : (r : (closed G).I) → (closed G).U (Carrier (GRes (closed G).G) (closed G).U r) →
    IProp (closed G) :=
  fun _ u => nomatch u

instance : Stratified (interp (G := G)) := ⟨fun _ u => nomatch u⟩

/-- The full invariant state. At a low priority, so that the invariant state of a `ModelGS` in
context is found first. -/
@[reducible] instance (priority := low) invGS : InvGS (closed G) := InvGS.full interp

instance fullDomain : FullDomain (closed G) := FullDomain.full interp

end WorldSig.closed

/-- Decide a comparison of closed ranks: `Rank.zero`, `Rank.succ` and `Rank.max` become `0`,
`+ 1` and `max`, then `decide`. -/
macro "rank_decide" : tactic =>
  `(tactic| ((try simp only [WorldSig.closed.rank_zero, WorldSig.closed.rank_succ,
    WorldSig.closed.rank_max, NatRank.rank_zero, NatRank.rank_succ, NatRank.rank_max]) <;>
    decide))

end Lantana
