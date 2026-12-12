module

public import NoStepIndex.Model.Tower.HasRank

/-! # Comparing ranks by instance search

`RankLe a b` is the comparison `a ≤ b` of two ranks, proved by instance search. It is the side
condition of storing a proposition of the rank found by `HasRank` at a given rank:
`FitsBelow s P` holds when instance search finds a rank `r` for `P` (`HasRank P r`) and proves
`r ≤ s` (`RankLe r s`). `FitsBelow` is the condition that the introduction rule of the floor
modality (`Model/Tower/Floor.lean`) asks of every hypothesis of the proof context.

The generic instances follow the syntax of the rank expressions that `HasRank` produces:
reflexivity, the least rank `Rank.zero`, a successor on the right (`a ≤ b → a ≤ Rank.succ b`),
successors on both sides, a maximum on the left (both arguments), and a maximum on the right
(either argument, at a lower priority). Every instance with a premise makes one of its arguments
smaller, so the search terminates; there is no transitivity instance.

**On `Nat`.** The numerals `0`, `1`, ... are not syntactically `Rank.zero` and `Rank.succ _`, so the
generic instances do not see them. The comparison of numerals is not decided by `decide` either:
instance search unifies at the transparency of instances, at which `Nat.ble 1 3` does not reduce
(an instance `[IsTrue (Nat.ble a b)] → RankLe a b` is never found). Three structural instances
on `Nat` do the work instead: `0 ≤ b`, `a ≤ b → a + 1 ≤ b + 1` (whose conclusion matches every
numeral above zero and the successor `Rank.succ a`, which is `Nat.succ a` on `Nat`), and
`Nat.max` on the left (the maximum that `RankEq.max_nat` computes). A comparison of numerals
`a ≤ b` costs `a + 1` steps. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

section
variable {I : Type u} [Rank I]

/-- The comparison `a ≤ b` of two ranks, proved by instance search. -/
class RankLe (a b : I) : Prop where
  /-- The comparison. -/
  le : a ≤ b

namespace RankLe

instance refl (a : I) : RankLe a a := ⟨Rank.le_refl a⟩

instance zero (b : I) : RankLe Rank.zero b := ⟨Rank.zero_le b⟩

instance succ_right {a b : I} [h : RankLe a b] : RankLe a (Rank.succ b) :=
  ⟨Rank.le_trans h.le (Rank.le_succ b)⟩

instance succ_succ {a b : I} [h : RankLe a b] : RankLe (Rank.succ a) (Rank.succ b) :=
  ⟨Rank.succ_le_succ_iff.mpr h.le⟩

instance max_left {a b c : I} [h₁ : RankLe a c] [h₂ : RankLe b c] : RankLe (Rank.max a b) c :=
  ⟨Rank.max_le h₁.le h₂.le⟩

instance (priority := low) le_max_left {a b c : I} [h : RankLe a b] :
    RankLe a (Rank.max b c) :=
  ⟨Rank.le_trans h.le (Rank.le_max_left b c)⟩

instance (priority := low) le_max_right {a b c : I} [h : RankLe a c] :
    RankLe a (Rank.max b c) :=
  ⟨Rank.le_trans h.le (Rank.le_max_right b c)⟩

/-- A strict comparison gives a successor on the left. -/
theorem of_lt {a b : I} (h : a < b) : RankLe (Rank.succ a) b := ⟨Rank.succ_le_of_lt h⟩

end RankLe

end

/-! ## On `Nat` -/

namespace RankLe

instance nat_zero (b : Nat) : RankLe (0 : Nat) b := ⟨Nat.zero_le b⟩

instance nat_succ {a b : Nat} [h : RankLe a b] : RankLe (a + 1) (b + 1) :=
  ⟨Nat.succ_le_succ h.le⟩

instance nat_max {a b c : Nat} [h₁ : RankLe a c] [h₂ : RankLe b c] : RankLe (Nat.max a b) c :=
  ⟨Nat.max_le.mpr ⟨h₁.le, h₂.le⟩⟩

end RankLe

/-! ## Fitting below a rank -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- `P` fits at `s`, found by instance search: the condition of the introduction rule of the
floor modality on the hypotheses of the context. -/
class FitsBelow (s : I) (P : IProp I B GF) : Prop where
  /-- `P` fits at `s`. -/
  fits : Fits s P

/-- A proposition fits at every rank above the rank found for it. -/
instance FitsBelow.of_hasRank {r s : I} {P : IProp I B GF} [HasRank P r] [h : RankLe r s] :
    FitsBelow s P :=
  ⟨HasRank.fits_of_le h.le⟩

end

/-! ## Tests -/

namespace RankLeTest

/-! ### At `Nat` -/

example : RankLe (1 : Nat) 3 := inferInstance
example : RankLe (Rank.succ Rank.zero : Nat) 1 := inferInstance
example : RankLe (Rank.succ (Rank.succ Rank.zero) : Nat) 5 := inferInstance
example : RankLe (Nat.max (Rank.succ 2) 4 : Nat) 4 := inferInstance
example : RankLe (Rank.max (Rank.succ 2) 4 : Nat) 4 := inferInstance

example : True := by
  fail_if_success have : RankLe (Nat.max (Rank.succ 2) 4 : Nat) 3 := inferInstance
  fail_if_success have : RankLe (2 : Nat) 1 := inferInstance
  trivial

/-! ### At any rank type -/

section
variable {I : Type u} [Rank I] (r s : I)

example : RankLe r (Rank.succ (Rank.succ r)) := inferInstance
example : RankLe (Rank.max Rank.zero (Rank.succ r)) (Rank.succ r) := inferInstance
example : RankLe (Rank.max r s) (Rank.succ (Rank.max r s)) := inferInstance
example : RankLe r (Rank.max s r) := inferInstance
example [RankLe r s] : RankLe (Rank.succ r) (Rank.succ (Rank.succ s)) := inferInstance

/-- A hypothesis is used as it is: here the comparison of a rank `Rank.succ Rank.zero` (that of
ghost state of rank `Rank.zero`) with an abstract rank `r` above zero. -/
example [RankLe (Rank.succ Rank.zero) r] : RankLe (Rank.max Rank.zero (Rank.succ Rank.zero)) r :=
  inferInstance

example : True := by
  fail_if_success have : RankLe (Rank.succ r) r := inferInstance
  fail_if_success have : RankLe r s := inferInstance
  trivial

end

/-! ### Fitting below a rank

The ghost state of a rank is any element of `GF` at the carrier of that rank: ownership of it is
`Pred.ownM (World.point r a)`, of rank `Rank.succ r`. -/

section
variable {B : Type} {GF : Type → Type} [UCMRA B] [∀ X, UCMRA (GF X)]

example (b : B) (x : GF (Carrier B GF 2)) :
    FitsBelow (5 : Nat) (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 2 x)) :
      IProp Nat B GF) :=
  inferInstance

/-- Ghost state of rank `2` has rank `3`: its ownership does not fit below `2`. -/
example : True := by
  fail_if_success have : (∀ x : GF (Carrier B GF 2),
      FitsBelow 2 (Pred.ownM (World.point 2 x) : IProp Nat B GF)) :=
    fun _ => inferInstance
  trivial

end

end RankLeTest

end NoStepIndex

end

end
