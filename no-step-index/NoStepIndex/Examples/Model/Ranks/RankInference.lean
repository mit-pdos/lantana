import NoStepIndex.Model.Tower.HasRank
import NoStepIndex.Model.InvTower.Invariants

/-! # Rank inference

Tests of `Model/Tower/HasRank.lean`, where fitting at a rank (`docs/two-foundations.md` §2) is
found by instance search. Each test asks for the rank of a proposition in which no rank is
written, as `∃ r, HasRank P r` (proved by `⟨_, inferInstance⟩`), or states the rank term found,
at `I := Nat` and at `I := Ordinals.Ordinal.{0}`; the last ones compare ranks (`RankLe`). The
ghost state of a rank is any element of `GF` at the carrier of that rank: ownership of it is
`Pred.ownM (World.point r a)`.

* Connectives, modalities, binders over any type and big separating conjunctions are ranked with
  no annotation, provided the rank of the body of a binder does not depend on the bound variable.
* A body whose rank depends on the bound variable is not ranked: it needs a manual instance (at
  the limit rank `ω`), after which it is used freely inside larger formulas.
* Storing at a rank `u` needs the comparison `r ≤ u` with the rank found: `decide` on `Nat`, the
  order laws on the ordinals. A connective defined by `def` needs an instance of its own.
* An invariant handle at a label of rank `r` is ranked `Rank.succ r` and does not fit at `r`. -/

noncomputable section

namespace NoStepIndex
namespace Ranks.RankInference
open Iris Iris.BI ORA

universe u v

/-! ## `HasRank` at `I := Nat` -/

section Nat
variable {B : Type} {GF : Type → Type} [UCMRA B] [∀ X, UCMRA (GF X)]

/-- The rank found is `Rank.succ 2` (the `Rank.zero` of the base is simplified away), checked
as `3` by unfolding. -/
example (b : B) (x : GF (Carrier B GF 2)) :
    HasRank (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 2 x)) : IProp Nat B GF) 3 :=
  inferInstance

/-- Nested connectives, modalities and binders; the bound variable `n` occurs in the body (in
the elements owned) but not in its rank. -/
example (b : B) (x : Nat → GF (Carrier B GF 2)) (y : Nat → GF (Carrier B GF 0))
    (q : Carrier B GF 4) :
    ∃ r, HasRank (iprop(∀ n : Nat, ⌜n < 5⌝ → ∃ c : Bool, ⌜c = true⌝ ∗
        ((Pred.ownM (World.base b) ∗ □ Pred.ownM (World.point 2 (x n))) -∗
          |==> (lift 4 q ∧ <pers> Pred.ownM (World.point 0 (y n))) ∨ ▷ False)) :
      IProp Nat B GF) r :=
  ⟨_, inferInstance⟩

/-- The rank found for it is `max (Rank.succ 2) (max 4 (Rank.succ 0))`, checked as `4` by
evaluation. -/
example (b : B) (x : Nat → GF (Carrier B GF 2)) (y : Nat → GF (Carrier B GF 0))
    (q : Carrier B GF 4) :
    HasRank (iprop(∀ n : Nat, ⌜n < 5⌝ → ∃ c : Bool, ⌜c = true⌝ ∗
        ((Pred.ownM (World.base b) ∗ □ Pred.ownM (World.point 2 (x n))) -∗
          |==> (lift 4 q ∧ <pers> Pred.ownM (World.point 0 (y n))) ∨ ▷ False)) :
      IProp Nat B GF) 4 :=
  inferInstance

/-- The derived connectives `∗-∗`, `↔`, `<affine>` and the big separating conjunction. -/
example (b : B) (l : List Nat) (z : Nat → GF (Carrier B GF 1)) :
    ∃ r, HasRank (iprop((<affine> Pred.ownM (World.base b) ∗-∗ emp) ↔
        [∗list] k ↦ j ∈ l, ⌜k < 3⌝ ∗ Pred.ownM (World.point 1 (z j))) : IProp Nat B GF) r :=
  ⟨_, inferInstance⟩

/-- Higher-order quantification: over all raw predicates of rank `2`, and over all propositions
that fit at rank `3`. -/
example :
    ∃ r, HasRank (iprop(∀ q : Carrier B GF 2, lift 2 q -∗ |==> lift 2 q) : IProp Nat B GF) r :=
  ⟨_, inferInstance⟩

example :
    ∃ r, HasRank (iprop(∀ P : {P : IProp Nat B GF // Fits 3 P}, □ P.1 → P.1 ∗ P.1)) r :=
  ⟨_, inferInstance⟩

/-- Storage: a proposition is stored at rank `5` by comparing the rank found with `5`, by
`decide` on `Nat`. -/
example (b : B) (x : GF (Carrier B GF 2)) :
    lift 5 (repr 5 (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 2 x)))) =
      (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 2 x)) : IProp Nat B GF) :=
  HasRank.lift_repr_of_le (by decide)

/-- `HasRank.of_eq` restates a rank found by an equal one; on `Nat` the maximum of ranks is the
maximum of numbers, so `max 1 2 = 2` by `rfl`. -/
example (P Q : IProp Nat B GF) [HasRank P 1] [HasRank Q 2] :
    HasRank iprop(P ∗ Q) (max 1 2) :=
  HasRank.of_eq (r := 2) rfl

/-- A body whose rank depends on the bound variable has no common rank: instance search fails
(and on `Nat` there is no rank above all the `n + 1`). -/
example : True := by
  fail_if_success have : ∀ e : (n : Nat) → GF (Carrier B GF n), ∃ r, HasRank (iprop(∃ n : Nat,
    Pred.ownM (World.point n (e n))) : IProp Nat B GF) r :=
    fun _ => ⟨_, inferInstance⟩
  trivial

/-- A connective defined by `def` is opaque to instance search: a library exports its rank once,
by an instance. -/
def ownZero (x : Nat → GF (Carrier B GF 0)) (γ : Nat) : IProp Nat B GF :=
  Pred.ownM (World.point 0 (x γ))

example : True := by
  fail_if_success have : ∀ x : Nat → GF (Carrier B GF 0),
      ∃ r, HasRank (iprop(∀ γ, ownZero x γ) : IProp Nat B GF) r :=
    fun _ => ⟨_, inferInstance⟩
  trivial

scoped instance (x : Nat → GF (Carrier B GF 0)) (γ : Nat) :
    HasRank (ownZero x γ : IProp Nat B GF) 1 :=
  HasRank.ownM_point 0 (x γ)

example (x : Nat → GF (Carrier B GF 0)) :
    HasRank (iprop(∀ γ, ownZero x γ ∗ ownZero x (γ + 1)) : IProp Nat B GF) 1 := inferInstance

/-- A local instance takes precedence over the instances, e.g. after weakening a rank by hand. -/
example (b : B) : HasRank (iprop(Pred.ownM (World.base b) ∗ emp) : IProp Nat B GF) 7 := by
  have : HasRank (Pred.ownM (World.base b) : IProp Nat B GF) 7 :=
    HasRank.mono (P := Pred.ownM (World.base b)) (Nat.zero_le 7)
  exact inferInstance

/-- An invariant handle at a label of rank `r` is ranked `Rank.succ r`, and does not fit at `r`
(`not_fits_invAt`, for a nonempty namespace). -/
example {U : Type → Type} [InvIn GF U] {N : Name → Prop} (hN : ∃ i, N i) (r : Nat)
    (x : LabelAt B GF U r) : Fits (Rank.succ r) (invAt N r x) ∧ ¬Fits r (invAt N r x) :=
  ⟨HasRank.fits, not_fits_invAt hN⟩

end Nat

/-! ## A handle and the rank found for its body -/

/-- The invariant of `emp` at the rank found for `emp`, `0`. -/
def defaultHandle : IProp Nat Unit (Over NoNames RegF) := invP NSet.univ emp

/-- The same text under the weaker local bound `HasRank emp 1`: the invariant of `emp` at the
rank `1`. -/
def weakenedHandle : IProp Nat Unit (Over NoNames RegF) := by
  have : HasRank (emp : IProp Nat Unit (Over NoNames RegF)) 1 := HasRank.mono (Nat.zero_le 1)
  exact invP NSet.univ emp

theorem fits_defaultHandle : Fits 1 defaultHandle := by
  unfold defaultHandle
  exact HasRank.fits

theorem not_fits_weakenedHandle : ¬Fits 1 weakenedHandle := by
  unfold weakenedHandle
  exact not_fits_invAt ⟨0, trivial⟩

/-- A local bound changes the invariant that a handle denotes: `invP N P` is the invariant at
the rank that `HasRank` finds for `P`, an upper bound, so the same text under a weaker local
instance is another invariant. -/
theorem defaultHandle_ne_weakenedHandle : defaultHandle ≠ weakenedHandle :=
  fun e => not_fits_weakenedHandle (e ▸ fits_defaultHandle)

/-! ## `HasRank` at `I := Ordinals.Ordinal.{0}` -/

section Ordinal
open Ordinals Ordinals.Ordinal
variable {B : Type v} {GF : Type (max 1 v) → Type (max 1 v)} [UCMRA B] [∀ X, UCMRA (GF X)]

/-- The same composite proposition at the ordinals, with ghost state at the limit rank `ω` and a
lift from `ω + 1`. -/
example (b : B) (x : Nat → GF (Carrier B GF 2)) (y : Nat → GF (Carrier B GF ω))
    (q : Carrier B GF (succ ω)) :
    ∃ r, HasRank (iprop(∀ n : Nat, ⌜n < 5⌝ → ∃ c : Bool, ⌜c = true⌝ ∗
        ((Pred.ownM (World.base b) ∗ □ Pred.ownM (World.point 2 (x n))) -∗
          |==> (lift (succ ω) q ∧ <pers> Pred.ownM (World.point ω (y n))) ∨ ▷ False)) :
      IProp Ordinal.{0} B GF) r :=
  ⟨_, inferInstance⟩

/-- The rank found for it is `max (Rank.succ 2) (succ ω)` (the two ranks `Rank.succ ω` of
the ghost state and `succ ω` of the lift are merged); it is stored at `succ ω` by the order
laws. -/
example (b : B) (x : Nat → GF (Carrier B GF 2)) (y : Nat → GF (Carrier B GF ω))
    (q : Carrier B GF (succ ω)) :
    Fits (succ ω) (iprop(∀ n : Nat, ⌜n < 5⌝ → ∃ c : Bool, ⌜c = true⌝ ∗
        ((Pred.ownM (World.base b) ∗ □ Pred.ownM (World.point 2 (x n))) -∗
          |==> (lift (succ ω) q ∧ <pers> Pred.ownM (World.point ω (y n))) ∨ ▷ False)) :
      IProp Ordinal.{0} B GF) :=
  HasRank.fits_of_le (Std.max_le_iff.2
    ⟨Rank.succ_le_of_lt (Std.lt_trans (ofNat_lt_omega 2) (Rank.lt_succ ω)), Std.le_refl _⟩)

/-- Higher-order quantification at a limit rank. -/
example : ∃ r, HasRank (iprop(∀ q : Carrier B GF ω, lift ω q -∗ |==> lift ω q) :
    IProp Ordinal.{0} B GF) r :=
  ⟨_, inferInstance⟩

/-! ### A limit rank

The flag of rank `n` owns the element `e (ofNat n)` of the ghost state of rank `n`, for a family
`e` of elements, one at every rank. Each flag has a finite rank, and they are unbounded, so
`∃ n, flag e n` has no rank as the existential's instance looks for it (a common rank of the
body). One manual instance gives it the rank `ω`, at which it fits exactly (it fits at no finite
rank when the elements are valid and not below the unit); it is then used inside a larger
formula, under an existential, with the rank found automatically. -/

/-- The flag of rank `n`. -/
abbrev flag (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (n : Nat) : IProp Ordinal.{0} B GF :=
  Pred.ownM (World.point (ofNat n) (e (ofNat n)))

/-- Each flag has its own rank, found automatically. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (n : Nat) :
    HasRank (flag e n : IProp Ordinal.{0} B GF) (Rank.succ (ofNat n)) :=
  inferInstance

example : True := by
  fail_if_success have : ∀ e : (r : Ordinal.{0}) → GF (Carrier B GF r),
      ∃ r, HasRank (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) r :=
    fun _ => ⟨_, inferInstance⟩
  trivial

/-- The one manual instance: every flag fits at `ω`. -/
scoped instance hasRank_exists_flag (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) :
    HasRank (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ω :=
  ⟨Fits.exists fun n => HasRank.fits_of_le (Rank.succ_le_of_lt (ofNat_lt_omega n))⟩

/-- Used under an existential, with the rank found automatically: it is exactly `ω`. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) :
    HasRank (iprop(∃ m : Nat, ⌜0 < m⌝ ∗ (∃ n : Nat, flag e n) -∗
      |==> ∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ω :=
  inferInstance

/-- Storage at `ω`. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) :
    lift ω (repr ω (iprop(∃ m : Nat, ⌜0 < m⌝ ∗ (∃ n : Nat, flag e n) -∗
      |==> ∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF)) =
        iprop(∃ m : Nat, ⌜0 < m⌝ ∗ (∃ n : Nat, flag e n) -∗ |==> ∃ n : Nat, flag e n) :=
  HasRank.lift_repr_of_le (Std.le_refl _)

/-- Mixed with ghost state of rank `ω`, the rank found is `Rank.succ ω`. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (y : GF (Carrier B GF ω)) :
    HasRank (iprop((∃ n : Nat, flag e n) ∗
      Pred.ownM (World.point ω y)) : IProp Ordinal.{0} B GF) (Rank.succ ω) :=
  inferInstance

/-- `∃ n, flag e n` does not fit at any finite rank, when the elements are valid and not below
the unit: its exact depth is `ω`. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (he : ∀ r, ✓ e r)
    (hu : ∀ r, ¬e r ≼ₒ unit) (k : Nat) :
    ¬Fits (ofNat k) (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) := by
  refine not_fits_of_point (Pred.exists_holds.mpr
    ⟨k, Pred.ownM_holds.mpr ⟨World.point_valid_iff.mpr (he _), ord_refl _⟩⟩) fun h => ?_
  obtain ⟨n, hn⟩ := Pred.exists_holds.mp h
  have h' := (World.ord_iff.mp (Pred.ownM_holds.mp hn).2).2 (ofNat n)
  rw [World.point_snd_self, World.unit_snd] at h'
  exact hu _ h'

end Ordinal

/-! ## `RankLe` at `Nat` -/

example : RankLe (1 : Nat) 3 := inferInstance
example : RankLe (Rank.succ Rank.zero : Nat) 1 := inferInstance
example : RankLe (Rank.succ (Rank.succ Rank.zero) : Nat) 5 := inferInstance
example : RankLe (max (Rank.succ 2) 4 : Nat) 4 := inferInstance

example : True := by
  fail_if_success have : RankLe (max (Rank.succ 2) 4 : Nat) 3 := inferInstance
  fail_if_success have : RankLe (2 : Nat) 1 := inferInstance
  trivial

/-! ## `RankLe` at any rank type -/

section
variable {I : Type u} [Rank I] (r s : I)

example : RankLe r (Rank.succ (Rank.succ r)) := inferInstance
example : RankLe (max Rank.zero (Rank.succ r)) (Rank.succ r) := inferInstance
example : RankLe (max r s) (Rank.succ (max r s)) := inferInstance
example : RankLe r (max s r) := inferInstance
example [RankLe r s] : RankLe (Rank.succ r) (Rank.succ (Rank.succ s)) := inferInstance

/-- A hypothesis is used as it is: here the comparison of a rank `Rank.succ Rank.zero` (that of
ghost state of rank `Rank.zero`) with an abstract rank `r` above zero. -/
example [RankLe (Rank.succ Rank.zero) r] : RankLe (max Rank.zero (Rank.succ Rank.zero)) r :=
  inferInstance

example : True := by
  fail_if_success have : RankLe (Rank.succ r) r := inferInstance
  fail_if_success have : RankLe r s := inferInstance
  trivial

end

end Ranks.RankInference

end NoStepIndex

end
