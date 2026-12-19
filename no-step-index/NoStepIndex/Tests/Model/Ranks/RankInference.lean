module

public import NoStepIndex.Tests.Model.Ranks.Naturals
public import NoStepIndex.Tests.Model.Ranks.Omega
public import NoStepIndex.Model.Inv.Limits
public import NoStepIndex.Model.Inv.Ordinals

/-! # Rank inference

Tests of `Model/Tower/HasRank.lean`, where fitting at a rank (`docs/two-foundations.md` §2) is
found by instance search, at `I := Nat` (`Tests/Model/Ranks/Naturals.lean`) and at the
ordinals. Connectives, modalities, binders and
big separating conjunctions are ranked with no annotation when the rank of a body does not
depend on its bound variable; one that does needs a manual instance, at the limit rank `ω`.
Storing at a rank compares it with the rank found (`RankLe`). A handle denotes the invariant at
the rank found for its body, an upper bound, so a local bound changes it
(`defaultHandle_ne_weakenedHandle`). The side conditions of the rules of invariants are found the
same way: a bound contains a rank (`RankIn`), a bound is below another (`BoundLe`); and a masked
update under the bound `.rank b` has a rank at every pair of masks, while one under the top has
none (`not_fits_fupd_top`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Ranks.RankInference
open Iris Iris.BI ORA

universe u v

/-! ## `HasRank` at `I := Nat` -/

section Nat
variable {B : Type} {GF : Type → Type} [UCMRA B] [∀ X, UCMRA (GF X)]

/-- The rank found is `Rank.succ 2`, accepted as `3` by definitional unfolding. -/
example (b : B) (x : GF (Carrier B GF 2)) :
    HasRank (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 2 x)) : IProp Nat B GF) 3 :=
  inferInstance

/-- Nested connectives, modalities and binders; the bound variable occurs in the body but not in
its rank. The rank found is `4`: the maxima of numerals are computed. -/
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

/-- Higher-order quantification: over all carrier predicates of rank `2`, and over all propositions
that fit at rank `3`. -/
example :
    ∃ r, HasRank (iprop(∀ q : Carrier B GF 2, lift 2 q -∗ |==> lift 2 q) : IProp Nat B GF) r :=
  ⟨_, inferInstance⟩

example :
    ∃ r, HasRank (iprop(∀ P : {P : IProp Nat B GF // Fits 3 P}, □ P.1 → P.1 ∗ P.1)) r :=
  ⟨_, inferInstance⟩

/-- Storage at rank `5`, by comparing the rank found with `5` (`decide`). -/
example (b : B) (x : GF (Carrier B GF 2)) :
    lift 5 (repr 5 (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 2 x)))) =
      (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 2 x)) : IProp Nat B GF) :=
  HasRank.lift_repr_of_le (by decide)

/-- On `Nat` the maximum of ranks is the maximum of numbers (`HasRank.of_eq`, `rfl`). -/
example (P Q : IProp Nat B GF) [HasRank P 1] [HasRank Q 2] :
    HasRank iprop(P ∗ Q) (max 1 2) :=
  HasRank.of_eq (r := 2) rfl

/-- A body whose rank depends on the bound variable has no common rank: instance search
fails. -/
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

/-- An invariant handle at a label of rank `r` has rank `Rank.succ r` and does not fit at `r`
(`not_fits_invAt`). -/
example {U : Type → Type} [InvIn GF U] {N : NSet Name} (hN : ∃ i, i ∈ N) (r : Nat)
    (x : LabelAt B GF U r) : Fits (Rank.succ r) (invAt N r x) ∧ ¬Fits r (invAt N r x) :=
  ⟨HasRank.fits, not_fits_invAt hN⟩

end Nat

/-! ## A handle and the rank found for its body -/

/-- The invariant of `emp` at the rank found for `emp`, `0`. -/
def defaultHandle : IProp Nat Unit (Over NativeOnly RegF) := invP NSet.univ emp

/-- The same text under the weaker local bound `HasRank emp 1`: the invariant of `emp` at the
rank `1`. -/
def weakenedHandle : IProp Nat Unit (Over NativeOnly RegF) := by
  have : HasRank (emp : IProp Nat Unit (Over NativeOnly RegF)) 1 := HasRank.mono (Nat.zero_le 1)
  exact invP NSet.univ emp

theorem fits_defaultHandle : Fits 1 defaultHandle := by
  unfold defaultHandle
  exact HasRank.fits

theorem not_fits_weakenedHandle : ¬Fits 1 weakenedHandle := by
  unfold weakenedHandle
  exact not_fits_invAt ⟨0, NSet.mem_univ 0⟩

/-- A local bound changes the invariant that a handle denotes: `invP N P` is the invariant at
the rank that `HasRank` finds for `P`, an upper bound. -/
theorem defaultHandle_ne_weakenedHandle : defaultHandle ≠ weakenedHandle :=
  fun e => not_fits_weakenedHandle (e ▸ fits_defaultHandle)

/-! ## `HasRank` at `I := Ordinals.Ordinal.{0}` -/

section Ordinal
open Ordinals Ordinals.Ordinal
variable {B : Type v} {GF : Type (max 1 v) → Type (max 1 v)} [UCMRA B] [∀ X, UCMRA (GF X)]

/-- The same composite proposition at the ordinals, with ghost state at the limit rank `ω` and a
lift from `ω + 1`. The rank found is `max (Rank.succ 2) (succ ω)`; it is stored at `succ ω` by the
order laws. -/
example (b : B) (x : Nat → GF (Carrier B GF 2)) (y : Nat → GF (Carrier B GF ω))
    (q : Carrier B GF (succ ω)) :
    Fits (succ ω) (iprop(∀ n : Nat, ⌜n < 5⌝ → ∃ c : Bool, ⌜c = true⌝ ∗
        ((Pred.ownM (World.base b) ∗ □ Pred.ownM (World.point 2 (x n))) -∗
          |==> (lift (succ ω) q ∧ <pers> Pred.ownM (World.point ω (y n))) ∨ ▷ False)) :
      IProp Ordinal.{0} B GF) :=
  HasRank.fits_of_le
    (Std.max_le_iff.2 ⟨Rank.succ_le_of_lt (Ranks.Omega.ofNat_lt_succ_omega 2), Std.le_refl _⟩)

/-- Higher-order quantification at a limit rank. -/
example : ∃ r, HasRank (iprop(∀ q : Carrier B GF ω, lift ω q -∗ |==> lift ω q) :
    IProp Ordinal.{0} B GF) r :=
  ⟨_, inferInstance⟩

/-! ### A limit rank

The flags `flag e n` have finite ranks, unbounded, so `∃ n, flag e n` has no common rank for
instance search; one manual instance gives it the rank `ω`, at which it fits exactly. -/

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

/-- The one manual instance: every flag fits at `ω` (`Ranks.Omega.hasRank_exists`). -/
scoped instance hasRank_exists_flag (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) :
    HasRank (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ω :=
  Ranks.Omega.hasRank_exists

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

/-- `∃ n, flag e n` does not fit at any finite rank when the elements are valid and not below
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

/-- A hypothesis is used as it is: the comparison of `Rank.succ Rank.zero` with an abstract rank
`r`. -/
example [RankLe (Rank.succ Rank.zero) r] : RankLe (max Rank.zero (Rank.succ Rank.zero)) r :=
  inferInstance

example : True := by
  fail_if_success have : RankLe (Rank.succ r) r := inferInstance
  fail_if_success have : RankLe r s := inferInstance
  trivial

end

/-! ## Ranks in a bound, and the order of bounds -/

/-- At `Nat`, a bound contains the ranks below it, by comparing numerals. -/
example : RankIn (2 : Nat) (.rank 3) := inferInstance
example : RankIn (Rank.succ 1 : Nat) (.rank 5) := inferInstance

/-- The top contains every rank. -/
example : RankIn (6 : Nat) ⊤ := inferInstance

/-- The bound `.rank 6` contains the ranks below `6`, and not the rank `6` itself. -/
example : True := by
  fail_if_success have : RankIn (6 : Nat) (.rank 6) := inferInstance
  trivial

example : BoundLe (.rank (3 : Nat)) (.rank 5) := inferInstance
example : BoundLe (.rank (3 : Nat)) ⊤ := inferInstance

/-- A bound that contains `3` is at least `.rank 3`, so what is stored at `3` is used under it. -/
example (β : Bound Nat) [RankIn 3 β] : BoundLe (.rank 3) β := inferInstance

/-- It is also at least `.rank (Rank.succ 3)`, the bound of what an invariant of rank `3` stores,
which is so used under every bound that opens the invariant (`BoundLe.succ_of_rankIn`). Instance
search finds it at the successor written `Rank.succ 3`, not at the numeral `4`. -/
example (β : Bound Nat) [RankIn 3 β] : BoundLe (.rank (Rank.succ 3)) β := inferInstance

example (β : Bound Nat) [RankIn 3 β] : True := by
  fail_if_success have : BoundLe (.rank 4) β := inferInstance
  trivial

example : True := by
  fail_if_success have : BoundLe (⊤ : Bound Nat) (.rank 5) := inferInstance
  fail_if_success have : BoundLe (.rank (5 : Nat)) (.rank 3) := inferInstance
  trivial

section
open Ordinals Ordinals.Ordinal

/-- At the ordinals, the limit rank `ω` is in the bound of its successors. -/
example : RankIn (ω : Ordinal.{0}) (.rank (Rank.succ ω)) := inferInstance
example : RankIn (ω : Ordinal.{0}) (.rank (Rank.succ (Rank.succ ω))) := inferInstance

/-- A finite rank is in the bound of `ω`, whether it is written `ofNat n`, as a numeral or as a
successor: instance search reads it as a natural number (`Model/Inv/Ordinals.lean`). -/
example : RankIn (ofNat 2 : Ordinal.{0}) (.rank ω) := inferInstance
example : RankIn (2 : Ordinal.{0}) (.rank ω) := inferInstance
example : RankIn (Rank.succ (Rank.succ Rank.zero) : Ordinal.{0}) (.rank ω) := inferInstance

/-- A finite rank, written as a successor or as `ofNat n` at a variable `n`, is in the bound
`.rank (Rank.succ ω)`, which contains `ω` (`RankIn.of_omega`); the rank `1` is not in the bound of
the rank `1`, which contains the rank `0` alone. -/
example : RankIn (Rank.succ Rank.zero : Ordinal.{0}) (.rank (Rank.succ ω)) := inferInstance
example : RankIn (Rank.succ (Rank.succ Rank.zero) : Ordinal.{0}) (.rank (Rank.succ ω)) :=
  inferInstance
example (n : Nat) : RankIn (ofNat n : Ordinal.{0}) (.rank (Rank.succ ω)) := inferInstance
example : ¬RankIn (Rank.succ Rank.zero : Ordinal.{0}) (.rank (Rank.succ Rank.zero)) :=
  fun h => Std.lt_irrefl h.lt

/-- Two numerals compare, and a rank written as a successor is computed as its numeral. -/
example : RankLe (3 : Ordinal.{0}) 6 := inferInstance
example : RankEq (Rank.succ (2 : Ordinal.{0})) 3 := inferInstance

end

section
variable {I : Type u} [Rank I] (r : I) (β : Bound I)

example : RankIn r (.rank (Rank.succ r)) := inferInstance
example : RankIn r (⊤ : Bound I) := inferInstance
example : BoundLe β ⊤ := inferInstance
example [RankIn (Rank.succ r) β] : BoundLe (.rank (Rank.succ r)) β := inferInstance
example [RankIn r β] : BoundLe (.rank (Rank.succ r)) β := inferInstance

end

/-! ## Masked updates under a bound -/

section
variable {B : Type} {GF : Type → Type} [UCMRA B] [∀ X, UCMRA (GF X)] {U : Type → Type}
  [InvIn GF U] {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [Stratified D]
  (E₁ E₂ : NSet Name) (P : IProp Nat B GF)

/-- A masked update under the bound `.rank 3` has the rank `3`, at every pair of masks: a mask is a
set of names, with no rank. -/
example [HasRank P 1] : HasRank (fupd (.rank 3) (dec D) E₁ E₂ P) 3 := inferInstance

/-- With a postcondition of a higher rank, the rank of the postcondition. -/
example [HasRank P 5] : HasRank (fupd (.rank 3) (dec D) E₁ E₂ P) 5 := inferInstance

/-- Its handle has the next rank. -/
example [HasRank P 1] (N : NSet Name) [NativeLabel U] :
    HasRank (invP N (fupd (.rank 3) (dec D) E₁ E₂ P)) 4 := inferInstance

/-- A masked update under the top fits at no rank (`not_fits_fupd_top`): no rank is found, so it
is not the body of an invariant `invP`. Under the bound `.rank 0` no rank is found either: the
enabled tokens are kept at the rank zero. -/
example [HasRank P 1] [NativeLabel U] : True := by
  fail_if_success have : ∃ r, HasRank (fupd (⊤ : Bound Nat) (dec D) E₁ E₂ P) r :=
    ⟨_, inferInstance⟩
  fail_if_success have : IProp Nat B GF :=
    (invP NSet.univ (fupd (⊤ : Bound Nat) (dec D) E₁ E₂ P))
  fail_if_success have : ∃ r, HasRank (fupd (.rank (0 : Nat)) (dec D) E₁ E₂ P) r :=
    ⟨_, inferInstance⟩
  trivial

end

/-- At any rank type: the maximum of the bound and of the rank of the postcondition. -/
example {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
    [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
    {d : Label I B GF U → IProp I B GF} {b r : I} [DecBelow d b] [RankLe (Rank.succ Rank.zero) b]
    (E₁ E₂ : NSet Name) (P : IProp I B GF) [HasRank P r] :
    HasRank (fupd (.rank b) d E₁ E₂ P) (max b r) :=
  inferInstance

/-! ## Maxima at any rank type -/

section
variable {I : Type u} [Rank I] {B : Type v} {GF : Type (max u v) → Type (max u v)} [UCMRA B]
  [∀ X, UCMRA (GF X)] {r s : I}

/-- Of two ranks in order, the greater one, on either side. -/
example [RankLe s r] (p : Carrier B GF r) (q : Carrier B GF s) :
    HasRank (iprop(lift r p ∗ lift s q) : IProp I B GF) r := inferInstance

example [RankLe r s] (p : Carrier B GF r) (q : Carrier B GF s) :
    HasRank (iprop(lift r p ∗ lift s q) : IProp I B GF) s := inferInstance

/-- Ghost state at two ranks: the successor of their maximum; beside ghost state of the least
rank, the rank of the other. -/
example (x : GF (Carrier B GF r)) (y : GF (Carrier B GF s)) :
    HasRank (iprop(Pred.ownM (World.point r x) ∗ Pred.ownM (World.point s y)) : IProp I B GF)
      (Rank.succ (max r s)) := inferInstance

example (x : GF (Carrier B GF Rank.zero)) (y : GF (Carrier B GF r)) :
    HasRank (iprop(Pred.ownM (World.point Rank.zero x) ∗ Pred.ownM (World.point r y)) :
      IProp I B GF) (Rank.succ r) := inferInstance

end

end Tests.Model.Ranks.RankInference

end NoStepIndex

end
