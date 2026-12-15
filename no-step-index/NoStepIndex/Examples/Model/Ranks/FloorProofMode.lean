import NoStepIndex.Model.InvTower.Invariants

/-! # The floor in the proof mode

Tests of the floor modality of `Model/Tower/Floor.lean` (`docs/two-foundations.md` §2): the
condition of its introduction, `FitsBelow s P`, found by instance search; `imodintro` on a goal
`floor s Q`; a hypothesis `floor s P` used as `P`; a goal `floor s P` built under the floor; the
rank of a floor found by rank inference. The ghost state of a rank is any element of `GF` at the
carrier of that rank: ownership of it is `Pred.ownM (World.point r a)`, of rank `Rank.succ r`.
The last section tests `floor_invAt` and the stated limit `not_fits_invAt`
(`Model/InvTower/Invariants.lean`): the handle of an invariant does not fit at the rank of its
own label. -/

noncomputable section

namespace NoStepIndex
namespace Ranks.FloorProofMode
open Iris Iris.BI ORA Iris.ProofMode

variable {B : Type} {GF : Type → Type} [UCMRA B] [∀ X, UCMRA (GF X)]

/-! ## Fitting below a rank -/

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

/-- The rank of a floor is found by rank inference, under a binder and a modality: a proposition
that floors its parts at `Rank.succ r` has the rank `Rank.succ r`, whatever the parts. -/
example {I : Type} [Rank I] {r : I} (G : Nat → IProp I B GF) (b : B) :
    HasRank (iprop(∃ n, Pred.ownM (World.base b) ∗ □ floor (Rank.succ r) (G n)) : IProp I B GF)
      (Rank.succ r) :=
  inferInstance

/-! ## The modality -/

/-- Introduction with hypotheses of rank below `3` (the base, rank `0`; ghost state of rank `1`,
rank `2`) and at `3` (ghost state of rank `2`); the hypothesis of rank `4` (ghost state of rank
`3`) is framed out first. -/
example (b : B) (x : GF (Carrier B GF 1)) (y : GF (Carrier B GF 2)) (z : GF (Carrier B GF 3)) :
    (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 1 x) ∗
        Pred.ownM (World.point 2 y) ∗ Pred.ownM (World.point 3 z)) : IProp Nat B GF) ⊢
      floor 3 iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 1 x) ∗
        Pred.ownM (World.point 2 y)) ∗ Pred.ownM (World.point 3 z) := by
  iintro ⟨Hb, Hx, Hy, Hz⟩
  isplitl [Hb Hx Hy]
  · imodintro
    isplitl [Hb]
    · iexact Hb
    isplitl [Hx]
    · iexact Hx
    · iexact Hy
  · iexact Hz

/-- A hypothesis of rank `4` in the context: the introduction at `3` fails, and succeeds once it
is cleared. -/
example (b : B) (z : GF (Carrier B GF 3)) :
    (iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 3 z)) : IProp Nat B GF) ⊢
      floor 3 (Pred.ownM (World.base b)) := by
  iintro ⟨Hb, Hz⟩
  fail_if_success imodintro
  iclear Hz
  imodintro
  iexact Hb

/-- An intuitionistic hypothesis of rank `≤ s` stays across the introduction; a pure fact moved
to the Lean context is used after it. -/
example (b : B) (x : GF (Carrier B GF 1)) (φ : Prop) :
    ⊢ (iprop(□ Pred.ownM (World.point 1 x) -∗ ⌜φ⌝ -∗ Pred.ownM (World.base b) -∗
        floor 2 iprop(Pred.ownM (World.base b) ∗ Pred.ownM (World.point 1 x) ∗
          Pred.ownM (World.point 1 x) ∗ ⌜φ⌝)) : IProp Nat B GF) := by
  iintro #Hx %hφ Hb
  imodintro
  isplitl [Hb]
  · iexact Hb
  isplitl []
  · iexact Hx
  isplitl []
  · iexact Hx
  · ipureintro
    exact hφ

/-- At an abstract rank, with the comparison as a hypothesis: a hypothesis of the rank `t`
fits below `s` when `t ≤ s` is known to instance search. -/
example {I : Type} [Rank I] {s t : I} [RankLe t s] (p : Carrier B GF t) (b : B) :
    (iprop(lift t p ∗ Pred.ownM (World.base b)) : IProp I B GF) ⊢
      floor s iprop(lift t p ∗ Pred.ownM (World.base b)) := by
  iintro ⟨Hp, Hb⟩
  imodintro
  isplitl [Hp]
  · iexact Hp
  · iexact Hb

/-- A floored hypothesis fits: it stays across the introduction of a floor at a larger rank. -/
example {I : Type} [Rank I] {s t : I} [RankLe s t] (P : IProp I B GF) :
    (floor s P : IProp I B GF) ⊢ floor t (floor s P) := by
  iintro H
  imodintro
  iexact H

/-! ## Floored hypotheses and goals -/

/-- A hypothesis `floor s P` is used as `P`: stripped by `imod`, closed by `iexact`, and
destructed under the floor. -/
example {I : Type} [Rank I] {s : I} (P Q : IProp I B GF) :
    (floor s iprop(P ∗ Q) : IProp I B GF) ⊢ iprop(Q ∗ floor s P) := by
  iintro H
  icases H with ⟨HP, HQ⟩
  imod HQ
  isplitl [HQ]
  · iexact HQ
  · iexact HP

/-- A floor of an existential is destructed under the floor, and a stored wand is applied. -/
example {I : Type} [Rank I] {s : I} (Ψ : Nat → IProp I B GF) (R : IProp I B GF) :
    (iprop(floor s iprop(∃ n, Ψ n) ∗ floor s iprop(∀ n, Ψ n -∗ R)) : IProp I B GF) ⊢ R := by
  iintro ⟨H, Hw⟩
  icases H with ⟨%n, HΨ⟩
  iapply Hw
  iexact HΨ

/-- A floor of a conjunction is destructed under the floor: keeping one side in the spatial
context, both in the intuitionistic one. -/
example {I : Type} [Rank I] {s : I} (P Q : IProp I B GF) :
    (iprop(floor s iprop(P ∧ Q) ∗ □ floor s iprop(P ∧ Q)) : IProp I B GF) ⊢
      iprop(floor s Q ∗ Q ∗ P) := by
  iintro ⟨H, #H'⟩
  icases H with ⟨-, HQ⟩
  icases H' with ⟨HP', HQ'⟩
  isplitl [HQ]
  · iexact HQ
  isplitl []
  · iexact HQ'
  · iexact HP'

/-- A floor of a universal is specialized under the floor, and a goal that is the floor of a
universal is introduced under it. -/
example {I : Type} [Rank I] {s : I} (Ψ : Nat → IProp I B GF) :
    (floor s iprop(∀ n, Ψ n) : IProp I B GF) ⊢ floor s iprop(∀ n, Ψ (n + 1)) := by
  iintro H
  iintro %n
  ispecialize H $$ %(n + 1)
  iexact H

/-- A hypothesis that fits proves its own floor by `iexact`, whatever else is in the context
(here a hypothesis of rank `4`, above the floor's rank). -/
example (x : GF (Carrier B GF 1)) (z : GF (Carrier B GF 3)) :
    Pred.ownM (World.point (I := Nat) 1 x) ∗ Pred.ownM (World.point (I := Nat) 3 z) ⊢
      floor 3 (Pred.ownM (World.point (I := Nat) 1 x)) := by
  iintro ⟨Hx, -⟩
  iexact Hx

/-- A goal that is a floor of an existential, a `∗`, a `∨` and a pure fact is built under the
floor, from a hypothesis that fits, with a hypothesis of rank `4` in the context (so that
`imodintro` is not available). -/
example (x : GF (Carrier B GF 1)) (z : GF (Carrier B GF 3)) :
    Pred.ownM (World.point (I := Nat) 1 x) ∗ Pred.ownM (World.point (I := Nat) 3 z) ⊢
      floor 3 iprop(∃ n : Nat, ⌜n = 1⌝ ∗ (iprop(False) ∨
        Pred.ownM (World.point (I := Nat) 1 x))) ∗ floor 0 iprop(True) := by
  iintro ⟨Hx, Hz⟩
  isplitl [Hx]
  · iexists 1
    isplitr
    · ipureintro; rfl
    · iright
      iexact Hx
  · itrivial

/-- A floor of a persistent proposition is persistent: it moves to the intuitionistic context and
is used twice. -/
example {I : Type} [Rank I] {s : I} (P : IProp I B GF) :
    (floor s iprop(□ P) : IProp I B GF) ⊢ iprop(P ∗ P) := by
  iintro #H
  isplitl []
  · iexact H
  · iexact H

/-! ## The handle of an invariant at the rank of its label -/

section Invariants
variable {I : Type} [Rank I] {U : Type → Type} [InvIn GF U]

/-- A hypothesis that is the floor of the handle of an invariant at the rank of its label is
`False` (`floor_invAt`). -/
example {r : I} (N : Name → Prop) (x : LabelAt B GF U r) (Q : IProp I B GF) :
    floor r (invAt N r x) ⊢ Q := by
  iintro H
  iexfalso
  iapply floor_invAt
  iexact H

/-- The handle of an invariant at a label of rank `r` fits at the successor of `r`, and not at
`r` (`not_fits_invAt`, for a nonempty namespace). -/
example {r : I} (N : Name → Prop) (hN : ∃ i, N i) (x : LabelAt B GF U r) :
    Fits (Rank.succ r) (invAt N r x) ∧ ¬Fits r (invAt N r x) :=
  ⟨HasRank.fits, not_fits_invAt hN⟩

end Invariants

end Ranks.FloorProofMode

end NoStepIndex

end
