module

public import NoStepIndex.ProgramLogic.Level.Level
public import NoStepIndex.ProgramLogic.Stored.Judgment

/-! # Stored judgments in the tower

The stored judgment (`stored`, `NoStepIndex/ProgramLogic/Stored/Judgment.lean`) is what is known
for the step of the program; it is the judgment at the empty hypotheses (`stored_eq_pwp`). This
file keeps it at a rank of the tower.

A stored judgment can be kept in an invariant because it is the judgment, and the judgment
fits. Over the cut at `r` the stored judgment is the judgment at the level `r`
(`storedAt_eq_pwpAt`), which fits at `r` on the configurations whose mask is inside the cut and
whose postcondition fits (`fits_pwp_iface`, `NoStepIndex/ProgramLogic/Level/WeakestPre.lean`: the
step preserves fitting there, and so does its greatest fixed point). So the stored judgment over
the cut at `r` fits at `r` (`fits_storedAt`), and an invariant of rank `r` holds it. No rank is
assigned to the judgment by hand. A claim of a knowledge that mentions itself has a validity of
mixed variance, which need not have a fixed point; it is stored by the rule of storage of the
model, induction on the generation of a knowledge (`fits_known`,
`NoStepIndex/Model/Combined/Support.lean`; `NoStepIndex/ProgramLogic/Combined/Claims.lean`).

Two ways to keep a judgment at a rank `r` follow:

* **over the cut** at `r`: `storedAt r J (E, e, Φ)`, the judgment `pwpAt r J ⊥ E e Φ`
  (`storedAt_eq_pwpAt`). The stored code runs below `r`: it opens only invariants of rank below
  `r` and allocates none of rank `r` or more;
* **as a floor** (`NoStepIndex/Model/Tower/Floor.lean`): `floor r (pwpAt b J X E e Φ)` fits at `r`
  by construction, at any level `b`, against any interface, at any mask, hypothesis and
  postcondition. The stored code runs at the ambient level `b`.

The first is a case of the second (`storedAt_floor`; for the judgment at the level `r`,
`pwpAt_floor`, `NoStepIndex/ProgramLogic/Level/Level.lean`): a judgment over the cut at
`r` is a stored judgment at every larger world. The converse fails: a stored judgment at a level
above `r` may open and allocate invariants of rank `r` or more.

**What a floor cannot hold.** The truncation below `r` erases the registry cells of rank `r`, so
the floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`
(`floor_of_entails_exists_tag`, `NoStepIndex/Model/InvTower/Cut.lean`). The handle of an invariant
whose body has the rank `r` is such a proposition: its floor at `r` is `False` (`floor_invP`), so
it does not fit at `r` (`not_fits_invP`), since what fits at `r` is its own floor
(`Fits.iff_floor_eq`); both are in `NoStepIndex/Model/InvTower/Invariants.lean`, since they mention
no program. This is the restriction that keeps storage well founded: the proof of a proposition
stored at `r` cannot assume the handle of the invariant that stores it. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

/-! ## In the tower: a stored judgment over a cut fits -/

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [LabelGS I B GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]

variable {J J' : Iface (IProp I B GF) (IName I) Expr Val} {r b : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B GF}

/-- The stored judgment over the cut at `r`, at the decoder of the development. -/
abbrev storedAt (r : I) (J : Iface (IProp I B GF) (IName I) Expr Val) :
    NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF :=
  stored (cut r) (dec LabelGS.interp) J

/-- The stored judgment over the cut at `r` is the judgment at the level `r`. -/
theorem storedAt_eq_pwpAt [J.Composable (State := State) (Obs := Obs)] :
    storedAt r J (E, e, Φ) = pwpAt r J ⊥ E e Φ :=
  stored_eq_pwp

/-- **A stored judgment over a cut fits.** Against an interface that preserves fitting at `r`,
with program parameters that fit at `r`, the stored judgment over the cut at `r` fits at `r` on
the configurations whose mask is inside the cut and whose postcondition fits: it is the judgment
at the level `r` (`storedAt_eq_pwpAt`), and the judgment fits (`fits_pwp_iface`). -/
theorem fits_storedAt [J.FitsAt (State := State) (Obs := Obs) r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v)) :
    Fits r (storedAt r J (E, e, Φ)) :=
  storedAt_eq_pwpAt (J := J) ▸ fits_pwp_iface hσ hfork hE hΦ

/-- **A judgment over a cut is a stored judgment at every larger world.** Under the conditions of
`fits_storedAt` (the judgment fits at `r`) and of `pwpAt_mono` (it moves to a higher level, a
larger interface and a larger mask), the stored judgment over the cut at `r` is the floor at `r`
of the judgment at every level `b ≥ r`, against every interface `J' ≥ J`, at every mask
`E' ⊇ E`. -/
theorem storedAt_floor [J.FitsAt (State := State) (Obs := Obs) r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B GF) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v))
    (hrb : r ≤ b) (hJ : J ≤ J') (hEE' : NSet.Subset E E') :
    storedAt r J (E, e, Φ) ⊢ floor r (pwpAt b J' ⊥ E' e Φ) :=
  floor_intro (fits_storedAt hσ hfork hE hΦ) (stored_pwp.trans (pwpAt_mono hrb hJ hEE'))

end NoStepIndex

end

end
