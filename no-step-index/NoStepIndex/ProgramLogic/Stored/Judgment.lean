import NoStepIndex.ProgramLogic.Level.Level
import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
import NoStepIndex.Model.Regimes.BIMonotone

/-! # Stored judgments

A judgment that is kept in the state is a claim of a knowledge
(`NoStepIndex/Model/Knowledge/BIKnowledge.lean`). The claims are the configurations (a mask, an
expression, a postcondition), and a claim is valid at a knowledge `G` when its configuration
takes a step of the program into configurations that are claims of `G`: the validity is the step
of the judgment, `wpStep S d J`. The *stored judgment* is what is known for it,

    stored S d J  :=  known (wpStep S d J).

The step is monotone in the knowledge, so this is the regime in which what is known is exact
(`known_eq_gfp`): the stored judgment is the greatest fixed point of the step (`stored_eq_gfp`),
which is the judgment at the empty hypotheses (`stored_eq_pwp`, `stored_pwp`). So nothing is
proved twice: a stored judgment is used and established as a judgment is, and the statements
below are about `pwp` wherever that reads better.

In terms of knowledge at a cut (`docs/consistent-knowledge.md`, §1.4 and §2.2), the stored
judgment is what is known for the step in the open world (`stored_eq_knownAt`), and the total
judgment, a least fixed point of its step (`twp`,
`NoStepIndex/ProgramLogic/Judgment/Total/Judgment.lean`), is what is known for its step at the
least closed cut (`twp_eq_knownAt`): the two judgments are the two extreme cuts of their steps,
as the two interpretations of a block are (`NoStepIndex/Model/Labels/Block.lean`). The judgments
are defined in the core of the program logic, which does not import the regimes, and these are
theorems about them (the last section).

What the definition gives is the reason a judgment can be stored. A knowledge inherits every
property that the validity and meets preserve (induction on the generation, `generated_mem`).
In the tower such a property is to fit at a rank: the step over the cut at `r` preserves fitting
at `r`, on the configurations whose mask is inside the cut and whose postcondition fits, so the
stored judgment over the cut at `r` fits at `r` (`fits_storedAt`), and an invariant of rank `r`
holds it. No rank is assigned to the judgment by hand. The same induction, for a validity of
mixed variance, is how a claim of a knowledge that mentions itself is stored
(`NoStepIndex/ProgramLogic/Knowledge/ClaimsTower.lean`); a stored judgment is the case in which the
decoder and the postconditions do not depend on the knowledge.

Two ways to keep a judgment at a rank `r` follow:

* **over the cut** at `r`: `storedAt r J (E, e, Φ)`, the judgment `pwpAt r J ⊥ E e Φ`
  (`storedAt_eq_pwpAt`). The stored code runs below `r`: it opens only invariants of rank below
  `r` and allocates none of rank `r` or more;
* **as a floor** (`NoStepIndex/Model/Tower/Floor.lean`): `floor r (pwpAt b J X E e Φ)` fits at `r`
  by construction, at any level `b`, against any interface, at any mask, hypothesis and
  postcondition. The stored code runs at the ambient level `b`.

The first is a case of the second (`storedAt_floor`, `pwpAt_floor`): a judgment over the cut at
`r` is a stored judgment at every larger world. The converse fails: a stored judgment at a level
above `r` may open and allocate invariants of rank `r` or more.

**What a floor cannot hold.** The truncation below `r` erases the registry cells of rank `r`, so
the floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`
(`floor_of_entails_exists_tag`, `NoStepIndex/Model/Tower/Cut.lean`). The handle of an invariant
whose body has the rank `r` is such a proposition: its floor at `r` is `False` (`floor_invP`), so
it does not fit at `r` (`not_fits_invP`), since what fits at `r` is its own floor
(`Fits.iff_floor_eq`); both are in `NoStepIndex/Model/Tower/Invariants.lean`, since they mention no
program. This is the restriction that keeps storage well founded: the proof of a proposition
stored at `r` cannot assume the handle of the invariant that stores it. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

/-! ## The stored judgment is what is known for the step -/

section program

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _} [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}
  {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- **The stored judgment**: what is known for the step of the program. A claim is a
configuration; it is valid at a knowledge when it takes a step into claims of that knowledge. -/
def stored (S : NSet Nm) (d : K → PROP) (J : Iface PROP Nm Expr Val) :
    NSet Nm × Expr × (Val → PROP) → PROP :=
  known (wpStep S d J)

/-- The step is monotone, so what is known for it is exact: the greatest fixed point. -/
theorem stored_eq_gfp : stored (Expr := Expr) S d J = gfp (wpStep S d J) :=
  known_eq_gfp wpStep_mono

/-- A stored judgment is one step into stored judgments. -/
theorem stored_unfold (a : NSet Nm × Expr × (Val → PROP)) :
    stored S d J a ⊣⊢ wpStep S d J (stored S d J) a := by
  rw [stored_eq_gfp]
  exact gfp_unfold wpStep_mono a

/-- **Coinduction.** A family of configurations that steps into itself is stored. -/
theorem stored_coind {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, X a ⊢ wpStep S d J X a) (a : NSet Nm × Expr × (Val → PROP)) :
    X a ⊢ stored S d J a := by
  rw [stored_eq_gfp]
  exact gfp_coind h a

/-- **The stored judgment is the judgment.** Against a composable interface, it is the weakest
precondition at the empty hypotheses. -/
theorem stored_eq_pwp [BIAffine PROP] [J.Composable (State := State) (Obs := Obs)] :
    stored S d J (E, e, Φ) = pwp S d J ⊥ E e Φ :=
  congrFun (stored_eq_gfp.trans pwp_eq_gfp.symm) (E, e, Φ)

/-- A stored judgment is run as a judgment, against any interface. -/
theorem stored_pwp : stored S d J (E, e, Φ) ⊢ pwp S d J ⊥ E e Φ := by
  rw [stored_eq_gfp, gfp_eq_lattice_gfp]
  exact Lattice.pi_le_iff_entails.1 (Lattice.gfp_le_gpaco wpStep_monotone) (E, e, Φ)

end program

/-! ## In the tower: a stored judgment over a cut fits -/

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
  [InvGS I B U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]

variable {J J' : Iface (IProp I B U) (IName I) Expr Val} {r b : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B U}

/-- The stored judgment over the cut at `r`, at the decoder of the development. -/
abbrev storedAt (r : I) (J : Iface (IProp I B U) (IName I) Expr Val) :
    NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U :=
  stored (cut r) (dec InvGS.interp) J

/-- The stored judgment over the cut at `r` is the judgment at the level `r`. -/
theorem storedAt_eq_pwpAt [J.Composable (State := State) (Obs := Obs)] :
    storedAt r J (E, e, Φ) = pwpAt r J ⊥ E e Φ :=
  stored_eq_pwp

/-- **A stored judgment over a cut fits.** Against an interface that preserves fitting at `r`,
with program parameters that fit at `r`, the stored judgment over the cut at `r` fits at `r` on
the configurations whose mask is inside the cut and whose postcondition fits: the step preserves
fitting there, meets do, and a knowledge has every property that the validity and meets preserve
(`generated_mem`). -/
theorem fits_storedAt [J.FitsAt (State := State) (Obs := Obs) r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v)) :
    Fits r (storedAt r J (E, e, Φ)) :=
  generated_mem
    (S := fun G => ∀ a : NSet (IName I) × Expr × (Val → IProp I B U),
      (NSet.Subset a.1 (cut r) ∧ ∀ v, Fits r (a.2.2 v)) → Fits r (G a))
    (fun _ h a ha => fits_sInf_apply h a ha)
    (fun G hG => fits_wpStep fits_wsat (NSet.Subset.refl _) hσ hfork
      (Iface.FitsAt.fits State Obs) G hG)
    generated_known (E, e, Φ) ⟨hE, hΦ⟩

/-- **A judgment over a cut is a stored judgment at every larger world.** Under the conditions of
`fits_storedAt` (the judgment fits at `r`) and of `pwpAt_mono` (it moves to a higher level, a
larger interface and a larger mask), the stored judgment over the cut at `r` is the floor at `r`
of the judgment at every level `b ≥ r`, against every interface `J' ≥ J`, at every mask
`E' ⊇ E`. -/
theorem storedAt_floor [J.FitsAt (State := State) (Obs := Obs) r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v))
    (hrb : r ≤ b) (hJ : J ≤ J') (hEE' : NSet.Subset E E') :
    storedAt r J (E, e, Φ) ⊢ floor r (pwpAt b J' ⊥ E' e Φ) :=
  floor_intro (fits_storedAt hσ hfork hE hΦ) (stored_pwp.trans (pwpAt_mono hrb hJ hEE'))

/-- `storedAt_floor` for the judgment at the level `r`. -/
theorem pwpAt_floor [J.FitsAt (State := State) (Obs := Obs) r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v))
    (hrb : r ≤ b) (hJ : J ≤ J') (hEE' : NSet.Subset E E') :
    pwpAt r J ⊥ E e Φ ⊢ floor r (pwpAt b J' ⊥ E' e Φ) :=
  storedAt_eq_pwpAt (J := J) ▸ storedAt_floor hσ hfork hE hΦ hrb hJ hEE'

end NoStepIndex

end

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _} [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Expr Val}

/-! ## The two judgments as knowledge at a cut -/

/-- The stored judgment is what is known for the step in the open world. -/
theorem stored_eq_knownAt : stored (Expr := Expr) S d J = knownAt ⊤ (wpStep S d J) :=
  knownAt_top.symm

/-- The total judgment is what is known for the step at the least closed cut. -/
theorem twp_eq_knownAt :
    (fun a : NSet Nm × Expr × (Val → PROP) => twp S d a.1 a.2.1 a.2.2) =
      knownAt (lfp (wpPre (Expr := Expr) S d)) (wpPre S d) :=
  (knownAt_lfp wpPre_mono).symm

end NoStepIndex
