import NoStepIndex.Core.Tower.Level

/-! # Stored judgments and judgments over a cut

Two ways to give a weakest precondition a rank `r`, so that it can be kept in an invariant of rank
`r`:

* **over the cut** at `r` (`Core/Tower/Level.lean`): the judgment `pwpAt r J ⊥ E e Φ` fits at `r`
  (`fits_pwpAt`) when the interface preserves fitting at `r` (`Iface.FitsAt`), the state
  interpretation, the fork postcondition and the postcondition fit at `r` and the mask is inside
  the cut at `r`. The stored code then runs below `r`: it opens only invariants of rank below `r`
  and allocates none of rank `r` or more;
* **as a floor** (`Core/Tower/Floor.lean`): `floor r (pwpAt b J X E e Φ)` fits at `r` by
  construction, at any level `b`, against any interface, at any mask, hypothesis and postcondition.
  The stored code runs at the ambient level `b`.

The first is a case of the second (`pwpAt_floor`): a judgment over the cut at `r` is a stored
judgment at every larger world. The converse fails: a stored judgment at a level above `r` may
open and allocate invariants of rank `r` or more.

**What a floor cannot hold.** The truncation below `r` erases the registry cells of rank `r`, so
the floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`
(`floor_of_entails_exists_tag`, `NoStepIndex/Core/Tower/Cut.lean`). The handle of an invariant whose
body has the rank `r` is such a proposition: its floor at `r` is `False` (`floor_invP`), so it
does not fit at `r` (`not_fits_invP`), since what fits at `r` is its own floor
(`Fits.iff_floor_eq`); both are in `NoStepIndex/Core/Tower/Invariants.lean`, since they mention no
program. This is the restriction that keeps storage well founded: the proof of a proposition
stored at `r` cannot assume the handle of the invariant that stores it.

This file builds on the judgment at a level (`NoStepIndex/Core/Tower/Level.lean`) and on the floor
(`NoStepIndex/Core/Tower/Floor.lean`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
  [InvGS I B U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]

variable {J J' : Iface (IProp I B U) (IName I) Expr Val} {r b : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B U}

/-- **A judgment over a cut is a stored judgment at every larger world.** Under the conditions of
`fits_pwpAt` (the judgment fits at `r`) and of `pwpAt_mono` (it moves to a higher level, a larger
interface and a larger mask), a judgment at the level `r` is the floor at `r` of the judgment at
every level `b ≥ r`, against every interface `J' ≥ J`, at every mask `E' ⊇ E`. -/
theorem pwpAt_floor [J.FitsAt r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v))
    (hrb : r ≤ b) (hJ : J ≤ J') (hEE' : NSet.Subset E E') :
    pwpAt r J ⊥ E e Φ ⊢ floor r (pwpAt b J' ⊥ E' e Φ) :=
  floor_intro (fits_pwpAt hσ hfork hE hΦ) (pwpAt_mono hrb hJ hEE')

end NoStepIndex

end
