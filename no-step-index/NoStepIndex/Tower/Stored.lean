import NoStepIndex.Tower.Floor
import NoStepIndex.Tower.Level

/-! # Stored judgments and judgments over a cut

Two ways to give a weakest precondition a rank `r`, so that it can be kept in an invariant of rank
`r`:

* **over the cut** at `r` (`Tower/Level.lean`): the judgment `pwpAt r J ⊥ E e Φ` fits at `r`
  (`fits_pwpAt`) when the interface preserves fitting at `r` (`Iface.FitsAt`), the state
  interpretation, the fork postcondition and the postcondition fit at `r` and the mask is inside
  the cut at `r`. The stored code then runs below `r`: it opens only invariants of rank below `r`
  and allocates none of rank `r` or more;
* **as a floor** (`Tower/Floor.lean`): `floor r (pwpAt b J X E e Φ)` fits at `r` by construction,
  at any level `b`, against any interface, at any mask, hypothesis and postcondition. The stored
  code runs at the ambient level `b`.

The first is a case of the second (`pwpAt_floor`): a judgment over the cut at `r` is a stored
judgment at every larger world. The converse fails: a stored judgment at a level above `r` may
open and allocate invariants of rank `r` or more.

**What a floor cannot hold.** The truncation below `r` erases the registry cells of rank `r`, so
the floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`
(`floor_of_entails_exists_tag`). The handle of an invariant whose body has the rank `r` is such a
proposition: its floor at `r` is `False` (`floor_invP`) and it does not fit at `r`
(`not_fits_invP`). This is the restriction that keeps storage well founded: the proof of a
proposition stored at `r` cannot assume the handle of the invariant that stores it. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u

section Handles

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}
variable {r : I} {P : IProp I B U} {N : Name → Prop}

/-- **The floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`**: the
truncation below `r` erases the cells of rank `r`. -/
theorem floor_of_entails_exists_tag
    (hP : P ⊢ ∃ (k : IName I) (c : Label I B U), ⌜k.1 = r⌝ ∧ Registry.tag k c) :
    floor r P ⊢ iprop(False) := fun w hw => by
  obtain ⟨-, hP'⟩ := floor_holds_sect.mp hw
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp (hP _ hP')
  obtain ⟨⟨s, x⟩, hc⟩ := Pred.exists_holds.mp hk
  obtain ⟨hkr, ht⟩ := Pred.and_holds.mp hc
  obtain ⟨hkr, -⟩ := Pred.pure_holds.mp hkr
  subst hkr
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact (Cell.not_tag_ord_unit x h).elim

/-- The handle of an invariant whose body has the rank `r` owns a tag of a name of rank `r`. -/
theorem invP_entails_exists_tag [HasRank P r] :
    invP N P ⊢ ∃ (k : IName I) (c : Label I B U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro Hinv
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- **The floor at `r` of the handle of an invariant of rank `r` is `False`.** Storing a handle
as its floor at the rank of its body is possible and useless. -/
theorem floor_invP [HasRank P r] : floor r (invP N P) ⊢ iprop(False) :=
  floor_of_entails_exists_tag invP_entails_exists_tag

/-- **The handle of an invariant of rank `r` does not fit at `r`** (for a nonempty namespace): it
would be its own floor, which is `False`, while it holds at the point world of its tag. -/
theorem not_fits_invP [HasRank P r] (hN : ∃ i, N i) : ¬Fits r (invP N P) := fun hF => by
  obtain ⟨i, hi⟩ := hN
  have h := floor_invP (N := N) (P := P)
  rw [floor_of_fits hF] at h
  exact Pred.false_holds (h _ (invP_holds_cell hi))

end Handles

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} [InvGS I B U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]

variable {J J' : Iface (IProp I B U) (IName I) Expr Val} {r b : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B U}

/-- **A judgment over a cut is a stored judgment at every larger world.** Under the conditions of
`fits_pwpAt` (the judgment fits at `r`) and of `pwpAt_mono` (it moves to a higher level, a larger
interface and a larger mask), a judgment at the level `r` is the floor at `r` of the judgment at
every level `b ≥ r`, against every interface `J' ≥ J`, at every mask `E' ⊇ E`. -/
theorem pwpAt_floor [J.Composable] [J.FitsAt r]
    (hσ : ∀ σ : State, Fits r (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits r (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut r)) (hΦ : ∀ v, Fits r (Φ v))
    (hrb : r ≤ b) (hJ : J ≤ J') (hEE' : NSet.Subset E E') :
    pwpAt r J ⊥ E e Φ ⊢ floor r (pwpAt b J' ⊥ E' e Φ) :=
  floor_intro (fits_pwpAt hσ hfork hE hΦ) (pwpAt_mono hrb hJ hEE')

end NoStepIndex

end
