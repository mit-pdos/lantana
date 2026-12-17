module

public import NoStepIndex.Examples.Model.Formula.UpdateWorld

/-! # The limit of the stored updates

Two tests of `Model/Formula/Update.lean` at every theory where the stored updates are installed,
then at the world of `Examples/Model/Formula/UpdateWorld.lean`; no program.

A stored update is eliminated at what is known, not at every generated knowledge: the knowledge
where every claim is `True` is generated, and there the stored update of `False` at the full mask
would be a masked update to `False` from nothing, which `fupd_soundness` refutes
(`not_storedUpdate_elim_generated`).

The masks of a stored update are read in order, and a test fails if one is swapped or dropped. Of
two masks read as `E' ⊆ E`, the stored update `up E' E` of `True` goes from `E'` to `E`, and
`down E' E` goes from `E` to `E'` with a postcondition that asks `up E' E`. The enabled tokens of
`E ∖ E'` give the known `up E' E`, which joins them to the mask (`ownE_known_up`); `emp` gives the
known `down E' E`, which splits them off the mask and gives the known `up E' E` in their place
(`known_down`); at what is known the two run in turn, from `E` to `E'` and back to `E`
(`known_down_run`), by the two laws of the tokens of a difference of masks (`fupd_ownE_diff`,
`ownE_diff_fupd`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.UpdateLimit
open Iris Iris.BI Iris.ProofMode ORA

universe u v

section Theory
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {M : Type (max u v)} {L : Level S A B GF r}

/-! ## Elimination at a generated knowledge -/

/-- The code of `False`. -/
abbrev falseCode : Code L := Code.native iprop(False) (fits_false r)

/-- Elimination at every generated knowledge does not hold: at the generated knowledge where every
claim is `True`, the stored update of `False` from a mask read as the domain to itself would give a
masked update to `False` from `True`, which `fupd_soundness` refutes. This holds in every
theory, whatever its validity of the stored updates. -/
theorem not_storedUpdate_elim_generated (T : Theory L) (masks : MaskMap r M)
    [FragmentIn (updates M) A] {E : M} (hE : masks.read E = L.domain) :
    ¬ ∀ G, T.Generated G → (Code.storedUpdate E E (falseCode (L := L))).pred G ⊢
      fupd L.domain (L.dec G) (masks.read E) (masks.read E) ((falseCode (L := L)).pred G) :=
  fun h => by
  have h' := h _ T.generated_true
  rw [hE] at h'
  exact fupd_soundness (b := unit) unit_valid (true_intro.trans h')

/-! ## Unequal masks -/

variable [FragmentIn (updates M) A]

/-- The stored update from `E'` to `E` of `True`. -/
def up (E' E : M) : Code L :=
  Code.storedUpdate E' E (Code.native iprop(True) (fits_true r))

/-- The stored update from `E` to `E'` whose postcondition asks `up E' E`. -/
def down (E' E : M) : Code L := Code.storedUpdate E E' (up E' E)

variable (T : Theory L) {masks : MaskMap r M} [Updates T masks] {E E' : M}

/-- The enabled tokens of `E ∖ E'` give the known stored update from `E'` to `E`: at every generated
knowledge they join the mask. -/
theorem ownE_known_up (hE : NSet.Subset (masks.read E') (masks.read E)) :
    Registry.ownE (NSet.diff (masks.read E) (masks.read E')) ⊢ (up (L := L) E' E).pred T.known :=
  T.storedUpdate_intro fun _ _ => (ownE_diff_fupd hE).trans (fupd_mono true_intro)

/-- The stored update from `E` to `E'` that gives the known `up E' E` is known: at every generated
knowledge it splits the tokens of `E ∖ E'` off the mask, and they give the known `up E' E`, which
carries into the generated knowledge. -/
theorem known_down (hE : NSet.Subset (masks.read E') (masks.read E)) :
    ⊢ (down (L := L) E' E).pred T.known :=
  T.storedUpdate_intro fun _ hG => (fupd_ownE_diff hE).trans <| fupd_mono <|
    (ownE_known_up T hE).trans (hG.known_le _)

/-- At what is known, `down E' E` and the `up E' E` that it gives run in turn, from `E` to `E'` and
back to `E`. -/
theorem known_down_run (hE : NSet.Subset (masks.read E') (masks.read E)) :
    ⊢ fupd L.domain (L.dec T.known) (masks.read E) (masks.read E) iprop(True) :=
  (known_down T hE).trans <| (T.storedUpdate_elim E E' _).trans <|
    fupd_elim (T.storedUpdate_elim E' E _)

end Theory

/-! ## At the world of the stored updates alone -/

section Alone
open UpdateWorld
variable {L : Level nodes asks Ghost.OneShot UpdateWorld.GF 0}

example :
    ¬ ∀ G, (theory L).Generated G → (Code.storedUpdate full full (falseCode (L := L))).pred G ⊢
      fupd L.domain (L.dec G) (masks.read full) (masks.read full) ((falseCode (L := L)).pred G) :=
  not_storedUpdate_elim_generated (theory L) masks rfl

/-- The masks of the rank `0` without the names of `N`. -/
abbrev outside (N : Name → Prop) : Mask :=
  ⟨NSet.diff (below (Rank.succ 0)) (nspace 0 N), NSet.diff_subset _ _⟩

example (N : Name → Prop) :
    Registry.ownE (NSet.diff (masks.read full) (masks.read (outside N))) ⊢
      (up (L := L) (outside N) full).pred (theory L).known :=
  ownE_known_up (theory L) (NSet.diff_subset _ _)

example (N : Name → Prop) :
    ⊢ fupd L.domain (L.dec (theory L).known) (masks.read full) (masks.read full) iprop(True) :=
  known_down_run (E' := outside N) (theory L) (NSet.diff_subset _ _)

end Alone

end Formula.UpdateLimit
end NoStepIndex

end
