import NoStepIndex.Examples.Model.Formula.UpdateAssembly

/-! # The boundary of the stored updates

Two tests of `Model/Formula/Update.lean` at every theory where the stored updates are installed,
then at the assembly of `Examples/Model/Formula/UpdateAssembly.lean`; no program.

A stored update is eliminated at what is known, not at every global knowledge: the knowledge
where every claim is `True` is global, and there the stored update of `False` at the full mask
would be a masked update to `False` from nothing, which `fupd_soundness` refutes
(`not_storedUpdate_elim_global`).

The masks of a stored update are read in order, and a test fails if one is swapped or dropped. Of
two masks read as `F ⊆ E`, the stored update `up F E` of `True` goes from `F` to `E`, and
`down F E` goes from `E` to `F` with a postcondition that asks `up F E`. The enabled tokens of
`E ∖ F` give the known `up F E`, which joins them to the mask (`ownE_known_up`); `emp` gives the
known `down F E`, which splits them off the mask and gives the known `up F E` in their place
(`known_down`); at what is known the two run in turn, from `E` to `F` and back to `E`
(`known_down_run`). The two laws of the tokens of a mask that the tests use are proved here from
the definition of the masked update (`ownE_fupd_join`, `fupd_split`). -/

noncomputable section

namespace NoStepIndex
namespace Formula.UpdateBoundary
open Iris Iris.BI Iris.ProofMode ORA

universe u v

/-! ## The tokens of a mask -/

section Tokens
variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP} {E F : NSet Nm}

/-- The enabled tokens of `E ∖ F` take the mask from `F` to `E`. -/
theorem ownE_fupd_join (h : NSet.Subset F E) :
    Registry.ownE (NSet.diff E F) ⊢ fupd S d F E emp := by
  unfold fupd
  iintro HD ⟨Hw, HF⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HD HF]
  · iapply (ownE_diff_sep h).2
    isplitl [HD]
    · iexact HD
    · iexact HF
  · iempintro

/-- The mask goes from `E` to `F`, with the enabled tokens of `E ∖ F`. -/
theorem fupd_split (h : NSet.Subset F E) : ⊢ fupd S d E F (Registry.ownE (NSet.diff E F)) := by
  unfold fupd
  iintro ⟨Hw, HE⟩
  icases (ownE_diff_sep h).1 $$ HE with ⟨HD, HF⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HF]
  · iexact HF
  · iexact HD

end Tokens

section Theory
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {M : Type (max u v)} {L : Level S A B GF r}

/-! ## Elimination at a global knowledge -/

/-- The code of `False`. -/
abbrev falseCode : Encoded L := Encoded.native iprop(False) (fits_false r)

/-- Elimination at every global knowledge does not hold: at the global knowledge where every claim
is `True`, the stored update of `False` from a mask read as the domain to itself would give a
masked update to `False` from `True`, which `fupd_soundness` refutes. -/
theorem not_storedUpdate_elim_global (T : Theory L) (masks : MaskMap r M) [Updates T masks]
    {E : M} (hE : masks.read E = L.domain) :
    ¬ ∀ G, T.Global G → (Encoded.storedUpdate E E (falseCode (L := L))).pred G ⊢
      fupd L.domain (L.dec G) (masks.read E) (masks.read E) ((falseCode (L := L)).pred G) :=
  fun h => by
  have h' := h _ T.global_true
  rw [Encoded.storedUpdate_pred, hE] at h'
  exact fupd_soundness (b := unit) unit_valid (true_intro.trans h')

/-! ## Unequal masks -/

section Codes
variable [FragmentIn (updates M) A]

/-- The stored update from `F` to `E` of `True`. -/
def up (F E : M) : Encoded L :=
  Encoded.storedUpdate F E (Encoded.native iprop(True) (fits_true r))

/-- The stored update from `E` to `F` whose postcondition asks `up F E`. -/
def down (F E : M) : Encoded L := Encoded.storedUpdate E F (up F E)

end Codes

variable (T : Theory L) (masks : MaskMap r M) [Updates T masks] {E F : M}

/-- The enabled tokens of `E ∖ F` give the known stored update from `F` to `E`: at every global
knowledge they join the mask. -/
theorem ownE_known_up (hFE : NSet.Subset (masks.read F) (masks.read E)) :
    Registry.ownE (NSet.diff (masks.read E) (masks.read F)) ⊢ (up (L := L) F E).pred T.known :=
  T.storedUpdate_intro masks fun _ _ => (ownE_fupd_join hFE).trans (fupd_mono true_intro)

/-- The stored update from `E` to `F` that gives the known `up F E` is known: at every global
knowledge it splits the tokens of `E ∖ F` off the mask, and they give the known `up F E`, which
carries into the global knowledge. -/
theorem known_down (hFE : NSet.Subset (masks.read F) (masks.read E)) :
    ⊢ (down (L := L) F E).pred T.known :=
  T.storedUpdate_intro masks fun _ hG => (fupd_split hFE).trans <| fupd_mono <|
    (ownE_known_up T masks hFE).trans (hG.known_le _)

/-- At what is known, `down F E` and the `up F E` that it gives run in turn, from `E` to `F` and
back to `E`. -/
theorem known_down_run (hFE : NSet.Subset (masks.read F) (masks.read E)) :
    ⊢ fupd L.domain (L.dec T.known) (masks.read E) (masks.read E) iprop(True) :=
  (known_down T masks hFE).trans <| (T.storedUpdate_elim masks E F _).trans <|
    fupd_elim (T.storedUpdate_elim masks F E _)

end Theory

/-! ## At the assembly of stored updates alone -/

section Assembly
open UpdateAssembly
variable {L : Level nodes asks Ghost.OneShot UpdateAssembly.GF 0}

example :
    ¬ ∀ G, (theory L).Global G → (Encoded.storedUpdate full full (falseCode (L := L))).pred G ⊢
      fupd L.domain (L.dec G) (masks.read full) (masks.read full) ((falseCode (L := L)).pred G) :=
  not_storedUpdate_elim_global (theory L) masks rfl

/-- The masks of the rank `0` without the names of `N`. -/
abbrev outside (N : Name → Prop) : Mask :=
  ⟨NSet.diff (below (Rank.succ 0)) (nspace 0 N), NSet.diff_subset _ _⟩

example (N : Name → Prop) :
    Registry.ownE (NSet.diff (masks.read full) (masks.read (outside N))) ⊢
      (up (L := L) (outside N) full).pred (theory L).known :=
  ownE_known_up (theory L) masks (NSet.diff_subset _ _)

example (N : Name → Prop) :
    ⊢ fupd L.domain (L.dec (theory L).known) (masks.read full) (masks.read full) iprop(True) :=
  known_down_run (F := outside N) (theory L) masks (NSet.diff_subset _ _)

end Assembly

end Formula.UpdateBoundary
end NoStepIndex

end
