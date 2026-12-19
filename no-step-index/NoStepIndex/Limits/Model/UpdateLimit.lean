module

public import NoStepIndex.Tests.Model.Formula.UpdateWorld

/-! # The limit of the stored updates

A stored update is eliminated at what is known, not at every generated knowledge: at the generated
knowledge where every claim is `True`, the stored update of `False` at the full mask would be a
masked update to `False` from nothing, which `fupd_soundness` refutes
(`not_storedUpdate_elim_generated`). The masks of a stored update are read in order: one that splits
off the tokens of `E \ E'` and the one it gives, which joins them back, run in turn at what is
known (`known_down_run`). -/

@[expose] public section

namespace NoStepIndex
namespace Limits.Model.UpdateLimit
open NoStepIndex.Formula
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Ordinals (Ordinal)

section Theory
variable {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form S A)] {r : Ordinal.{0}} {L : Level S A B GF r}

/-! ## Elimination at a generated knowledge -/

/-- The code of `False`. -/
abbrev falseCode : Code L := Code.native iprop(False) (fits_false r)

theorem not_storedUpdate_elim_generated (T : Theory L) [FragmentIn updates A] :
    ¬ ∀ G, T.Generated G → (Code.storedUpdate ⊤ ⊤ (falseCode (L := L))).pred G ⊢
      L.fupdAt G ⊤ ⊤ ((falseCode (L := L)).pred G) :=
  fun h => fupd_soundness unit_valid (true_intro.trans (h _ T.generated_true))

/-! ## Unequal masks -/

variable [FragmentIn updates A]

/-- The stored update from `E'` to `E` of `True`. -/
def up (E' E : NSet Name) : Code L :=
  Code.storedUpdate E' E (Code.native iprop(True) (fits_true r))

/-- The stored update from `E` to `E'` whose postcondition asks `up E' E`. -/
def down (E' E : NSet Name) : Code L := Code.storedUpdate E E' (up E' E)

variable (T : Theory L) [Updates T] {E E' : NSet Name}

theorem ownE_known_up (hE : E' ⊆ E) :
    ownE (E \ E') ⊢ (up (L := L) E' E).pred T.known :=
  T.storedUpdate_intro fun _ _ => (ownE_diff_fupd hE).trans (fupd_mono true_intro)

theorem known_down (hE : E' ⊆ E) :
    ⊢ (down (L := L) E' E).pred T.known :=
  T.storedUpdate_intro fun _ hG => (fupd_ownE_diff hE).trans <| fupd_mono <|
    (ownE_known_up T hE).trans (hG.known_le _)

theorem known_down_run (hE : E' ⊆ E) :
    ⊢ L.fupdAt T.known E E iprop(True) :=
  (known_down T hE).trans <| (T.storedUpdate_elim E E' _).trans <|
    fupd_elim (T.storedUpdate_elim E' E _)

end Theory

/-! ## At the world of the stored updates alone -/

section Alone
open Tests.Model.Formula.UpdateWorld
variable {L : Level nodes asks Tests.Model.Ghost.OneShot GF (0 : Ordinal.{0})}

example :
    ¬ ∀ G, (theory L).Generated G →
      (Code.storedUpdate ⊤ ⊤ (falseCode (L := L))).pred G ⊢
        L.fupdAt G ⊤ ⊤ ((falseCode (L := L)).pred G) :=
  not_storedUpdate_elim_generated (theory L)

/-- The full mask without the names of `N`. -/
abbrev outside (N : NSet Name) : NSet Name := ⊤ \ N

example (N : NSet Name) :
    ownE (⊤ \ outside N) ⊢
      (up (L := L) (outside N) ⊤).pred (theory L).known :=
  ownE_known_up (theory L) diff_subset_left

example (N : NSet Name) :
    ⊢ L.fupdAt (theory L).known ⊤ ⊤ iprop(True) :=
  known_down_run (E' := outside N) (theory L) diff_subset_left

end Alone

end Limits.Model.UpdateLimit
end NoStepIndex

end
