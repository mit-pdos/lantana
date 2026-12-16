import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Formula.Code

/-! # Stored masked updates: a library of claims

A library of claims over the formula layer; it reaches no language. A stored update is the claim
of a masked update between two mask codes, with a postcondition: the fragment `updates M`, whose
operation is the pair of codes (`UpdateMasks`) and whose one child is the postcondition. Its
judgment (`updatesJudgment L masks`) reads the codes by the mask map `masks`: a stored update is
valid at a knowledge `G` when the masked update at the decoder at `G` gives the reading of the
postcondition at `G`. The judgment does not use its injection, and every installation of it is
supported (`updatesJudgment_supported`). Where it is installed (`Updates T masks`), the code of a
stored update (`Encoded.storedUpdate E₁ E₂ P`) means the knowledge at its claim
(`Claim.storedUpdate`); the code is known when the masked update holds at every global knowledge
(`Theory.storedUpdate_intro`), and a known one runs at what is known, by consistency
(`Theory.storedUpdate_elim`). A known key gives the known stored update of its code at equal masks
(`Theory.storedUpdate_of_known`). At a global knowledge the claim does not give the masked update
(`Examples/Model/Formula/UpdateBoundary.lean`). See `docs/two-foundations.md` §5.

## Main statements

`Theory.valid_storedUpdate`, `Theory.storedUpdate_intro`, `Theory.storedUpdate_elim`,
`Theory.storedUpdate_of_known`, `updatesJudgment_supported` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

/-! ## The fragment -/

/-- The masks of a stored update: the code of the mask it starts from and the code of the mask it
ends at. -/
structure UpdateMasks (M : Type x) : Type x where
  /-- The code of the initial mask. -/
  initial : M
  /-- The code of the final mask. -/
  final : M

/-- The fragment of the stored updates over the mask codes `M`: an operation is the pair of mask
codes, with one child, the postcondition. -/
abbrev updates (M : Type x) : Fragment.{x} := ⟨UpdateMasks M, fun _ _ => PUnit⟩

/-- The claim of the stored update from the mask code `E₁` to `E₂` of the postcondition `p`. -/
def Claim.storedUpdate {S A : Signature.{x}} {X M : Type x} [FragmentIn (updates M) A]
    (E₁ E₂ : M) (p : Form S A X) : Claim S A X :=
  Claim.inject (F := updates M) ⟨⟨E₁, E₂⟩, fun _ => p⟩

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {M : Type (max u v)}

open Formula.Notation

/-! ## The code -/

namespace Encoded
variable {L : Level S A B GF r} [FragmentIn (updates M) A]

/-- The code of the stored update from the mask code `E₁` to `E₂` of the postcondition `P`: the
ask of its claim. -/
def storedUpdate (E₁ E₂ : M) (P : Encoded L) : Encoded L :=
  ask (F := updates M) ⟨E₁, E₂⟩ fun _ => P

/-- The reading of a stored update: the knowledge at its claim. -/
@[simp] theorem storedUpdate_pred (E₁ E₂ : M) (P : Encoded L) (G : Know) :
    (storedUpdate E₁ E₂ P).pred G = G (Claim.storedUpdate E₁ E₂ P.form) :=
  rfl

end Encoded

/-! ## The judgment -/

variable [InvIn GF (Form S A)]

/-- The judgment of the stored updates at the level `L`, with the mask codes read by `masks`: a
stored update is valid at the knowledge `G` when the masked update at the decoder at `G`, from the
mask of its initial code to the mask of its final code, gives the reading of its postcondition at
`G`. The injection is not used. -/
def updatesJudgment (L : Level S A B GF r) (masks : MaskMap r M) : Judgment L (updates M) where
  valid _ G a := fupd L.domain (L.dec G) (masks.read a.op.initial) (masks.read a.op.final)
    (L.eval G (a.kids ⟨⟩))

/-- The judgment of the stored updates preserves fitting at `Rank.succ r`, with every injection:
the masked update of a reading that fits, between two masks below `Rank.succ r`, at a stratified
decoder. -/
theorem updatesJudgment_supported (L : Level S A B GF r) (masks : MaskMap r M)
    (ι : Local (updates M) → Key) : (updatesJudgment L masks).Supported ι := fun _ hG _ =>
  haveI := L.stratified hG
  fits_fupd (masks.subset _) (masks.subset _) (L.fits_eval hG _)

/-- The stored updates are installed in the theory `T`, with the mask codes read by `masks`:
`updates M` is in the claim signature, with `updatesJudgment`. -/
class Updates {L : Level S A B GF r} (T : Theory L) (masks : MaskMap r M)
    extends FragmentIn (updates M) A where
  /-- The judgment of the stored updates is installed in the theory. -/
  installed : JudgmentIn T (updatesJudgment L masks)

attribute [instance] Updates.installed

/-! ## The rules -/

section Rules
variable {L : Level S A B GF r} (T : Theory L) (masks : MaskMap r M) [Updates T masks]

/-- The dispatch law at the claim of a stored update: the masked update at the decoder at `G`
between the masks of its codes, of the reading of its postcondition at `G`. -/
theorem Theory.valid_storedUpdate (G : Know) (E₁ E₂ : M) (p : Fm) :
    T.valid G (Claim.storedUpdate E₁ E₂ p) =
      fupd L.domain (L.dec G) (masks.read E₁) (masks.read E₂) (L.eval G p) :=
  T.valid_inject (updatesJudgment L masks) G _

/-- Introduction: a stored update is known when the masked update of its postcondition holds at
every global knowledge. -/
theorem Theory.storedUpdate_intro {R : IProp I B GF} {E₁ E₂ : M} {P : Encoded L}
    (h : ∀ G, T.Global G →
      R ⊢ fupd L.domain (L.dec G) (masks.read E₁) (masks.read E₂) (P.pred G)) :
    R ⊢ (Encoded.storedUpdate E₁ E₂ P).pred T.known := by
  rw [Encoded.storedUpdate_pred]
  refine T.known_intro fun G hG => ?_
  rw [T.valid_storedUpdate masks, P.read]
  exact h G hG

/-- Introduction with the recursive hypothesis: the stored update at the global knowledge may be
assumed. -/
theorem Theory.storedUpdate_fix {R : IProp I B GF} {E₁ E₂ : M} {P : Encoded L}
    (h : ∀ G, T.Global G → (R ⊢ (Encoded.storedUpdate E₁ E₂ P).pred G) →
      R ⊢ fupd L.domain (L.dec G) (masks.read E₁) (masks.read E₂) (P.pred G)) :
    R ⊢ (Encoded.storedUpdate E₁ E₂ P).pred T.known := by
  rw [Encoded.storedUpdate_pred]
  refine T.known_fix fun G hG hR => ?_
  rw [T.valid_storedUpdate masks, P.read]
  exact h G hG hR

/-- Elimination: a known stored update runs at what is known, from its initial mask to its final
mask, with the meaning of its postcondition at what is known. -/
theorem Theory.storedUpdate_elim (E₁ E₂ : M) (P : Encoded L) :
    (Encoded.storedUpdate E₁ E₂ P).pred T.known ⊢
      fupd L.domain (L.dec T.known) (masks.read E₁) (masks.read E₂) (P.pred T.known) := by
  rw [Encoded.storedUpdate_pred, ← P.read, ← T.valid_storedUpdate masks]
  exact T.known_consistent _

/-- A known key gives the known stored update of its code at equal masks. -/
theorem Theory.storedUpdate_of_known (E : M) (k : Key) :
    T.known k ⊢ (Encoded.storedUpdate E E (Encoded.askKey (L := L) k)).pred T.known :=
  T.storedUpdate_intro masks fun _ hG => (hG.known_le k).trans fupd_intro

end Rules

/-- A known stored update runs at every global knowledge, as consequence proofs use it. -/
theorem Theory.Global.storedUpdate_le_valid {L : Level S A B GF r} {T : Theory L}
    (masks : MaskMap r M) [Updates T masks] {G : Know} (hG : T.Global G) (E₁ E₂ : M)
    (P : Encoded L) :
    (Encoded.storedUpdate E₁ E₂ P).pred T.known ⊢
      fupd L.domain (L.dec G) (masks.read E₁) (masks.read E₂) (P.pred G) := by
  rw [Encoded.storedUpdate_pred, ← P.read, ← T.valid_storedUpdate masks]
  exact hG.known_le_valid _

end Formula
end NoStepIndex

end
