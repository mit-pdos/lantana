module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Tactics

/-! # Saved propositions, stored updates and stored handles, at every signature

A saved proposition of a signature holds the reading of a code at a knowledge: of a proposition
(`saved_pointsTo`), or of what is known about a program (`saved_runs`); two saved propositions
under one name agree (`savedProp_agree`, the model's rule, at the signature's words).

A stored update is a claim of the theory (`Code.storedUpdateClaim`): known when the masked update
of the reading of its code holds at every generated knowledge (`Sig.storedUpdate_intro`), and run
at what is known with that reading (`Sig.storedUpdate_elim`). The stored update of `storedInv l`
allocates the invariant of a cell (`storedInv_known`), and runs in a proof at what is known
(`storedInv_run`, `load_wp`).

A handle, whose rank is above the signature's, is stored in an invariant through its code
(`stored_handle`).

## Main statements
`saved_runs`, `storedInv_known`, `storedInv_run`, `stored_handle` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.Saved
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula

variable {S : Sig}

/-! ## Saved propositions -/

/-- A saved proposition of a proposition. -/
theorem saved_pointsTo (l : Loc) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard (l ↦ hl_val(#0)) :=
  (Sig.savedProp_alloc (S := S) ↑(l ↦ hl_val(#0) : S.iProp) .discard DFrac.valid_discard :)

/-- The claim that `f #()` runs from the full mask. -/
abbrev runs (f : Val) : S.Claim :=
  Claim.inject (Code.callClaim (L := S.level) ⊤ hl(v(&f) #()) fun _ : Val => Code.pure True)

/-- A saved proposition of what is known about a program. -/
theorem saved_runs (f : Val) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard (S.known (runs f)) :=
  (Sig.savedProp_alloc (S := S) (Code.ofClaim (runs f)) .discard DFrac.valid_discard :)

/-- Two saved propositions under one name agree. -/
example (γ : GName) (dq₁ dq₂ : DFrac) (P Q : S.iProp) :
    S.savedProp S.known γ dq₁ P ∗ S.savedProp S.known γ dq₂ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-! ## Stored updates -/

/-- The namespace of the invariant of the cell. -/
abbrev cellN : Namespace := nroot.@"cell"

/-- The code of the invariant of the cell `l`, holding `0`. -/
abbrev cellInv (l : Loc) : S.Code :=
  Code.inv ↑(l ↦ hl_val(#0) : S.iProp) ↑cellN

/-- The claim of the stored update that allocates the invariant of the cell `l`. -/
abbrev storedInv (l : Loc) : S.Claim :=
  Claim.inject (Code.storedUpdateClaim ⊤ ⊤ (cellInv (S := S) l))

/-- The stored update is known from the cell: at every generated knowledge, the invariant is
allocated. -/
theorem storedInv_known (l : Loc) : l ↦ hl_val(#0) ⊢ S.known (storedInv l) :=
  Sig.storedUpdate_intro (cellInv l) fun _ _ =>
    (Sig.inv_alloc (S := S) cellN ↑(l ↦ hl_val(#0) : S.iProp) :)

/-- The stored update runs at what is known and gives the invariant. -/
theorem storedInv_run (l : Loc) :
    S.known (storedInv l) ⊢ S.fupd ⊤ ⊤ (S.inv cellN ↑(l ↦ hl_val(#0) : S.iProp)) :=
  Sig.storedUpdate_elim ⊤ ⊤ (cellInv l)

/-- Loading the cell returns `0`, with the invariant that the known stored update gives. -/
theorem load_wp (l : Loc) :
    S.known (storedInv l) ⊢ S.wp ⊤ hl(!#l) (fun v => iprop(⌜v = hl_val(#0)⌝)) := by
  iintro Hu
  imod Sig.storedUpdate_elim ⊤ ⊤ (cellInv l) $$ Hu with #Hinv
  imod Sig.inv_acc $$ Hinv with ⟨Hl, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ Hl
  imodintro
  ipureintro; rfl

/-! ## A handle stored in an invariant -/

/-- The handle of the invariant of the cell has the rank above the signature's, so it is stored
in another invariant through the code of the handle, `Code.inv`, which opens to the handle. -/
theorem stored_handle (l : Loc) (N N' : Namespace) :
    S.inv N (Code.inv ↑(l ↦ hl_val(#0) : S.iProp) ↑N') ⊢
      S.fupd ⊤ ⊤ (S.inv N' ↑(l ↦ hl_val(#0) : S.iProp)) := by
  iintro #H
  imod Sig.inv_acc $$ H with ⟨#H', Hclose⟩
  imod Hclose $$ H'
  imodintro
  iexact H'

end Examples.Sig.Saved
end NoStepIndex

end
