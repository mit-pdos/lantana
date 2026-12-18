module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Saved propositions, stored updates and stored handles, at every signature

A saved proposition of a signature holds the reading of a code at a knowledge: of a proposition
(`saved_pointsTo`), or of what is known about a program, `known(runs f)` (`saved_runs`); two
saved propositions under one name agree (`savedProp_agree`, the model's rule, at the signature's
words).

A stored update is a claim of the theory, `|={E₁,E₂}=> p` in `known(…)`: known when the masked
update of the reading of its code holds at every generated knowledge (`Sig.storedUpdate_intro`),
and run at what is known with that reading (`Sig.storedUpdate_elim`). The stored update of
`storedInv l` allocates the invariant of a cell (`storedInv_known`), and runs in a proof at what
is known (`storedInv_run`, `load_wp`).

A handle, whose rank is above the signature's, is stored in an invariant through its code,
`inv N' P` in the place of a code (`Code.inv`), which `iinv` opens to the handle
(`stored_handle`).

## Main statements
`saved_runs`, `storedInv_known`, `storedInv_run`, `stored_handle` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Saved
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig

variable {S : Sig}

/-! ## Saved propositions -/

/-- A saved proposition of a proposition. -/
theorem saved_pointsTo (l : Loc) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard (l ↦ hl_val(#0)) :=
  Sig.savedProp_alloc ↑(l ↦ hl_val(#0)) .discard DFrac.valid_discard

/-- The claim that `f #()` runs from the full mask. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(v(&f) #()) fun _ => ↑iprop(True)

/-- A saved proposition of what is known about a program. -/
theorem saved_runs (f : Val) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard known(runs f) :=
  Sig.savedProp_alloc known(runs f) .discard DFrac.valid_discard

/-- Two saved propositions under one name agree. -/
example (γ : GName) (dq₁ dq₂ : DFrac) (P Q : S.iProp) :
    S.savedProp S.known γ dq₁ P ∗ S.savedProp S.known γ dq₂ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-! ## Stored updates -/

/-- The namespace of the invariant of the cell. -/
abbrev cellN : Namespace := nroot.@"cell"

/-- The claim of the stored update that allocates the invariant of the cell `l`, holding `0`. -/
abbrev storedInv (l : Loc) : S.Claim :=
  S.storedUpdateClaim ⊤ ⊤ (inv cellN (l ↦ hl_val(#0)))

/-- The stored update is known from the cell: at every generated knowledge, the invariant is
allocated. -/
theorem storedInv_known (l : Loc) : l ↦ hl_val(#0) ⊢ known(storedInv l) :=
  Sig.storedUpdate_intro _ fun _ _ => Sig.inv_alloc cellN ↑(l ↦ hl_val(#0))

/-- The stored update runs at what is known and gives the invariant. -/
theorem storedInv_run (l : Loc) :
    known(storedInv l) ⊢ |={⊤}=> inv cellN (l ↦ hl_val(#0)) :=
  Sig.storedUpdate_elim ⊤ ⊤ (inv cellN (l ↦ hl_val(#0)))

/-- Loading the cell returns `0`, with the invariant that the known stored update gives. -/
theorem load_wp (l : Loc) :
    known(storedInv l) ⊢ WP hl(!#l) {{ v, ⌜v = hl_val(#0)⌝ }} := by
  iintro Hu
  imod storedInv_run l $$ Hu with #Hinv
  iinv Hinv with Hl Hclose
  wp_load
  imod Hclose $$ Hl
  imodintro
  ipureintro; rfl

/-! ## A handle stored in an invariant -/

/-- The handle of the invariant of the cell has the rank above the signature's, so it is stored
in another invariant through the code of the handle, `inv N' P` in the place of a code, which
opens to the handle. -/
theorem stored_handle (l : Loc) (N N' : Namespace) :
    inv N (inv N' (l ↦ hl_val(#0))) ⊢ |={⊤}=> inv N' (l ↦ hl_val(#0)) := by
  iintro #H
  iinv H with #H' Hclose
  imod Hclose $$ H'
  imodintro
  iexact H'

end Examples.Interface.Saved
end NoStepIndex

end
