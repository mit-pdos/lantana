module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Saved propositions, stored updates and stored handles, at every signature

A saved proposition of a signature holds what a code means at a knowledge: a proposition
(`saved_pointsTo`), or what is known about a program, `known(runs f)` (`saved_runs`). Its whole
is written to what another code means (`saved_write`, `Sig.savedProp_update`), as its two halves
are together (`saved_halves`, `Sig.savedProp_update_halves`); the model's rules apply at the
signature's words as they are: a fraction is discarded to a persistent one (`savedProp_persist`),
and two saved propositions under one name agree (`savedProp_agree`), as an equality of the
propositions, `⌜P = Q⌝`, where Iris's `saved_prop_agree` gives `▷ (P ≡ Q)`: with no step index,
the proposition is stored as it is.

A stored update is a claim of the theory, `|={E₁,E₂}=> p` in `known(…)`: known when the masked
update of what its code means holds at every generated knowledge (`Sig.storedUpdate_intro`),
and run at what is known with that meaning (`Sig.storedUpdate_elim`). The stored update of
`storedInv l` allocates the invariant of a cell (`storedInv_known`), and runs in a proof at what
is known (`storedInv_run`, `load_wp`).

A handle, whose rank is above the signature's, is stored in an invariant through its code,
`inv N' P` in the place of a code (`Code.inv`), which `iinv` opens to the handle
(`stored_handle`).

## Main statements
`saved_runs`, `saved_write`, `saved_halves`, `storedInv_known`, `storedInv_run`, `stored_handle` -/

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

/-- A whole saved proposition of a cell, written to what is known about a program, and discarded
to a persistent one. -/
theorem saved_write (l : Loc) (f : Val) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard known(runs f) := by
  imod Sig.savedProp_alloc (G := S.known) ↑(l ↦ hl_val(#0)) (.own 1) DFrac.valid_own_one
    with ⟨%γ, H⟩
  imod Sig.savedProp_update known(runs f) $$ H with H
  imod savedProp_persist $$ H with H
  imodintro
  iexists γ
  iexact H

/-- The two halves of a saved proposition, written together to what a code means. -/
theorem saved_halves (γ : GName) (l : Loc) (Q₁ Q₂ : S.iProp) :
    S.savedProp S.known γ (.own (1 : Qp).half) Q₁ ∗
        S.savedProp S.known γ (.own (1 : Qp).half) Q₂ ⊢
      |==> (S.savedProp S.known γ (.own (1 : Qp).half) (l ↦ hl_val(#0)) ∗
        S.savedProp S.known γ (.own (1 : Qp).half) (l ↦ hl_val(#0))) :=
  Sig.savedProp_update_halves ↑(l ↦ hl_val(#0))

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
