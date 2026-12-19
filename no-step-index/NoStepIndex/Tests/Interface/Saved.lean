module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Saved propositions, stored updates and stored handles, at every signature

Saved propositions of a signature, which agree as `⌜P = Q⌝` where Iris's `saved_prop_agree` gives
`▷ (P ≡ Q)`; a stored update, known from its update at every generated knowledge
(`storedInv_known`); and a handle stored in an invariant through its code (`stored_handle`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Saved
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig

variable {S : Sig}

/-! ## Saved propositions -/

theorem saved_pointsTo (l : Loc) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard (l ↦ hl_val(#0)) :=
  Sig.savedProp_alloc ↑(l ↦ hl_val(#0)) .discard DFrac.valid_discard

/-- The claim that `f #()` runs from the full mask. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(&f #()) fun _ => ↑iprop(True)

theorem saved_runs (f : Val) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard known(runs f) :=
  Sig.savedProp_alloc known(runs f) .discard DFrac.valid_discard

/-- Two saved propositions under one name agree. -/
example (γ : GName) (dq₁ dq₂ : DFrac) (P Q : S.iProp) :
    S.savedProp S.known γ dq₁ P ∗ S.savedProp S.known γ dq₂ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- A whole saved proposition, written to what another code means, then discarded. -/
theorem saved_write (l : Loc) (f : Val) :
    ⊢ |==> ∃ γ, S.savedProp S.known γ .discard known(runs f) := by
  imod Sig.savedProp_alloc (G := S.known) ↑(l ↦ hl_val(#0)) (.own 1) DFrac.valid_own_one
    with ⟨%γ, H⟩
  imod Sig.savedProp_update known(runs f) $$ H with H
  imod savedProp_persist $$ H with H
  imodintro
  iexists γ
  iexact H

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

theorem storedInv_known (l : Loc) : l ↦ hl_val(#0) ⊢ known(storedInv l) :=
  Sig.storedUpdate_intro _ fun _ _ => Sig.inv_alloc cellN ↑(l ↦ hl_val(#0))

theorem storedInv_run (l : Loc) :
    known(storedInv l) ⊢ |={⊤}=> inv cellN (l ↦ hl_val(#0)) :=
  Sig.storedUpdate_elim ⊤ ⊤ (inv cellN (l ↦ hl_val(#0)))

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

/-- A handle, whose rank is above the signature's, is stored in an invariant through its code,
`inv N' P` in the place of a code, which opens to the handle. -/
theorem stored_handle (l : Loc) (N N' : Namespace) :
    inv N (inv N' (l ↦ hl_val(#0))) ⊢ |={⊤}=> inv N' (l ↦ hl_val(#0)) := by
  iintro #H
  iinv H with #H' Hclose
  imod Hclose $$ H'
  imodintro
  iexact H'

end Tests.Interface.Saved
end NoStepIndex

end
