/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Basic
public import NoStepIndex.Model.Formula.Meaning
public import NoStepIndex.ProofMode.Namespaces

/-! # The invariants, saved propositions and stored updates of a signature

`S.inv N p` is the invariant of the code `p : S.Code` in the namespace `N`. Its rules hold at
every knowledge `G`, with the body what the code means there (`[p.Means P]`), and have no later:
Iris-Lean's `inv_alloc`, `inv_alloc_open` and `inv_acc` are `Sig.inv_alloc`,
`Sig.inv_alloc_open` and `Sig.inv_acc`, and a body that uses its own invariant, where Iris uses
Löb induction, is allocated by `Sig.inv_alloc_self`. The invariant is indexed by the formula of
its code: codes whose formulas differ give different handles, and nothing rewrites one into the
other from equal meanings, so there is no `inv_iff`. The invariant has the rank
`Rank.succ S.rank`, so another invariant stores it through its code. A saved proposition
`S.savedProp G γ dq P` is
Iris-Lean's `saved_prop_own` at `G`; two fractions agree with `P = Q`, where Iris has
`▷ (P ≡ Q)`. A stored update is a claim (`Code.storedUpdateClaim`), known from an update at every
generated knowledge and run at what is known.

## Main statements
`Sig.inv`, `Sig.inv_alloc`, `Sig.inv_alloc_self`, `Sig.inv_alloc_open`, `Sig.inv_acc`,
`Sig.inv_ofForm`, `Sig.savedProp`, `Sig.savedProp_alloc`, `Sig.savedProp_update`,
`Sig.storedUpdateClaim`, `Sig.storedUpdate_intro`, `Sig.storedUpdate_elim` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI ORA NoStepIndex NoStepIndex.Formula

namespace HeapLang.Sig

/-! ## The invariant of a code -/

/-- The invariant of the code `p` in the namespace `N`. -/
abbrev inv (S : Sig) (N : Namespace) (p : S.Code) : S.iProp :=
  p.handle ↑N

variable {S : Sig} {G : S.Know} {E : NSet Name} {N : Namespace} {p : S.Code}
  {P : S.Know → S.iProp}

/-- An invariant is allocated from what its code means, at every knowledge. -/
theorem inv_alloc (N : Namespace) (p : S.Code) [h : p.Means P] :
    P G ⊢ S.fupdAt G E E (S.inv N p) :=
  h.pred_eq ▸ p.handle_alloc G ↑N

/-- An invariant is allocated from what its code means given the invariant itself. -/
theorem inv_alloc_self (N : Namespace) (p : S.Code) [h : p.Means P] :
    (S.inv N p -∗ P G) ⊢ S.fupdAt G E E (S.inv N p) :=
  h.pred_eq ▸ p.handle_alloc_self G ↑N

/-- An invariant is allocated open: its body is given back when it is closed. -/
theorem inv_alloc_open (N : Namespace) (p : S.Code) [h : p.Means P]
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    ⊢ S.fupdAt G E (E \ ↑N) iprop(S.inv N p ∗ (P G -∗ S.fupdAt G (E \ ↑N) E emp)) := by
  have ho := invAt_alloc_open (D := S.level.interp G) (β := S.bound) p.form ↑N hNE
  rwa [S.level.interp_self G p.form, p.read G, h.pred_eq, ← p.handle_eq] at ho

/-- An invariant opens for a mask that contains its namespace, giving what its code means, and
closes from it. -/
theorem inv_acc [h : p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    S.inv N p ⊢ S.fupdAt G E (E \ ↑N) iprop(P G ∗ (P G -∗ S.fupdAt G (E \ ↑N) E emp)) :=
  h.pred_eq ▸ p.handle_acc G hNE

/-- The invariant in the form that the algebra of a user's node, stated before any signature,
writes it (`invAt`). -/
theorem inv_ofForm (N : Namespace) (f : S.level.Fm) :
    S.inv N (Code.ofForm f) = invAt ↑N S.rank f :=
  Code.handle_eq _ _

/-! ## Saved propositions -/

/-- The fraction `dq` of the saved proposition `P` under the ghost name `γ`, at the knowledge `G`:
the name holds a formula of the signature's rank that reads as `P` at `G`. -/
abbrev savedProp (S : Sig) (G : S.Know) (γ : GName) (dq : DFrac) (P : S.iProp) : S.iProp :=
  NoStepIndex.savedProp (S.level.interp G) S.rank γ dq P

/-- What a code means at `G` is stored at the rank of the signature. -/
theorem storable (p : S.Code) [h : p.Means P] (G : S.Know) :
    Storable (S.level.interp G) S.rank (P G) :=
  ⟨p.form, by rw [S.level.interp_self G p.form, p.read G, h.pred_eq]⟩

/-- A saved proposition is allocated from a code, as what the code means at `G`. -/
theorem savedProp_alloc (p : S.Code) [p.Means P] (dq : DFrac) (hdq : ✓ dq) :
    ⊢ |==> ∃ γ, S.savedProp G γ dq (P G) :=
  NoStepIndex.savedProp_alloc (storable p G) dq hdq

/-- The whole of a saved proposition is written to what another code means. -/
theorem savedProp_update {γ : GName} {Q : S.iProp} (p : S.Code) [p.Means P] :
    S.savedProp G γ (.own 1) Q ⊢ |==> S.savedProp G γ (.own 1) (P G) :=
  NoStepIndex.savedProp_update (storable p G)

/-- Two halves of a saved proposition, together, are written to what another code means. -/
theorem savedProp_update_halves {γ : GName} {Q₁ Q₂ : S.iProp} (p : S.Code) [p.Means P] :
    S.savedProp G γ (.own (1 : Qp).half) Q₁ ∗ S.savedProp G γ (.own (1 : Qp).half) Q₂ ⊢
      |==> (S.savedProp G γ (.own (1 : Qp).half) (P G) ∗
        S.savedProp G γ (.own (1 : Qp).half) (P G)) :=
  NoStepIndex.savedProp_update_halves (storable p G)

/-! ## Stored updates -/

/-- The stored update: the claim of the masked update from `E₁` to `E₂` of the code `p`. -/
abbrev storedUpdateClaim (S : Sig) (E₁ E₂ : NSet Name) (p : S.Code) : S.Claim :=
  Claim.inject (Code.storedUpdateClaim E₁ E₂ p)

/-- A stored update is known from the update at every generated knowledge. -/
theorem storedUpdate_intro {Q : S.iProp} {E₁ E₂ : NSet Name} (p : S.Code) [h : p.Means P]
    (hQ : ∀ G [S.Generated G], Q ⊢ S.fupdAt G E₁ E₂ (P G)) :
    Q ⊢ S.known (S.storedUpdateClaim E₁ E₂ p) :=
  S.theory.storedUpdate_intro fun G hG => h.pred_eq ▸ @hQ G ⟨hG⟩

/-- A known stored update runs at what is known. -/
theorem storedUpdate_elim (E₁ E₂ : NSet Name) (p : S.Code) [h : p.Means P] :
    S.known (S.storedUpdateClaim E₁ E₂ p) ⊢ S.fupd E₁ E₂ (P S.known) :=
  h.pred_eq ▸ S.theory.storedUpdate_elim E₁ E₂ p

end HeapLang.Sig

end Lantana

end
