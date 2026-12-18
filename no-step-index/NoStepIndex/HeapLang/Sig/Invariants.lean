module

public import NoStepIndex.HeapLang.Sig.Basic
public import NoStepIndex.Model.Inv.Namespaces

/-! # The invariants, saved propositions and stored updates of a signature

One invariant word: `S.inv N p`, the invariant of the code `p : S.Code` in the namespace `N`. A
proposition `P : S.iProp` with a rank at most the signature's (every finite rank, `ω`) is a code,
`↑P` (`Formula.Code.ofProp`), inserted by a coercion where a code is expected, so the invariant of
Iris is `S.inv N ↑P`; a code built from connectives, quantifiers, asks and handles is the body of
an invariant that mentions what is known (a stored program, a stored update) or another
invariant of the same rank. The rules hold at every knowledge `G`: allocation (`Sig.inv_alloc`,
and `Sig.inv_alloc_self` for a body that uses the invariant itself, and `Sig.inv_alloc_open`,
allocated open), and opening with its closing as one accessor (`Sig.inv_acc`). The body in a rule
is the reading of the code (`Formula.Code.Reads`): `P` for `↑P`, and for a code built from
connectives the proposition a user writes, `P G ∗ Q G` for `p.sep q`. The side conditions on masks
are default arguments, closed by `solve_ndisj`; allocation needs no hypothesis of infinitude, a
namespace being infinite.

The invariant is persistent and has the rank `Rank.succ S.rank`, above the signature's (the
model's instances, `invAt_persistent`, `HasRank.invAt`): it is not a proposition of the rank of
the signature, and is stored in another invariant through its code, `Code.inv p ↑N`, whose node
is the handles': the body `S.inv N (p.inv ↑N')` opens to `p.handle ↑N'` (`Code.Reads.inv`),
which is `S.inv N' p` by definition.

A saved proposition of a signature, `S.savedProp G γ dq P`, is the model's (`savedProp`) at the
interpretation of the labels at `G` and the rank of the signature; it is allocated for the reading
of every code (`Sig.savedProp_alloc`), and agrees by the model's rule (`savedProp_agree`). The
stored update of a code (`Model/Formula/Updates.lean`) is introduced and run with the reading of
the code at the signature's masked update (`Sig.storedUpdate_intro`, `Sig.storedUpdate_elim`).

## Main statements
`Sig.inv`, `Sig.inv_alloc`, `Sig.inv_acc`, `Sig.savedProp_alloc`, `Sig.storedUpdate_elim` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Formula

namespace Sig

/-! ## The invariant of a code -/

/-- The invariant of the code `p` in the namespace `N`. -/
abbrev inv (S : Sig) (N : Namespace) (p : S.Code) : S.iProp :=
  p.handle ↑N

variable {S : Sig} {G : S.Know} {E : NSet Name} {N : Namespace} {p : S.Code}
  {P : S.Know → S.iProp}

/-- Allocate the invariant of the code `p` from its reading at `G`. -/
theorem inv_alloc (N : Namespace) (p : S.Code) [h : p.Reads P] :
    P G ⊢ S.fupdAt G E E (S.inv N p) :=
  h.pred_eq ▸ p.handle_alloc G InfiniteNames.predInfinite

/-- Allocate the invariant of the code `p` from its reading at `G`, which may use the invariant
itself. -/
theorem inv_alloc_self (N : Namespace) (p : S.Code) [h : p.Reads P] :
    (S.inv N p -∗ P G) ⊢ S.fupdAt G E E (S.inv N p) :=
  h.pred_eq ▸ p.handle_alloc_self G InfiniteNames.predInfinite

/-- Allocate the invariant of the code `p` open: the namespace is taken from the mask until the
body, read at `G`, closes it. -/
theorem inv_alloc_open (N : Namespace) (p : S.Code) [h : p.Reads P]
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    ⊢ S.fupdAt G E (E \ ↑N) iprop(S.inv N p ∗ (P G -∗ S.fupdAt G (E \ ↑N) E emp)) := by
  have ho := invAt_alloc_open (D := S.level.interp G) (β := S.bound) p.form
    (InfiniteNames.predInfinite (N := ↑N)) hNE
  rwa [S.level.interp_self G p.form, p.read G, h.pred_eq] at ho

/-- Open the invariant of the code `p` at a mask that contains its namespace, at every
knowledge `G`: its body, read at `G`, and the update that closes it. -/
theorem inv_acc [h : p.Reads P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    S.inv N p ⊢ S.fupdAt G E (E \ ↑N) iprop(P G ∗ (P G -∗ S.fupdAt G (E \ ↑N) E emp)) :=
  h.pred_eq ▸ p.handle_acc G hNE

/-! ## Saved propositions -/

/-- The fraction `dq` of the saved proposition `P` under the ghost name `γ`, at the knowledge `G`:
the name holds a formula of the signature's rank that reads as `P` at `G`. -/
abbrev savedProp (S : Sig) (G : S.Know) (γ : GName) (dq : DFrac) (P : S.iProp) : S.iProp :=
  NoStepIndex.savedProp (S.level.interp G) S.rank γ dq P

/-- Allocate the valid fraction `dq` of a saved proposition: the reading at `G` of a code. -/
theorem savedProp_alloc (p : S.Code) [h : p.Reads P] (dq : DFrac) (hdq : ✓ dq) :
    ⊢ |==> ∃ γ, S.savedProp G γ dq (P G) :=
  NoStepIndex.savedProp_alloc
    ⟨p.form, by rw [S.level.interp_self G p.form, p.read G, h.pred_eq]⟩ dq hdq

/-! ## Stored updates -/

/-- Introduction: the stored update from `E₁` to `E₂` of the code `p` is known from `Q` when, at
every generated knowledge `G`, the masked update of the reading of `p` at `G` holds. -/
theorem storedUpdate_intro {Q : S.iProp} {E₁ E₂ : NSet Name} (p : S.Code) [h : p.Reads P]
    (hQ : ∀ G, S.theory.Generated G → Q ⊢ S.fupdAt G E₁ E₂ (P G)) :
    Q ⊢ S.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) :=
  S.theory.storedUpdate_intro fun G hG => h.pred_eq ▸ hQ G hG

/-- Elimination: a known stored update runs at what is known, from its initial mask to its final
mask, with the reading of its code. -/
theorem storedUpdate_elim (E₁ E₂ : NSet Name) (p : S.Code) [h : p.Reads P] :
    S.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢ S.fupd E₁ E₂ (P S.known) :=
  h.pred_eq ▸ S.theory.storedUpdate_elim E₁ E₂ p

end Sig

end NoStepIndex

end
