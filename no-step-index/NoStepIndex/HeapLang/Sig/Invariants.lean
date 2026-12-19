module

public import NoStepIndex.HeapLang.Sig.Basic
public import NoStepIndex.Model.Inv.Namespaces

/-! # The invariants, saved propositions and stored updates of a signature

One invariant word: `S.inv N p`, the invariant of the code `p : S.Code` in the namespace `N`,
written `inv N p` in the notation (`HeapLang/Sig/Notation.lean`), which is also the code of that
invariant where a code is expected. A proposition `P : S.iProp` with a rank at most the
signature's (every finite rank, `ω`) is a code, `↑P` (`Formula.Code.ofProp`), inserted by a
coercion where a code is expected, so the invariant of Iris is `inv N P`; a code built from
connectives, quantifiers, asks and invariants is the body of an invariant that mentions what is
known (a stored program, a stored update) or another invariant of the same rank. The rules hold at
every knowledge `G`, with the body of the invariant what its code means as the user wrote it
(`[p.Means P]`, `Model/Formula/Meaning.lean`): `P` for `↑P`, `P G ∗ Q G` for the separating
conjunction of two codes, and `inv N' q` for the code `inv N' q`, so that `inv N (inv N' q)` opens
to `inv N' q`. The side conditions on masks are default arguments, closed by `solve_ndisj`;
allocation needs no hypothesis of infinitude, a namespace being infinite. The invariant is
persistent and has the rank `Rank.succ S.rank`, above the signature's (the model's instances,
`invAt_persistent`, `HasRank.invAt`): it is not a proposition of the rank of the signature, and is
stored in another invariant through its code.

## The rules of Iris

An invariant here is the tag of a formula at a name (`invAt`, `Model/Inv/Invariants.lean`), and
there is no step index: no later in a rule, and no rule that changes the body of an invariant.

| Iris (Iris-Lean's names) | here |
|---|---|
| `inv_alloc` | `Sig.inv_alloc`, from the body itself, with no later |
| `inv_alloc_open` | `Sig.inv_alloc_open` |
| `inv_acc`, `inv_acc_timeless` | `Sig.inv_acc`: the body itself, with no later and no `Timeless` |
| `inv_persistent` | the model's `invAt_persistent`, through the handle (`Code.handle_persistent`) |
| none (Iris uses Löb induction) | `Sig.inv_alloc_self`: a body that uses the invariant itself |
| `inv_iff`, `inv_alter` | none: the invariant is that of the formula of the code |
| `inv_split`, `inv_combine`, … | none: they are derived from `inv_alter` |
| `inv_acc_strong` | none: the accessor closes at the mask it opened |
| `inv_contractive`, `inv_ne`, `except_0_inv` | none needed: no step index, no later |

Two codes whose meanings are equivalent at every knowledge but whose formulas differ have
different invariants, so there is no `inv_iff`. The meaning a rule shows can be restated as any
proposition equal to it at every knowledge with the same formula, and so the same invariant
(`Code.stated`; two propositions of the model that entail each other are equal, `Pred.ext`); a
library whose handle Iris converts by `inv_iff`, as the lock's `is_lock_iff` changes its
resource, keeps the code it was made with here, and a user converts what its rules give and take:
taking the lock gives what its code means, which the user turns into what they need, and back
before giving the lock back (`Tests/Interface/Lock.lean`).

An invariant whose body mentions its own name, as a body that stores an update at the mask
`E \ {i}` of the name `i` it is allocated at, so that it opens every invariant but its own, is
allocated by the model's rule `invAt_alloc_dep` (used in `stored_update_run`,
`Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean`): its result is the invariant at the one name
`i`, which no namespace of a signature names.

## Saved propositions and stored updates

A saved proposition of a signature, `S.savedProp G γ dq P`, is the model's (`savedProp`) at the
interpretation of the labels at `G` and the rank of the signature: Iris-Lean's `saved_prop_own`.
What a code means can be saved (`Sig.storable`): it is allocated (`Sig.savedProp_alloc`) and
written by the whole or by the two halves (`Sig.savedProp_update`, `Sig.savedProp_update_halves`).
The rules that do not save a new proposition are the model's, at a signature as they are: a
discarded fraction is persistent (`savedProp_persistent`), a fraction is valid
(`savedProp_valid`), made persistent (`savedProp_persist`) and split (`savedProp_op`), and two
fractions agree (`savedProp_agree`) with the equality `P = Q`, stronger than Iris's `▷ (P ≡ Q)`.
The stored update of a code (`Model/Formula/Updates.lean`) is introduced and run with what its
code means at the signature's masked update (`Sig.storedUpdate_intro`, `Sig.storedUpdate_elim`).

## Main statements
`Sig.inv`, `Sig.inv_alloc`, `Sig.inv_acc`, `Sig.inv_ofForm`, `Sig.savedProp_alloc`,
`Sig.storedUpdate_elim` -/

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

/-- Allocate the invariant of the code `p` from what it means at `G`. -/
theorem inv_alloc (N : Namespace) (p : S.Code) [h : p.Means P] :
    P G ⊢ S.fupdAt G E E (S.inv N p) :=
  h.pred_eq ▸ p.handle_alloc G ↑N

/-- Allocate the invariant of the code `p` from what it means at `G`, which may use the invariant
itself. -/
theorem inv_alloc_self (N : Namespace) (p : S.Code) [h : p.Means P] :
    (S.inv N p -∗ P G) ⊢ S.fupdAt G E E (S.inv N p) :=
  h.pred_eq ▸ p.handle_alloc_self G ↑N

/-- Allocate the invariant of the code `p` open: the namespace is taken from the mask until the
body, what `p` means at `G`, closes it. -/
theorem inv_alloc_open (N : Namespace) (p : S.Code) [h : p.Means P]
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    ⊢ S.fupdAt G E (E \ ↑N) iprop(S.inv N p ∗ (P G -∗ S.fupdAt G (E \ ↑N) E emp)) := by
  have ho := invAt_alloc_open (D := S.level.interp G) (β := S.bound) p.form
    ↑N hNE
  rwa [S.level.interp_self G p.form, p.read G, h.pred_eq, ← p.handle_eq] at ho

/-- Open the invariant of the code `p` at a mask that contains its namespace, at every
knowledge `G`: its body, what `p` means at `G`, and the update that closes it. -/
theorem inv_acc [h : p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    S.inv N p ⊢ S.fupdAt G E (E \ ↑N) iprop(P G ∗ (P G -∗ S.fupdAt G (E \ ↑N) E emp)) :=
  h.pred_eq ▸ p.handle_acc G hNE

/-- The invariant of the code of a formula is the model's invariant of the formula at the rank of
the signature (`invAt`): the invariant as the algebra of a node of the user, stated before any
signature, writes it (`Examples/RecursiveMailbox.lean`). -/
theorem inv_ofForm (N : Namespace) (f : S.level.Fm) :
    S.inv N (Code.ofForm f) = invAt ↑N S.rank f :=
  Code.handle_eq _ _

/-! ## Saved propositions -/

/-- The fraction `dq` of the saved proposition `P` under the ghost name `γ`, at the knowledge `G`:
the name holds a formula of the signature's rank that reads as `P` at `G`. -/
abbrev savedProp (S : Sig) (G : S.Know) (γ : GName) (dq : DFrac) (P : S.iProp) : S.iProp :=
  NoStepIndex.savedProp (S.level.interp G) S.rank γ dq P

/-- What a code means at `G` can be saved: the formula of the code reads as it. -/
theorem storable (p : S.Code) [h : p.Means P] (G : S.Know) :
    Storable (S.level.interp G) S.rank (P G) :=
  ⟨p.form, by rw [S.level.interp_self G p.form, p.read G, h.pred_eq]⟩

/-- Allocate the valid fraction `dq` of a saved proposition: what a code means at `G`. -/
theorem savedProp_alloc (p : S.Code) [p.Means P] (dq : DFrac) (hdq : ✓ dq) :
    ⊢ |==> ∃ γ, S.savedProp G γ dq (P G) :=
  NoStepIndex.savedProp_alloc (storable p G) dq hdq

/-- The whole of a saved proposition writes it, with what a code means at `G`. -/
theorem savedProp_update {γ : GName} {Q : S.iProp} (p : S.Code) [p.Means P] :
    S.savedProp G γ (.own 1) Q ⊢ |==> S.savedProp G γ (.own 1) (P G) :=
  NoStepIndex.savedProp_update (storable p G)

/-- The two halves of a saved proposition write it together, with what a code means at `G`. -/
theorem savedProp_update_halves {γ : GName} {Q₁ Q₂ : S.iProp} (p : S.Code) [p.Means P] :
    S.savedProp G γ (.own (1 : Qp).half) Q₁ ∗ S.savedProp G γ (.own (1 : Qp).half) Q₂ ⊢
      |==> (S.savedProp G γ (.own (1 : Qp).half) (P G) ∗
        S.savedProp G γ (.own (1 : Qp).half) (P G)) :=
  NoStepIndex.savedProp_update_halves (storable p G)

/-! ## Stored updates -/

/-- Introduction: the stored update from `E₁` to `E₂` of the code `p` is known from `Q` when, at
every generated knowledge `G`, the masked update of what `p` means at `G` holds. -/
theorem storedUpdate_intro {Q : S.iProp} {E₁ E₂ : NSet Name} (p : S.Code) [h : p.Means P]
    (hQ : ∀ G [S.Generated G], Q ⊢ S.fupdAt G E₁ E₂ (P G)) :
    Q ⊢ S.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) :=
  S.theory.storedUpdate_intro fun G hG => h.pred_eq ▸ @hQ G ⟨hG⟩

/-- Elimination: a known stored update runs at what is known, from its initial mask to its final
mask, with what its code means. -/
theorem storedUpdate_elim (E₁ E₂ : NSet Name) (p : S.Code) [h : p.Means P] :
    S.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢ S.fupd E₁ E₂ (P S.known) :=
  h.pred_eq ▸ S.theory.storedUpdate_elim E₁ E₂ p

end Sig

end NoStepIndex

end
