module

public import NoStepIndex.Model.Logic.Own

/-! # A world-relative update is neither monotone nor antitone in the world

The "implicit world argument" of `docs/positive-recursion-and-wp-inside-invariants.md`
("note 2"), §4, checked in the logic `Pred M` of `NoStepIndex/Model/Logic/`.

A same-mask world-relative update is `U_W(Q) = W -∗ |==> (W ∗ Q)` (`worldUpd W Q`): `Q` occurs
positively, while the world `W` is both supplied and owed back. Take the algebra `Token` with a
unit, an exclusive pending token `p` and a duplicable finished token `d`: the only nontrivial
product is `d • d = d`, and `p • p`, `p • d` are invalid. Finishing `p` to `d` is frame
preserving (`ownM_pending_finish`). With `P = own p` (`ownPending`) and `K = own d`
(`ownFinished`), at the unit:

| `W`     | `⊢ U_W(K)` | reason                                                          |
|---------|------------|-----------------------------------------------------------------|
| `P`     | false      | restoring `P` next to `K` is impossible                         |
| `P ∨ K` | true       | at `p` finish the token, at `d` keep it; duplicate `d`          |
| `True`  | false      | the unit is a world resource, and the frame `p` excludes `d`    |

As `P ⊢ P ∨ K ⊢ True`, `W ↦ U_W(K)` is neither monotone nor antitone for entailment. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace WorldUpdate
open Iris Iris.BI ORA Pred

noncomputable section

/-! ## The algebra -/

/-- The carrier: the unit `empty`, the pending token, the finished token, and an explicit
invalid element absorbing every other product. -/
inductive Token where
  /-- The unit: no token. -/
  | empty
  /-- The exclusive pending token `p`. -/
  | pending
  /-- The duplicable finished token `d`. -/
  | finished
  /-- The invalid element. -/
  | invalid
  deriving DecidableEq

namespace Token

/-- Composition: `empty` is the unit, `finished • finished = finished`, and every other product
is invalid. -/
def op : Token → Token → Token
  | empty, x => x
  | x, empty => x
  | finished, finished => finished
  | _, _ => invalid

/-- Validity: everything but `invalid`. -/
def Valid (x : Token) : Prop := x ≠ invalid

/-- The (total) core: `finished` and `invalid` are their own cores; the core of the other
elements is the unit. -/
def core : Token → Token
  | finished => finished
  | invalid => invalid
  | _ => empty

end Token

instance : COFE Token := COFE.ofDiscrete _
instance : OFE.Discrete Token := ⟨fun h => h⟩

/-- `Token` is a discrete resource algebra. -/
instance instCMRA : CMRA Token :=
  CMRA.ofDiscreteTotal Token.core Token.op Token.Valid
    (by intro x y z; cases x <;> cases y <;> cases z <;> rfl)
    (by intro x y; cases x <;> cases y <;> rfl)
    (by intro x; cases x <;> rfl)
    (by intro x; cases x <;> rfl)
    (by intro x y h; cases x <;> cases y <;> first | exact h | exact absurd rfl h | nofun)
    (by
      intro x y
      cases x
      · exact ⟨Token.core y, by cases y <;> rfl⟩
      · exact ⟨Token.core (Token.op .pending y), rfl⟩
      · cases y
        · exact ⟨.empty, rfl⟩
        · exact ⟨.invalid, rfl⟩
        · exact ⟨.empty, rfl⟩
        · exact ⟨.invalid, rfl⟩
      · exact ⟨.invalid, by cases y <;> rfl⟩)

/-- `Token` is a unital resource algebra, with unit `empty`. -/
instance instUCMRA : UCMRA Token := UORA.ofUCMRAData {
  unit := .empty
  unit_valid := nofun
  unit_left_id := rfl
  pcore_unit := rfl }

namespace Token

/-- The pending and finished tokens are incompatible. -/
theorem not_valid_pending_finished : ¬ ✓ (pending • finished) := fun h => h rfl

/-- The pending token is exclusive. -/
theorem not_valid_pending_pending : ¬ ✓ (pending • pending) := fun h => h rfl

/-- The finished token is duplicable. -/
theorem finished_op_finished : finished • finished = finished := rfl

/-- The only valid element above the pending token is the pending token. -/
theorem eq_pending_of_ord {y : Token} (h : pending ≼ₒ y) (hy : ✓ y) : y = pending := by
  obtain ⟨z, rfl⟩ := h
  cases z
  · rfl
  all_goals exact absurd rfl hy

/-- The only valid element above the finished token is the finished token. -/
theorem eq_finished_of_ord {y : Token} (h : finished ≼ₒ y) (hy : ✓ y) : y = finished := by
  obtain ⟨z, rfl⟩ := h
  cases z
  · rfl
  · exact absurd rfl hy
  · rfl
  · exact absurd rfl hy

/-- The only frame compatible with the pending token is the unit. -/
theorem eq_empty_of_valid_pending_op {f : Token} (h : ✓ (pending • f)) : f = empty := by
  cases f
  · rfl
  all_goals exact absurd rfl h

end Token

open Token

/-! ## The world-relative update -/

/-- The same-mask world-relative update `U_W(Q) = W -∗ |==> (W ∗ Q)`. -/
def worldUpd {PROP : Type _} [BI PROP] [BUpd PROP] (W Q : PROP) : PROP :=
  iprop(W -∗ |==> (W ∗ Q))

/-- `P`: ownership of the pending token. -/
def ownPending : Pred Token := ownM pending

/-- `K`: ownership of the finished token. -/
def ownFinished : Pred Token := ownM finished

/-- Ownership of the pending token holds exactly at the pending token. -/
theorem ownPending_holds_iff {x : Token} : ownPending.holds x ↔ x = pending :=
  ⟨fun h => eq_pending_of_ord h.2 h.1, fun h => h ▸ ⟨nofun, ord_refl _⟩⟩

/-- Ownership of the finished token holds exactly at the finished token. -/
theorem ownFinished_holds_iff {x : Token} : ownFinished.holds x ↔ x = finished :=
  ⟨fun h => eq_finished_of_ord h.2 h.1, fun h => h ▸ ⟨nofun, ord_refl _⟩⟩

/-- Finishing the pending token is a frame-preserving update. -/
theorem ownM_pending_finish : ownPending ⊢ |==> ownFinished := by
  intro x hx
  rw [ownPending_holds_iff] at hx
  subst hx
  refine bupd_holds.2 ⟨nofun, fun f hf => ?_⟩
  rw [eq_empty_of_valid_pending_op hf]
  exact ⟨finished, nofun, ownFinished_holds_iff.2 rfl⟩

/-- The finished token is duplicable. -/
theorem ownFinished_dup : ownFinished ⊣⊢ ownFinished ∗ ownFinished := by
  have h := ownM_op (finished : Token) finished
  rwa [finished_op_finished] at h

/-- The pending and finished tokens cannot be owned together. -/
theorem ownPending_sep_ownFinished : ownPending ∗ ownFinished ⊢ (False : Pred Token) :=
  (ownM_op pending finished).2.trans (ownM_invalid _ not_valid_pending_finished)

/-! ## The three rows of the table -/

/-- First row: `U_P(K)` is not valid. Restoring `P` next to `K` is impossible. -/
theorem not_valid_worldUpd_ownPending : ¬ (⊢ worldUpd ownPending ownFinished) := by
  intro h
  obtain ⟨_, h⟩ := wand_holds.1 (emp_entails_iff.1 h)
  obtain ⟨_, h⟩ := bupd_holds.1 (h pending nofun (ownPending_holds_iff.2 rfl))
  obtain ⟨x', hx', hPK⟩ := h empty nofun
  have hPK' : (iprop(False) : Pred Token).holds x' := ownPending_sep_ownFinished x' hPK
  exact false_holds hPK'

/-- Second row: `U_{P ∨ K}(K)` is valid. At `p` finish the token, at `d` keep it; in either case
duplicate `d` to supply both conjuncts. -/
theorem valid_worldUpd_ownPending_or_ownFinished :
    ⊢ worldUpd iprop(ownPending ∨ ownFinished) ownFinished := by
  refine emp_entails_iff.2 (wand_holds.2 ⟨nofun, fun y hy hW => bupd_holds.2 ⟨hy, fun f hf => ?_⟩⟩)
  have hfin : (iprop((ownPending ∨ ownFinished) ∗ ownFinished) : Pred Token).holds finished :=
    sep_holds.2 ⟨nofun, finished, finished, ord_refl _,
      or_holds.2 (.inr (ownFinished_holds_iff.2 rfl)), ownFinished_holds_iff.2 rfl⟩
  refine ⟨finished, ?_, hfin⟩
  rcases or_holds.1 hW with hP | hK
  · rw [ownPending_holds_iff.1 hP] at hf
    rw [eq_empty_of_valid_pending_op hf]
    exact nofun
  · rw [ownFinished_holds_iff.1 hK] at hf
    exact hf

/-- Third row: `U_True(K)` is not valid. Supply the unit as the world resource; the compatible
frame `p` excludes every output owning `d`. -/
theorem not_valid_worldUpd_True : ¬ (⊢ worldUpd iprop(True) ownFinished) := by
  intro h
  obtain ⟨_, h⟩ := wand_holds.1 (emp_entails_iff.1 h)
  obtain ⟨_, h⟩ := bupd_holds.1 (h empty nofun (true_holds.2 nofun))
  obtain ⟨x', hx', hTK⟩ := h pending nofun
  obtain ⟨_, x1, x2, hle, _, hK⟩ := sep_holds.1 hTK
  have h2 : finished ≼ₒ x' :=
    ord_trans (ownFinished_holds_iff.1 hK ▸ ⟨x1, comm' (x := x1)⟩ : finished ≼ₒ x1 • x2) hle
  exact (show ¬ ✓ (finished • pending) from fun h => h rfl)
    (valid_of_ord (op_mono_left_ord pending h2) hx')

/-! ## Neither monotone nor antitone -/

/-- `W ↦ U_W(K)` is not monotone for entailment: `P ∨ K ⊢ True`, but `U_{P ∨ K}(K)` is valid
and `U_True(K)` is not. -/
theorem not_monotone_worldUpd :
    ¬ ∀ W W' : Pred Token, (W ⊢ W') → (worldUpd W ownFinished ⊢ worldUpd W' ownFinished) :=
  fun h => not_valid_worldUpd_True
    (valid_worldUpd_ownPending_or_ownFinished.trans (h _ _ true_intro))

/-- `W ↦ U_W(K)` is not antitone for entailment: `P ⊢ P ∨ K`, but `U_{P ∨ K}(K)` is valid and
`U_P(K)` is not. -/
theorem not_antitone_worldUpd :
    ¬ ∀ W W' : Pred Token, (W ⊢ W') → (worldUpd W' ownFinished ⊢ worldUpd W ownFinished) :=
  fun h => not_valid_worldUpd_ownPending
    (valid_worldUpd_ownPending_or_ownFinished.trans (h _ _ or_intro_l))

end

end WorldUpdate
end NoStepIndex

end
