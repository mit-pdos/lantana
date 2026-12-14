import NoStepIndex.Model.Logic.Own
import NoStepIndex.Examples.Model.Ghost.OneShot

/-! # A world-relative update is neither monotone nor antitone in the world

A masked update takes world satisfaction and gives it back, so it uses its world on both sides
of a wand. This is why an invariant that stores code is an equation of mixed variance
(`docs/consistent-knowledge.md` §2.1). Checked here in the logic `Pred M` of `Model/Logic/`.

A same-mask world-relative update is `U_W(Q) = W -∗ |==> (W ∗ Q)` (`worldUpd W Q`): `Q` occurs
positively, while the world `W` is both supplied and owed back. Take the one-shot cell `OneShot`
(`Examples/Model/Ghost/OneShot.lean`), with a unit, an exclusive pending token `p` and a
duplicable shot token `d`: the only nontrivial valid product is `d • d = d`, and `p • p`, `p • d`
are invalid. Shooting `p` to `d` is frame preserving (`ownM_pending_shot`). With `P = own p`
(`ownPending`) and `K = own d` (`ownShot`), at the unit:

| `W`     | `⊢ U_W(K)` | reason                                                          |
|---------|------------|-----------------------------------------------------------------|
| `P`     | false      | restoring `P` next to `K` is impossible                         |
| `P ∨ K` | true       | at `p` shoot the token, at `d` keep it; duplicate `d`           |
| `True`  | false      | the unit is a world resource, and the frame `p` excludes `d`    |

As `P ⊢ P ∨ K ⊢ True`, `W ↦ U_W(K)` is neither monotone nor antitone for entailment. -/

namespace NoStepIndex
namespace Limits.WorldUpdate
open Iris Iris.BI ORA Pred

noncomputable section

open Ghost (OneShot)
open Ghost.OneShot

/-! ## The world-relative update -/

/-- The same-mask world-relative update `U_W(Q) = W -∗ |==> (W ∗ Q)`. -/
def worldUpd {PROP : Type _} [BI PROP] [BUpd PROP] (W Q : PROP) : PROP :=
  iprop(W -∗ |==> (W ∗ Q))

/-- `P`: ownership of the pending token. -/
def ownPending : Pred OneShot := ownM pending

/-- `K`: ownership of the shot token. -/
def ownShot : Pred OneShot := ownM shot

/-- Ownership of the pending token holds exactly at the pending token. -/
theorem ownPending_holds_iff {x : OneShot} : ownPending.holds x ↔ x = pending :=
  ⟨fun h => eq_pending_of_ord h.2 h.1, fun h => h ▸ ⟨trivial, ord_refl _⟩⟩

/-- Ownership of the shot token holds exactly at the shot token. -/
theorem ownShot_holds_iff {x : OneShot} : ownShot.holds x ↔ x = shot :=
  ⟨fun h => eq_shot_of_ord h.2 h.1, fun h => h ▸ ⟨trivial, ord_refl _⟩⟩

/-- Shooting the pending token is a frame-preserving update. -/
theorem ownM_pending_shot : ownPending ⊢ |==> ownShot := by
  intro x hx
  rw [ownPending_holds_iff] at hx
  subst hx
  refine bupd_holds.2 ⟨trivial, fun f hf => ?_⟩
  rw [eq_empty_of_valid_pending_op hf]
  exact ⟨shot, trivial, ownShot_holds_iff.2 rfl⟩

/-- The pending and shot tokens cannot be owned together. -/
theorem ownPending_sep_ownShot : ownPending ∗ ownShot ⊢ (False : Pred OneShot) :=
  (ownM_op pending shot).2.trans (ownM_invalid _ not_valid_pending_op_shot)

/-! ## The three rows of the table -/

/-- First row: `U_P(K)` is not valid. Restoring `P` next to `K` is impossible. -/
theorem not_valid_worldUpd_ownPending : ¬ (⊢ worldUpd ownPending ownShot) := by
  intro h
  obtain ⟨_, h⟩ := wand_holds.1 (emp_entails_iff.1 h)
  obtain ⟨_, h⟩ := bupd_holds.1 (h pending trivial (ownPending_holds_iff.2 rfl))
  obtain ⟨x', hx', hPK⟩ := h empty trivial
  have hPK' : (iprop(False) : Pred OneShot).holds x' := ownPending_sep_ownShot x' hPK
  exact false_holds hPK'

/-- Second row: `U_{P ∨ K}(K)` is valid. At `p` shoot the token, at `d` keep it; in either case
duplicate `d` to supply both conjuncts. -/
theorem valid_worldUpd_ownPending_or_ownShot :
    ⊢ worldUpd iprop(ownPending ∨ ownShot) ownShot := by
  refine emp_entails_iff.2 (wand_holds.2 ⟨trivial, fun y hy hW => bupd_holds.2 ⟨hy, fun f hf => ?_⟩⟩)
  have hfin : (iprop((ownPending ∨ ownShot) ∗ ownShot) : Pred OneShot).holds shot :=
    sep_holds.2 ⟨trivial, shot, shot, ord_refl _,
      or_holds.2 (.inr (ownShot_holds_iff.2 rfl)), ownShot_holds_iff.2 rfl⟩
  refine ⟨shot, ?_, hfin⟩
  rcases or_holds.1 hW with hP | hK
  · rw [ownPending_holds_iff.1 hP] at hf
    rw [eq_empty_of_valid_pending_op hf]
    exact trivial
  · rw [ownShot_holds_iff.1 hK] at hf
    exact hf

/-- Third row: `U_True(K)` is not valid. Supply the unit as the world resource; the compatible
frame `p` excludes every output owning `d`. -/
theorem not_valid_worldUpd_True : ¬ (⊢ worldUpd iprop(True) ownShot) := by
  intro h
  obtain ⟨_, h⟩ := wand_holds.1 (emp_entails_iff.1 h)
  obtain ⟨_, h⟩ := bupd_holds.1 (h empty trivial (true_holds.2 trivial))
  obtain ⟨x', hx', hTK⟩ := h pending trivial
  obtain ⟨_, x1, x2, hle, _, hK⟩ := sep_holds.1 hTK
  have h2 : shot ≼ₒ x' :=
    ord_trans (ownShot_holds_iff.1 hK ▸ ord_op_right x1 x2 : shot ≼ₒ x1 • x2) hle
  exact (show ¬ ✓ (shot • pending) from id)
    (valid_of_ord (op_mono_left_ord pending h2) hx')

/-! ## Neither monotone nor antitone -/

/-- `W ↦ U_W(K)` is not monotone for entailment: `P ∨ K ⊢ True`, but `U_{P ∨ K}(K)` is valid
and `U_True(K)` is not. -/
theorem not_monotone_worldUpd :
    ¬ ∀ W W' : Pred OneShot, (W ⊢ W') → (worldUpd W ownShot ⊢ worldUpd W' ownShot) :=
  fun h => not_valid_worldUpd_True
    (valid_worldUpd_ownPending_or_ownShot.trans (h _ _ true_intro))

/-- `W ↦ U_W(K)` is not antitone for entailment: `P ⊢ P ∨ K`, but `U_{P ∨ K}(K)` is valid and
`U_P(K)` is not. -/
theorem not_antitone_worldUpd :
    ¬ ∀ W W' : Pred OneShot, (W ⊢ W') → (worldUpd W' ownShot ⊢ worldUpd W ownShot) :=
  fun h => not_valid_worldUpd_ownPending
    (valid_worldUpd_ownPending_or_ownShot.trans (h _ _ or_intro_l))

end

end Limits.WorldUpdate
end NoStepIndex
