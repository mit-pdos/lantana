module

public import NoStepIndex.Model.Logic.Own
public import NoStepIndex.Tests.Model.Ghost.OneShot

/-! # A world-relative update is neither monotone nor antitone in the world

The witness of a limit (`docs/consistent-knowledge.md` §2.1): the same-mask world-relative update
`U_W(Q) = W -∗ |==> (W ∗ Q)` (`worldUpd`) uses its world on both sides of a wand, so an invariant
that stores a program is an equation of mixed variance. In the logic `Pred OneShot`, with `P` the
pending token and `K` the shot token, `U_P(K)` and `U_True(K)` are not valid and `U_{P ∨ K}(K)`
is; as `P ⊢ P ∨ K ⊢ True`, `W ↦ U_W(K)` is neither monotone nor antitone for entailment.

Main statements: `not_monotone_worldUpd`, `not_antitone_worldUpd`. -/

@[expose] public section

namespace NoStepIndex
namespace Limits.Model.WorldUpdate
open Iris Iris.BI ORA Pred

open Tests.Model.Ghost (OneShot)
open Tests.Model.Ghost.OneShot

/-! ## The world-relative update -/

/-- The same-mask world-relative update `U_W(Q) = W -∗ |==> (W ∗ Q)`. -/
def worldUpd {PROP : Type _} [BI PROP] [BUpd PROP] (W Q : PROP) : PROP :=
  iprop(W -∗ |==> (W ∗ Q))

/-- `P`: ownership of the pending token. -/
def ownPending : Pred OneShot := ownM pending

/-- `K`: ownership of the shot token. -/
def ownShot : Pred OneShot := ownM shot

theorem ownPending_holds_iff {x : OneShot} : ownPending.holds x ↔ x = pending :=
  ⟨fun h => eq_pending_of_ord h.2 h.1, fun h => h ▸ ⟨trivial, ord_refl _⟩⟩

theorem ownShot_holds_iff {x : OneShot} : ownShot.holds x ↔ x = shot :=
  ⟨fun h => eq_shot_of_ord h.2 h.1, fun h => h ▸ ⟨trivial, ord_refl _⟩⟩

theorem ownM_pending_shot : ownPending ⊢ |==> ownShot :=
  (bupd_ownM_updateV (UpdateV.of_update pending_shot)).trans
    (bupd_mono (exists_elim fun _ => pure_elim_left fun h => h ▸ .rfl))

theorem ownPending_sep_ownShot : ownPending ∗ ownShot ⊢ (False : Pred OneShot) :=
  (ownM_op pending shot).2.trans (ownM_invalid _ not_valid_pending_op_shot)

/-! ## Three worlds -/

/-- `U_P(K)` is not valid: restoring `P` next to `K` is impossible. -/
theorem not_valid_worldUpd_ownPending : ¬ (⊢ worldUpd ownPending ownShot) := by
  intro h
  obtain ⟨_, h⟩ := wand_holds.1 (emp_entails_iff.1 h)
  obtain ⟨_, h⟩ := bupd_holds.1 (h pending trivial (ownPending_holds_iff.2 rfl))
  obtain ⟨x', hx', hPK⟩ := h empty trivial
  have hPK' : (iprop(False) : Pred OneShot).holds x' := ownPending_sep_ownShot x' hPK
  exact false_holds hPK'

/-- `U_{P ∨ K}(K)` is valid: at `P` shoot the token, at `K` keep it, and duplicate `K`. -/
theorem valid_worldUpd_ownPending_or_ownShot :
    ⊢ worldUpd iprop(ownPending ∨ ownShot) ownShot := by
  refine emp_entails_iff.2
    (wand_holds.2 ⟨trivial, fun y hy hW => bupd_holds.2 ⟨hy, fun f hf => ?_⟩⟩)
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

/-- `U_True(K)` is not valid: the unit is a world resource, and the frame `pending` excludes
`shot`. -/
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

/-- `W ↦ U_W(K)` is not monotone: `P ∨ K ⊢ True`, `U_{P ∨ K}(K)` is valid and `U_True(K)` is
not. -/
theorem not_monotone_worldUpd :
    ¬ ∀ W W' : Pred OneShot, (W ⊢ W') → (worldUpd W ownShot ⊢ worldUpd W' ownShot) :=
  fun h => not_valid_worldUpd_True
    (valid_worldUpd_ownPending_or_ownShot.trans (h _ _ true_intro))

/-- `W ↦ U_W(K)` is not antitone: `P ⊢ P ∨ K`, `U_{P ∨ K}(K)` is valid and `U_P(K)` is not. -/
theorem not_antitone_worldUpd :
    ¬ ∀ W W' : Pred OneShot, (W ⊢ W') → (worldUpd W' ownShot ⊢ worldUpd W ownShot) :=
  fun h => not_valid_worldUpd_ownPending
    (valid_worldUpd_ownPending_or_ownShot.trans (h _ _ or_intro_l))

end Limits.Model.WorldUpdate
end NoStepIndex

end
