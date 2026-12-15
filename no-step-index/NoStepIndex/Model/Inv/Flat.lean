module

public import NoStepIndex.Model.Inv.Slots
public import NoStepIndex.Model.Inv.Soundness

/-! # Invariants on a flat world

A model of the registry interface with no tower of ranks. The world `FlatWorld B K` is a base `B`
(a heap, for instance) and the slots of a registry over a type `K` of labels given beforehand;
its propositions are `Pred (FlatWorld B K)`. Every atom of the registry owns slots and a name
admits every label (`instRegistry`); ownership of a valid base is the premise of adequacy
(`initial_ownB`). The decoder is a parameter of world satisfaction, so the invariant rules and
adequacy hold at every decoder. Labels are data of a type given beforehand, so an invariant holds
what the decoder reads from a label, and no decoder reads every proposition of its own world
(`Examples/Model/Limits/FlatDecoder.lean`; `docs/two-foundations.md` §3, "What it cannot do"). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Flat
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe u v

/-- The flat world: a base resource and the registry. -/
abbrev FlatWorld (B : Type u) (K : Type v) : Type (max u v) := B × Slots K

/-- The propositions of the flat world: upward-closed predicates on it. -/
abbrev FlatProp (B : Type u) (K : Type v) [UCMRA B] : Type (max u v) := Pred (FlatWorld B K)

variable {B : Type u} {K : Type v}

/-! ## Ownership of the base and of the registry -/

section Ownership
variable [UCMRA B]

/-- Ownership of the base resource `b`, and nothing of the registry. -/
abbrev ownB (b : B) : FlatProp B K := ownOf Component.left b

/-- Ownership of the cells `x`, and nothing of the base. -/
abbrev ownR (x : Slots K) : FlatProp B K := ownOf Component.right x

end Ownership

/-! ## The registry instance -/

section Instance
variable [UCMRA B]

/-- The registry of the flat world: a name admits every label, and every atom owns cells. -/
instance instRegistry : Registry (FlatProp B K) Nat K where
  tag i c := ownR (Slots.single i (Cell.tag c))
  admits _ _ := True
  ownE E := ownR (Slots.enF E)
  ownD i := ownR (Slots.single i Cell.dis)
  pend S A := ownR (Slots.pendF S A)
  tag_persistent _ _ := inferInstance
  tag_agree := ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun hv => by
    rw [Slots.single_op, Slots.single_valid_iff] at hv
    exact Cell.tag_agree hv
  tag_admits := pure_intro trivial
  ownE_union h := Slots.enF_union h ▸ ownOf_op
  ownE_disjoint := ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono Slots.disjoint_of_valid_enF
  ownD_exclusive := ownOf_op.2.trans <| ownOf_valid.trans <| pure_elim' fun hv => by
    rw [Slots.single_op, Slots.single_valid_iff] at hv
    exact (Cell.not_valid_dis_op_dis hv).elim
  pend_congr h := Slots.pendF_congr h ▸ .rfl
  pend_union h := Slots.pendF_union h ▸ ownOf_op
  pend_tag hk :=
    ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono (Slots.mem_of_valid_pendF_op_tag hk)
  pend_alloc {S A k c} hk hA _ := by
    rw [Slots.pendF_eq_op_single hk hA]
    refine ownOf_op.1.trans <| (sep_mono_right ?_).trans bupd_frame_left
    refine (ownOf_update (Slots.single_update (Cell.fresh_update_tag c))).trans (bupd_mono ?_)
    rw [← Slots.single_op]
    exact ownOf_op.1

end Instance

/-! ## Adequacy -/

section Adequacy
variable [UCMRA B]

/-- The initial world of a run over the domain `S`: the base `b`, every name of `S` unregistered,
and the enabled tokens of all of `S`. -/
def initW (b : B) (S : NSet Nat) : FlatWorld B K :=
  (b, unit) • ((unit, Slots.pendF S NSet.empty) • (unit, Slots.enF S))

theorem initW_valid {b : B} {S : NSet Nat} (hb : ✓ b) : ✓ (initW b S : FlatWorld B K) := by
  refine ⟨?_, ?_⟩
  · change ✓ (b • (unit • unit))
    rwa [unit_left_id, unit_right_id]
  · change ✓ (unit • (Slots.pendF S NSet.empty • Slots.enF S) : Slots K)
    rw [unit_left_id]
    intro i
    change ✓ ((Slots.pendF S NSet.empty : Slots K) i • (Slots.enF S : Slots K) i)
    rw [Slots.pendF_apply, Slots.enF_apply]
    by_cases hS : S i
    · rw [ite_eq_left ⟨hS, id⟩, ite_eq_left hS]
      exact Cell.fresh_op_en_valid
    · rw [ite_eq_right (fun h => hS h.1), ite_eq_right hS, unit_left_id]
      exact unit_valid

theorem initial_ownB {b : B} {S : NSet Nat} (hb : ✓ b) : Initial S (ownB b : FlatProp B K) :=
  ⟨initW b S,
    ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩⟩

theorem fupd_soundness_mask {S E : NSet Nat} {d : K → FlatProp B K} {b : B} (hb : ✓ b)
    {φ : Prop} (h : ownB b ⊢ fupd S d S E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds (initial_ownB hb) h

theorem fupd_soundness {S : NSet Nat} {d : K → FlatProp B K} {b : B} (hb : ✓ b) {φ : Prop}
    (h : ownB b ⊢ fupd S d S S iprop(⌜φ⌝)) : φ :=
  fupd_soundness_mask hb h

end Adequacy

end Flat
end NoStepIndex

end

end
