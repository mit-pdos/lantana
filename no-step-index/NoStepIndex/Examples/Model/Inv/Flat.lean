module

public import NoStepIndex.Model.Inv.Cells
public import NoStepIndex.Model.Inv.Soundness

/-! # Invariants on a flat world

An example model of the registry interface, the case of Iris's world satisfaction: one registry
for all cells, with no rank. Its cells are its names (`name := id`), as in Iris, where a mask is a
set of the names of the invariants themselves. It shows that knowledge needs no rank: the callback
of `Examples/ProgramLogic/Foundations/CallbackFlat.lean` runs on it. The world `FlatWorld B K` is
a base `B` (a heap, for instance) and the cells of a registry over a type `K` of labels given
beforehand; its propositions are `Pred (FlatWorld B K)`. Every atom of the registry owns cells and
a cell admits every label (`instRegistry`); ownership of a valid base is the premise of adequacy
(`initial_ownBase`), and adequacy is from the full mask `NSet.univ` (`fupd_soundness`). The
decoder is a parameter of world satisfaction, so the invariant rules and adequacy hold at every
decoder. Labels are data of a type given beforehand, so an invariant holds what the decoder reads
from a label, and no decoder reads every proposition of its own world
(`Examples/Model/Limits/FlatDecoder.lean`; `docs/two-foundations.md` §3, "What it cannot do"). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Inv.Flat
open Iris Iris.BI ORA Pred Iris.Std.LawfulSet
open ORA (core pcore unit)

universe u v

/-- The flat world: a base resource and the registry. -/
abbrev FlatWorld (B : Type u) (K : Type v) : Type (max u v) := B × Cells K

/-- The propositions of the flat world: upward-closed predicates on it. -/
abbrev FlatProp (B : Type u) (K : Type v) [UCMRA B] : Type (max u v) := Pred (FlatWorld B K)

variable {B : Type u} {K : Type v}

/-! ## Ownership of the base and of the registry -/

section Ownership
variable [UCMRA B]

/-- Ownership of the base resource `b`, and nothing of the registry. -/
abbrev ownBase (b : B) : FlatProp B K := ownOf Component.left b

/-- Ownership of the cells `x`, and nothing of the base. -/
abbrev ownR (x : Cells K) : FlatProp B K := ownOf Component.right x

end Ownership

/-! ## The registry instance -/

section Instance
variable [UCMRA B]

/-- The registry of the flat world: a cell is its own name and admits every label, and every atom
owns cells. -/
instance instRegistry : Registry (FlatProp B K) Nat Nat K where
  name := id
  tag k c := ownR (Cells.single k (Cell.tag c))
  admits _ _ := True
  ownE E := ownR (Cells.en E)
  ownD k := ownR (Cells.single k Cell.dis)
  pend S A := ownR (Cells.pend S A)
  tag_persistent _ _ := inferInstance
  tag_agree := ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun hv => by
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact Cell.tag_agree hv
  tag_admits := pure_intro trivial
  ownE_union h := Cells.en_union h ▸ ownOf_op
  ownE_disjoint := ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono Cells.disjoint_of_valid_en
  ownD_exclusive := ownOf_op.2.trans <| ownOf_valid.trans <| pure_elim' fun hv => by
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact (Cell.not_valid_dis_op_dis hv).elim
  pend_congr h := Cells.pend_congr h ▸ .rfl
  pend_union h := Cells.pend_union h ▸ ownOf_op
  pend_tag hk :=
    ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono (Cells.mem_of_valid_pend_op_tag hk)
  pend_alloc {S A k c} hk hA _ := by
    rw [Cells.pend_eq_op_single hk hA]
    refine ownOf_op.1.trans <| (sep_mono_right ?_).trans bupd_frame_left
    refine (ownOf_update (discreteFunSingleton_update (β := fun _ => Cell K)
      (Cell.fresh_update_tag c))).trans (bupd_mono ?_)
    rw [← discreteFunSingleton_op_eq]
    exact ownOf_op.1

end Instance

/-! ## Adequacy -/

section Adequacy
variable [UCMRA B]

/-- The initial world of a run over the domain `S`: the base `b`, every cell of `S` unregistered,
and the enabled tokens of every name. -/
def initW (b : B) (S : NSet Nat) : FlatWorld B K :=
  (b, unit) • ((unit, Cells.pend S ∅) • (unit, Cells.en NSet.univ))

theorem initW_valid {b : B} {S : NSet Nat} (hb : ✓ b) : ✓ (initW b S : FlatWorld B K) := by
  refine ⟨?_, ?_⟩
  · change ✓ (b • (unit • unit))
    rwa [unit_left_id, unit_right_id]
  · change ✓ (unit • (Cells.pend S ∅ • Cells.en NSet.univ) : Cells K)
    rw [unit_left_id]
    intro i
    change ✓ ((Cells.pend S ∅ : Cells K) i • (Cells.en NSet.univ : Cells K) i)
    rw [Cells.pend_apply, Cells.en_apply, ite_eq_left (NSet.mem_univ i)]
    by_cases hS : i ∈ S
    · rw [ite_eq_left ⟨hS, mem_empty⟩]
      exact Cell.fresh_op_en_valid
    · rw [ite_eq_right (fun h => hS h.1), unit_left_id]
      exact valid_op_right _ _ Cell.fresh_op_en_valid

theorem initial_ownBase {b : B} {S : NSet Nat} (hb : ✓ b) : Initial S (ownBase b : FlatProp B K) :=
  ⟨initW b S,
    ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩⟩

theorem fupd_soundness_mask {S E : NSet Nat} {d : K → FlatProp B K} {b : B} (hb : ✓ b)
    {φ : Prop} (h : ownBase b ⊢ fupd S d NSet.univ E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds (initial_ownBase hb) (bupd_exists_intro_trans d h)

/-- Adequacy of masked updates on the flat world: a pure fact proved under a masked update over
`S` from the full mask, from the ownership of a valid base, is true. -/
theorem fupd_soundness {S : NSet Nat} {d : K → FlatProp B K} {b : B} (hb : ✓ b) {φ : Prop}
    (h : ownBase b ⊢ fupd S d NSet.univ NSet.univ iprop(⌜φ⌝)) : φ :=
  fupd_soundness_mask hb h

end Adequacy

end Inv.Flat
end NoStepIndex

end
