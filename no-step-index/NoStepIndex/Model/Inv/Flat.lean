import NoStepIndex.Model.Inv.Slots
import NoStepIndex.Model.Inv.Invariants
import NoStepIndex.Model.Inv.Soundness

/-! # Invariants on a flat world

A model of the registry interface (`Model/Inv/Registry.lean`) with no tower of ranks.
The world is `FlatWorld B K = B × Slots K`, for any unital resource algebra `B`, the base
(a heap, for instance), and any type `K` of labels: the base and the slots of the registry
(`Model/Inv/Slots.lean`), a cell for every natural number. The propositions
are the upward-closed predicates on the world, `FlatProp B K = Pred (FlatWorld B K)`.

* `ownB b` and `ownR x` own a base resource and a family of cells. They compose, are valid and
  update separately (`ownB_op`, `ownB_valid`, `ownB_update`, `ownR_op`, `ownR_valid`,
  `ownR_update`).
* `instRegistry`: the registry `Registry (FlatProp B K) Nat K`. A name admits every label, and
  every atom owns slots: one cell (`Slots.single`), the enabled tokens of a mask (`Slots.enF`),
  the unregistered cells of a domain (`Slots.pendF`). All eleven laws hold.
* `fupd_soundness_mask`: a pure fact proved under a masked update over the domain `S`, from the
  full mask `S`, from ownership of a valid base, is true. The initial world (`initW`) has the
  base, and every name of `S` unregistered and enabled.

No carrier depends on another carrier: `B` and `K` are given before the world, and the world
before its propositions. The decoder `d : K → FlatProp B K` is not part of the model. It is a
parameter of world satisfaction, chosen after the world and free to mention the atoms of the
registry, so the invariant rules (`inv_alloc`, `inv_acc`) and adequacy hold at every decoder.

What this gives up next to the tower (`Model/InvTower/Registry.lean`) is native
storage. Labels are first-order: `K` is given before the propositions and does not contain them,
and an invariant holds only what the decoder gives its label. So there is no storage of a
proposition chosen by a client: a proposition is stored only if the decoder already gives it to
some label. In the tower a label of rank `r` may be any proposition that fits at `r`, which it
decodes to (`storable_of_fits`). -/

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
variable [UCMRA B] {b b' : B} {x y : Slots K}

/-- Ownership of the base resource `b`, and nothing of the registry. -/
def ownB (b : B) : FlatProp B K := ownM (b, unit)

/-- Ownership of the cells `x`, and nothing of the base. -/
def ownR (x : Slots K) : FlatProp B K := ownM (unit, x)

/-- Ownership of a composition of base resources is the separating conjunction. -/
theorem ownB_op : (ownB (b • b') : FlatProp B K) ⊣⊢ ownB b ∗ ownB b' := by
  rw [ownB, ← unit_left_id (x := (unit : Slots K))]
  exact ownM_op (b, unit) (b', unit)

/-- An owned base resource is valid. -/
theorem ownB_valid : (ownB b : FlatProp B K) ⊢ ⌜✓ b⌝ :=
  (ownM_valid _).trans (pure_mono And.left)

/-- A frame-preserving update of the base. -/
theorem ownB_update (h : b ~~> b') : (ownB b : FlatProp B K) ⊢ |==> ownB b' :=
  bupd_ownM_update (Update.prod (b, unit) h Update.id)

/-- Ownership of a composition of cells is the separating conjunction. -/
theorem ownR_op : (ownR (x • y) : FlatProp B K) ⊣⊢ ownR x ∗ ownR y := by
  rw [ownR, ← unit_left_id (x := (unit : B))]
  exact ownM_op (unit, x) (unit, y)

/-- Owned cells are valid. -/
theorem ownR_valid : (ownR x : FlatProp B K) ⊢ ⌜✓ x⌝ :=
  (ownM_valid _).trans (pure_mono And.right)

/-- A frame-preserving update of the cells. -/
theorem ownR_update (h : x ~~> y) : (ownR x : FlatProp B K) ⊢ |==> ownR y :=
  bupd_ownM_update (Update.prod (unit, x) Update.id h)

/-- The unit of the registry is owned. -/
theorem ownR_unit : ⊢ (ownR (unit : Slots K) : FlatProp B K) := ownM_unit_emp.2

/-- Ownership of persistent cells is persistent. -/
instance ownR_persistent [CoreId x] : Persistent (ownR x : FlatProp B K) :=
  inferInstanceAs (Persistent (ownM ((unit, x) : FlatWorld B K)))

end Ownership

/-! ## The registry instance -/

section Instance
variable [UCMRA B]

/-- The registry of the flat world. A name admits every label, which is stored in its cell; the
enabled tokens, the disabled token and the unregistered cells are ownership of cells. -/
instance instRegistry : Registry (FlatProp B K) Nat K where
  tag i c := ownR (Slots.single i (Cell.tag c))
  admits _ _ := True
  ownE E := ownR (Slots.enF E)
  ownD i := ownR (Slots.single i Cell.dis)
  pend S A := ownR (Slots.pendF S A)
  tag_persistent _ _ := inferInstance
  tag_agree := ownR_op.2.trans <| ownR_valid.trans <| pure_mono fun hv => by
    rw [Slots.single_op, Slots.single_valid_iff] at hv
    exact Cell.tag_agree hv
  tag_admits := pure_intro trivial
  ownE_empty := Slots.enF_empty (K := K) ▸ ownR_unit
  ownE_union h := Slots.enF_union h ▸ ownR_op
  ownE_disjoint := ownR_op.2.trans <| ownR_valid.trans <| pure_mono Slots.disjoint_of_valid_enF
  ownD_exclusive := ownR_op.2.trans <| ownR_valid.trans <| pure_elim' fun hv => by
    rw [Slots.single_op, Slots.single_valid_iff] at hv
    exact (Cell.not_valid_dis_op_dis hv).elim
  pend_congr h := Slots.pendF_congr h ▸ .rfl
  pend_union h := Slots.pendF_union h ▸ ownR_op
  pend_tag hk :=
    ownR_op.2.trans <| ownR_valid.trans <| pure_mono (Slots.mem_of_valid_pendF_op_tag hk)
  pend_alloc {S A k c} hk hA _ := by
    rw [Slots.pendF_eq_op_single hk hA]
    refine ownR_op.1.trans <| (sep_mono_right ?_).trans bupd_frame_left
    refine (ownR_update (Slots.single_update (Cell.fresh_update_tag c))).trans (bupd_mono ?_)
    rw [← Slots.single_op]
    exact ownR_op.1

end Instance

/-! ## Adequacy -/

section Adequacy
variable [UCMRA B]

/-- The initial world of a run over the domain `S`: the base `b`, every name of `S` unregistered,
and the enabled tokens of all of `S`. -/
def initW (b : B) (S : NSet Nat) : FlatWorld B K :=
  (b, unit) • ((unit, Slots.pendF S NSet.empty) • (unit, Slots.enF S))

/-- The initial world is valid if its base is. -/
theorem initW_valid {b : B} {S : NSet Nat} (hb : ✓ b) : ✓ (initW b S : FlatWorld B K) := by
  refine ⟨?_, ?_⟩
  · show ✓ (b • (unit • unit))
    rwa [unit_left_id, unit_right_id]
  · show ✓ (unit • (Slots.pendF S NSet.empty • Slots.enF S) : Slots K)
    rw [unit_left_id]
    intro i
    show ✓ ((Slots.pendF S NSet.empty : Slots K) i • (Slots.enF S : Slots K) i)
    rw [Slots.pendF_apply, Slots.enF_apply]
    by_cases hS : S i
    · rw [ite_eq_left ⟨hS, id⟩, ite_eq_left hS]
      exact Cell.fresh_op_en_valid
    · rw [ite_eq_right (fun h => hS h.1), ite_eq_right hS, unit_left_id]
      exact unit_valid

/-- The initial world satisfies ownership of its base, the unregistered cells and the enabled
tokens of the whole domain. -/
theorem initW_holds {b : B} {S : NSet Nat} (hb : ✓ b) :
    (iprop(ownB b ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) :
      FlatProp B K).holds (initW b S) :=
  ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩

/-- **Adequacy of masked updates**, at any decoder and ending at any mask: a pure fact proved
under a masked update over the domain `S`, from the full mask `S`, from ownership of a valid base,
is true. -/
theorem fupd_soundness_mask {S E : NSet Nat} {d : K → FlatProp B K} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownB b ⊢ fupd S d S E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds ⟨_, initW_holds hb⟩ h

end Adequacy

end Flat
end NoStepIndex

end
