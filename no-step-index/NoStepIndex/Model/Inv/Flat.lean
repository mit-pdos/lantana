module

public import NoStepIndex.Model.Inv.Cell
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Plain

/-! # Invariants on a flat world

A model of the registry interface (`NoStepIndex/Model/Inv/Registry.lean`) with no tower of ranks.
The world is `FlatWorld B K = B × (Nat → Cell K)`, for any unital resource algebra `B`, the base
(a heap, for instance), and any type `K` of labels: the base and, for every natural number, the
registry cell (`NoStepIndex/Model/Inv/Cell.lean`) of the invariant of that name. The propositions
are the upward-closed predicates on the world, `FlatProp B K = Pred (FlatWorld B K)`.

* `ownB b` and `ownR x` own a base resource and a family of cells. They compose, are valid,
  update and are persistent separately (`ownB_op`, `ownB_valid`, `ownB_update`, `ownR_op`,
  `ownR_valid`, `ownR_update`).
* `instRegistry`: the registry `Registry (FlatProp B K) Nat K`. A name admits every label, and
  every atom owns cells: one cell (`single`), the enabled tokens of a mask (`enF`), the
  unregistered cells of a domain (`pendF`). All eleven laws hold.
* `fupd_soundness_mask`: a pure fact proved under a masked update over the domain `S`, from the
  full mask `S`, from ownership of a valid base, is true. The initial world (`initW`) has the
  base, and every name of `S` unregistered and enabled.

No carrier depends on another carrier: `B` and `K` are given before the world, and the world
before its propositions. The decoder `d : K → FlatProp B K` is not part of the model. It is a
parameter of world satisfaction, chosen after the world and free to mention the atoms of the
registry, so the invariant rules (`inv_alloc`, `inv_acc`) and adequacy hold at every decoder.

What this gives up next to the tower (`NoStepIndex/Model/InvTower/Registry.lean`) is native
storage. Labels are first-order: `K` is given before the propositions and does not contain them,
and an invariant holds only what the decoder gives its label. So there is no storage of a
proposition chosen by a client: a proposition is stored only if the decoder already gives it to
some label. In the tower a label of rank `r` may be any proposition that fits at `r`, which it
decodes to (`storable_of_fits`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Flat
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe u v

/-- The registry: a cell for every name, a natural number. -/
abbrev Slots (K : Type v) : Type v := Nat → Cell K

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

/-- The unit of the base is owned. -/
theorem ownB_unit : ⊢ (ownB (unit : B) : FlatProp B K) := ownM_unit_emp.2

/-- Ownership of a persistent base resource is persistent. -/
instance ownB_persistent [CoreId b] : Persistent (ownB b : FlatProp B K) :=
  inferInstanceAs (Persistent (ownM ((b, unit) : FlatWorld B K)))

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

/-! ## One cell -/

section Single

/-- The registry whose only cell is `x`, at the name `i`. -/
def single (i : Nat) (x : Cell K) : Slots K := fun j => if j = i then x else unit

variable {i j : Nat} {x y : Cell K}

/-- The cell at its own name. -/
@[simp] theorem single_self (i : Nat) (x : Cell K) : single i x i = x := ite_eq_left rfl

/-- The unit at every other name. -/
theorem single_of_ne (h : j ≠ i) (x : Cell K) : single i x j = unit := ite_eq_right h

/-- One cell at one name composes as the cell does. -/
theorem single_op (i : Nat) (x y : Cell K) : single i x • single i y = single i (x • y) := by
  funext j
  change single i x j • single i y j = single i (x • y) j
  by_cases hj : j = i
  · subst hj; simp only [single_self]
  · rw [single_of_ne hj, single_of_ne hj, single_of_ne hj]; exact unit_left_id

/-- One cell is valid if and only if the cell is. -/
theorem single_valid_iff : ✓ single i x ↔ ✓ x := by
  refine ⟨fun h => single_self i x ▸ h i, fun hx j => ?_⟩
  by_cases hj : j = i
  · subst hj; rw [single_self]; exact hx
  · rw [single_of_ne hj]; exact unit_valid

/-- One persistent cell is persistent. -/
instance single_coreId (i : Nat) (x : Cell K) [CoreId x] : CoreId (single i x) where
  core_id := by
    rw [ORA.pcore_eq_core]
    refine congrArg some (funext fun j => ?_)
    change core (single i x j) = single i x j
    by_cases hj : j = i
    · subst hj; rw [single_self]; exact core_eqv_self x
    · rw [single_of_ne hj]; exact ORA.core_eqv_self _

/-- An update of one cell. -/
theorem single_update (h : x ~~> y) : single i x ~~> single i y := by
  refine Update.total.mpr fun n z hz j => ?_
  have hj : ✓{n} (single i x j • z j) := hz j
  change ✓{n} (single i y j • z j)
  by_cases e : j = i
  · subst e
    rw [single_self] at hj ⊢
    exact Update.total.mp h n _ hj
  · rwa [single_of_ne e] at hj ⊢

end Single

/-! ## The families of the registry -/

section Families

open Classical in
/-- The enabled tokens of the names in `E`. -/
def enF (E : NSet Nat) : Slots K := fun i => if E i then Cell.en else unit

open Classical in
/-- Every name of `S` outside `A` is unregistered. -/
def pendF (S A : NSet Nat) : Slots K := fun i => if S i ∧ ¬ A i then Cell.fresh else unit

variable {E₁ E₂ S T A A' : NSet Nat} {i : Nat}

open Classical in
/-- The enabled tokens of `E` at one name. -/
theorem enF_apply (E : NSet Nat) (i : Nat) :
    (enF E : Slots K) i = if E i then Cell.en else unit := rfl

open Classical in
/-- The unregistered cells of `S` outside `A` at one name. -/
theorem pendF_apply (S A : NSet Nat) (i : Nat) :
    (pendF S A : Slots K) i = if S i ∧ ¬ A i then Cell.fresh else unit := rfl

/-- No enabled token is the unit. -/
theorem enF_empty : (enF NSet.empty : Slots K) = unit :=
  funext fun _ => ite_eq_right id

/-- The enabled tokens of a disjoint union compose. -/
theorem enF_union (h : NSet.Disjoint E₁ E₂) :
    (enF (NSet.union E₁ E₂) : Slots K) = enF E₁ • enF E₂ := by
  funext i
  change enF (NSet.union E₁ E₂) i = (enF E₁ i • enF E₂ i : Cell K)
  rw [enF_apply, enF_apply, enF_apply]
  by_cases h₁ : E₁ i <;> by_cases h₂ : E₂ i
  · exact (h _ h₁ h₂).elim
  all_goals simp [NSet.union, h₁, h₂, unit_left_id, unit_right_id]

/-- Valid enabled tokens are disjoint. -/
theorem disjoint_of_valid_enF (hv : ✓ (enF E₁ • enF E₂ : Slots K)) : NSet.Disjoint E₁ E₂ :=
  fun k h₁ h₂ => by
    have : ✓ ((enF E₁ : Slots K) k • enF E₂ k) := hv k
    rw [enF_apply, enF_apply, ite_eq_left h₁, ite_eq_left h₂] at this
    exact Cell.not_valid_en_op_en this

/-- `pendF S A` only depends on `A` inside `S`. -/
theorem pendF_congr (h : ∀ k, S k → (A k ↔ A' k)) : (pendF S A : Slots K) = pendF S A' := by
  funext i
  rw [pendF_apply, pendF_apply]
  by_cases hS : S i
  · rw [h _ hS]
  · rw [ite_eq_right (fun h => hS h.1), ite_eq_right (fun h => hS h.1)]

/-- The unregistered cells of a disjoint union of domains compose. -/
theorem pendF_union (h : NSet.Disjoint S T) :
    (pendF (NSet.union S T) A : Slots K) = pendF S A • pendF T A := by
  funext i
  change pendF (NSet.union S T) A i = (pendF S A i • pendF T A i : Cell K)
  rw [pendF_apply, pendF_apply, pendF_apply]
  by_cases h₁ : S i <;> by_cases h₂ : T i
  · exact (h _ h₁ h₂).elim
  all_goals by_cases hA : A i <;> simp [NSet.union, h₁, h₂, hA, unit_left_id, unit_right_id]

/-- A name of the domain that carries a label is not unregistered. -/
theorem mem_of_valid_pendF_op_tag {c : K} (hS : S i)
    (hv : ✓ (pendF S A • single i (Cell.tag c))) : A i := by
  refine Classical.byContradiction fun hA => ?_
  have : ✓ ((pendF S A : Slots K) i • single i (Cell.tag c) i) := hv i
  rw [pendF_apply, single_self, ite_eq_left ⟨hS, hA⟩] at this
  exact Cell.not_valid_fresh_op_tag c this

/-- An unregistered name of the domain splits off its own fresh cell. -/
theorem pendF_eq_op_single (hS : S i) (hA : ¬ A i) :
    (pendF S A : Slots K) = pendF S (NSet.union A (NSet.single i)) • single i Cell.fresh := by
  funext j
  change (pendF S A : Slots K) j = pendF S (NSet.union A (NSet.single i)) j •
    single i Cell.fresh j
  rw [pendF_apply, pendF_apply]
  by_cases hj : j = i
  · subst hj
    rw [single_self, ite_eq_left ⟨hS, hA⟩, ite_eq_right (fun h => h.2 (Or.inr rfl)),
      unit_left_id]
  · rw [single_of_ne hj, unit_right_id]
    congr 1
    exact propext (and_congr_right fun _ => not_congr ⟨Or.inl, fun h => h.resolve_right hj⟩)

end Families

/-! ## The registry instance -/

section Instance
variable [UCMRA B]

/-- The registry of the flat world. A name admits every label, which is stored in its cell; the
enabled tokens, the disabled token and the unregistered cells are ownership of cells. -/
instance instRegistry : Registry (FlatProp B K) Nat K where
  tag i c := ownR (single i (Cell.tag c))
  admits _ _ := True
  ownE E := ownR (enF E)
  ownD i := ownR (single i Cell.dis)
  pend S A := ownR (pendF S A)
  tag_persistent _ _ := inferInstance
  tag_agree := ownR_op.2.trans <| ownR_valid.trans <| pure_mono fun hv => by
    rw [single_op, single_valid_iff] at hv
    exact Cell.tag_agree hv
  tag_admits := pure_intro trivial
  ownE_empty := enF_empty (K := K) ▸ ownR_unit
  ownE_union h := enF_union h ▸ ownR_op
  ownE_disjoint := ownR_op.2.trans <| ownR_valid.trans <| pure_mono disjoint_of_valid_enF
  ownD_exclusive := ownR_op.2.trans <| ownR_valid.trans <| pure_elim' fun hv => by
    rw [single_op, single_valid_iff] at hv
    exact (Cell.not_valid_dis_op_dis hv).elim
  pend_congr h := pendF_congr h ▸ .rfl
  pend_union h := pendF_union h ▸ ownR_op
  pend_tag hk := ownR_op.2.trans <| ownR_valid.trans <| pure_mono (mem_of_valid_pendF_op_tag hk)
  pend_alloc {S A k c} hk hA _ := by
    rw [pendF_eq_op_single hk hA]
    refine ownR_op.1.trans <| (sep_mono_right ?_).trans bupd_frame_left
    refine (ownR_update (single_update (Cell.fresh_update_tag c))).trans (bupd_mono ?_)
    rw [← single_op]
    exact ownR_op.1

end Instance

/-! ## Adequacy -/

section Adequacy
variable [UCMRA B]

/-- The initial world of a run over the domain `S`: the base `b`, every name of `S` unregistered,
and the enabled tokens of all of `S`. -/
def initW (b : B) (S : NSet Nat) : FlatWorld B K :=
  (b, unit) • ((unit, pendF S NSet.empty) • (unit, enF S))

/-- The initial world is valid if its base is. -/
theorem initW_valid {b : B} {S : NSet Nat} (hb : ✓ b) : ✓ (initW b S : FlatWorld B K) := by
  refine ⟨?_, ?_⟩
  · change ✓ (b • (unit • unit))
    rwa [unit_left_id, unit_right_id]
  · change ✓ (unit • (pendF S NSet.empty • enF S) : Slots K)
    rw [unit_left_id]
    intro i
    change ✓ ((pendF S NSet.empty : Slots K) i • (enF S : Slots K) i)
    rw [pendF_apply, enF_apply]
    by_cases hS : S i
    · rw [ite_eq_left ⟨hS, id⟩, ite_eq_left hS]
      exact ⟨trivial, trivial, trivial⟩
    · rw [ite_eq_right (fun h => hS h.1), ite_eq_right hS, unit_left_id]
      exact unit_valid

/-- The initial world satisfies ownership of its base, the unregistered cells and the enabled
tokens of the whole domain. -/
theorem initW_holds {b : B} {S : NSet Nat} (hb : ✓ b) :
    (iprop(ownB b ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) :
      FlatProp B K).holds (initW b S) :=
  ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩

/-- The initial world satisfies ownership of its base, world satisfaction at any decoder with no
name registered, and the enabled tokens of the whole domain. -/
theorem initW_holds_wsat {b : B} {S : NSet Nat} {d : K → FlatProp B K} (hb : ✓ b) :
    (iprop(ownB b ∗ wsat S d ∗ Registry.ownE S) : FlatProp B K).holds (initW b S) :=
  entails_iff.mp (sep_mono_right (sep_mono_left wsat_of_pend)) _ (initW_holds hb)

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

end
