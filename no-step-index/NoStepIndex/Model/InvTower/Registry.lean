module

public import NoStepIndex.Model.Inv.Cells
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Soundness
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Ghost.In
public import NoStepIndex.Model.Ghost.Labels
public import NoStepIndex.Model.InvTower.Bound

/-! # The registry of invariants, as ghost state of the tower

The model of the registry interface (`Model/Inv/Registry.lean`) in the tower (`instRegistry`),
through which the invariant library and the program logic apply there. A world has it when the
ghost state of invariants is a component (`InvIn GF U`): at every rank, the cells of a registry
over the labels of that rank (`RegF`). The cells are `IName I = I × Name`, each guarded by its
name (`Prod.snd`), and the labels `Label I B GF U`; a cell admits the labels of its own rank.
Every atom owns that ghost state: a tag and a disabled token are kept at the rank of their cell,
the unregistered cells of a domain own a family at all ranks at once (`pendAt`), and the enabled
token of a name is kept once, at the rank zero, so that a mask fits at every rank above zero
(`fits_ownE`). All ten laws hold with no condition on the rest of the world. The last section is
the model half of adequacy at the full mask (`fupd_soundness`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred Iris.Std.LawfulSet
open ORA (core pcore unit)

universe w u v

/-- The ghost state of the invariants of one rank, for the labels `K`: a cell for every name. -/
abbrev RegF (K : Type w) : Type w := Cells K

/-! ## The unregistered cells -/

/-- The names of the cells of `S` of rank `r`. -/
def namesAt {I : Type u} (S : NSet (IName I)) (r : I) : NSet Name := fun i => (r, i) ∈ S

theorem mem_namesAt {I : Type u} {S : NSet (IName I)} {r : I} {i : Name} :
    i ∈ namesAt S r ↔ (r, i) ∈ S :=
  .rfl

section Families
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF U : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- Every cell of `S` outside `A` is unregistered, at the rank `r`. -/
def pendAt (S A : NSet (IName I)) (r : I) : RegF (LabelAt B GF U r) :=
  Cells.pend (namesAt S r) (namesAt A r)

variable {S S' A A' : NSet (IName I)} {r : I} {i : Name}

theorem pendAt_congr (h : ∀ k ∈ S, k ∈ A ↔ k ∈ A') :
    (pendAt S A : (r : I) → RegF (LabelAt B GF U r)) = pendAt S A' :=
  funext fun _ => Cells.pend_congr fun _ hS => h _ hS

theorem pendAt_union (h : S ## S') :
    (pendAt (S ∪ S') A : (r : I) → RegF (LabelAt B GF U r)) =
      fun r => (pendAt S A r : RegF (LabelAt B GF U r)) • pendAt S' A r :=
  funext fun _ => Cells.pend_union fun _ => h _

theorem pendAt_eq_op_single (hS : (r, i) ∈ S) (hA : (r, i) ∉ A) :
    (pendAt S A r : RegF (LabelAt B GF U r)) =
      (pendAt S (A ∪ {(r, i)}) r : RegF (LabelAt B GF U r)) • Cells.single i Cell.fresh := by
  unfold pendAt
  rw [Cells.pend_eq_op_single (S := namesAt S r) (A := namesAt A r) hS hA]
  congr 1
  exact Cells.pend_congr fun _ _ => by
    simp only [mem_namesAt, mem_union, mem_singleton, Prod.ext_iff, true_and]

theorem pendAt_apply_fresh (hS : (r, i) ∈ S) (hA : (r, i) ∉ A) :
    (pendAt S A r : RegF (LabelAt B GF U r)) i = Cell.fresh :=
  ite_eq_left ⟨hS, hA⟩

theorem pendAt_of_ne {s : I} (hs : s ≠ r) :
    (pendAt S A s : RegF (LabelAt B GF U s)) = pendAt S (A ∪ {(r, i)}) s :=
  Cells.pend_congr fun _ _ => by
    simp only [mem_namesAt, mem_union, mem_singleton, Prod.ext_iff, hs, false_and, or_false]

end Families

/-! ## The registry instance -/

/-- The world has the ghost state of invariants, over the labels of the family `U`. The family
is determined by the world: a world has one registry of invariants. -/
class InvIn (GF : Type w → Type w) [∀ X, UCMRA (GF X)] (U : outParam (Type w → Type w)) where
  /-- The ghost state of invariants is a component of the ghost state of the world. -/
  [toGhostIn : GhostIn (Over U RegF) GF]

attribute [instance_reducible, instance] InvIn.toGhostIn

namespace InvIn

variable {U F₁ F₂ : Type w → Type w} [∀ X, UCMRA (F₁ X)] [∀ X, UCMRA (F₂ X)]

/-- A world whose only ghost state is the registry has invariants. -/
instance refl : InvIn (Over U RegF) U := {}

/-- A product has invariants when its left factor has. -/
instance left [InvIn F₁ U] : InvIn (GProd F₁ F₂) U := {}

/-- A product has invariants when its right factor has. -/
instance right [InvIn F₂ U] : InvIn (GProd F₁ F₂) U := {}

end InvIn

section Instance
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- Name `i` of rank `r` is registered with the label `x`. -/
def tagAt (r : I) (i : Name) (x : LabelAt B GF U r) : IProp I B GF :=
  ownIn (F := Over U RegF) r (Cells.single i (Cell.tag x))

/-- The point world of the label `x` of the name `i` of rank `r`. -/
def World.tagPoint (r : I) (i : Name) (x : LabelAt B GF U r) : World I B GF :=
  World.point r (Component.inj (Cells.single i (Cell.tag x)))

theorem tagAt_holds_point {r : I} {i : Name} {x : LabelAt B GF U r} :
    (tagAt r i x).holds (World.tagPoint r i x) :=
  ownOf_holds_inj ((discreteFunSingleton_valid_iff _).2 (Cell.tag_valid x))

theorem tagAt_not_holds_unit {r : I} {i : Name} {x : LabelAt B GF U r} :
    ¬(tagAt r i x).holds (unit : World I B GF) := fun h => by
  have h₂ := ord_unit_of_ownOf_holds h i
  simp only [discreteFunSingleton_self] at h₂
  exact Cell.not_tag_ord_unit x h₂

theorem tagAt_not_holds_sect {r : I} {i : Name} {x : LabelAt B GF U r} {u : WorldBelow B GF r} :
    ¬(tagAt r i x).holds (sect r u) := fun hw => by
  have h₂ := ord_unit_of_ownIn_holds_sect hw i
  simp only [discreteFunSingleton_self] at h₂
  exact Cell.not_tag_ord_unit x h₂

theorem eq_of_tagAt_holds_point {r : I} {i j : Name} {x y : LabelAt B GF U r}
    (h : (tagAt r j x).holds (World.tagPoint r i y)) : j = i ∧ x = y := by
  have h₂ := ord_of_ownOf_holds h j
  simp only [discreteFunSingleton_self] at h₂
  by_cases hj : j = i
  · subst hj
    simp only [discreteFunSingleton_self] at h₂
    exact ⟨rfl, Cell.eq_of_tag_inc_tag (OrdInc.ord_inc h₂)⟩
  · simp only [discreteFunSingleton_of_ne _ (Ne.symm hj)] at h₂
    exact (Cell.not_tag_ord_unit x h₂).elim

/-- The disabled token of the cell `(r, i)`. -/
def disAt (r : I) (i : Name) : IProp I B GF :=
  ownIn (F := Over U RegF) r (Cells.single i (Cell.dis : Cell (LabelAt B GF U r)))

instance tagAt_persistent (r : I) (i : Name) (x : LabelAt B GF U r) :
    Persistent (tagAt r i x : IProp I B GF) := by
  unfold tagAt; infer_instance

theorem tagAt_agree {r : I} {i : Name} {x y : LabelAt B GF U r} :
    (tagAt r i x ∗ tagAt r i y : IProp I B GF) ⊢ ⌜x = y⌝ :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun hv => by
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact Cell.tag_agree hv

/-- The registry of the tower. The cell `(r, i)` is guarded by the name `i` and takes a label of
its own rank `r`; the enabled token of the name `i` is kept in the cell `(Rank.zero, i)`. -/
instance instRegistry : Registry (IProp I B GF) (IName I) Name (Label I B GF U) where
  name := Prod.snd
  tag k c := iprop(⌜c.1 = k.1⌝ ∧ tagAt c.1 k.2 c.2)
  admits k c := c.1 = k.1
  ownE E := ownIn (F := Over U RegF) Rank.zero (Cells.en E)
  ownD k := disAt k.1 k.2
  pend S A := ownGhostIn (F := Over U RegF) (pendAt S A)
  tag_persistent _ _ := inferInstance
  tag_agree {k c c'} := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    obtain ⟨s', x'⟩ := c'
    iintro ⟨⟨%hs, H⟩, ⟨%hs', H'⟩⟩
    subst hs hs'
    ihave %h := tagAt_agree $$ [$H $H']
    ipureintro
    exact Sigma.ext rfl (heq_of_eq h)
  tag_admits := and_elim_l
  ownE_union h := by
    rw [Cells.en_union h]
    exact ownOf_op
  ownE_disjoint := ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono Cells.disjoint_of_valid_en
  ownD_exclusive := by
    refine ownOf_op.2.trans (ownOf_valid.trans (pure_elim' fun hv => ?_))
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact (Cell.not_valid_dis_op_dis hv).elim
  pend_congr h := by
    rw [pendAt_congr h]
  pend_union h := by
    rw [pendAt_union h]
    exact ownGhostIn_op _ _
  pend_tag {S A k c} hk := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    change iprop(ownGhostIn (F := Over U RegF) (pendAt S A) ∗ (⌜s = r⌝ ∧ tagAt s i x)) ⊢ _
    iintro ⟨Hp, %hs, Ht⟩
    subst hs
    ihave %hv := ownGhostIn_ownIn_valid (F := Over U RegF) (r := s)
      (a := Cells.single i (Cell.tag x)) $$ [$Hp Ht]
    · unfold tagAt; iexact Ht
    ipureintro
    exact Cells.mem_of_valid_pend_op_tag (A := namesAt A s) hk hv
  pend_alloc {S A k c} hk hA hadm := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    subst hadm
    change ownGhostIn (F := Over U RegF) (pendAt S A) ⊢ _
    iintro H
    icases (ownGhostIn_split (pendAt_eq_op_single hk hA)
      (fun s hs => pendAt_of_ne hs)).1 $$ H with ⟨Hp, Hf⟩
    have hup : (Cells.single i (Cell.fresh : Cell (LabelAt B GF U s))) ~~>
        (Cells.single i (Cell.tag x) : RegF (LabelAt B GF U s)) •
          (Cells.single i Cell.dis : RegF (LabelAt B GF U s)) := by
      rw [discreteFunSingleton_op_eq]
      exact discreteFunSingleton_update (Cell.fresh_update_tag x)
    imod ownOf_update hup $$ Hf with Ht
    icases ownOf_op.1 $$ Ht with ⟨Ht, Hd⟩
    imodintro
    iframe Hp
    isplitl [Ht]
    · isplit
      · ipureintro; rfl
      · unfold tagAt; iexact Ht
    · unfold disAt; iexact Hd

variable {r : I} {i : Name} {k : IName I} {c : Label I B GF U} {E : NSet Name}
  {S A : NSet (IName I)}

theorem name_eq : Registry.name (IProp I B GF) k = k.2 := rfl

theorem ownE_eq :
    Registry.ownE (PROP := IProp I B GF) E = ownIn (F := Over U RegF) Rank.zero (Cells.en E) :=
  rfl

theorem tag_eq :
    Registry.tag (PROP := IProp I B GF) k c = iprop(⌜c.1 = k.1⌝ ∧ tagAt c.1 k.2 c.2) := rfl

theorem tag_mk {x : LabelAt B GF U r} :
    Registry.tag (PROP := IProp I B GF) (r, i) ⟨r, x⟩ ⊣⊢ tagAt r i x :=
  ⟨and_elim_r, and_intro (pure_intro rfl) .rfl⟩

theorem admits_iff : Registry.admits (PROP := IProp I B GF) k c ↔ c.1 = k.1 := .rfl

/-! ## Where the atoms fit -/

theorem fits_tagAt {b : I} (h : r < b) (x : LabelAt B GF U r) :
    Fits b (tagAt r i x : IProp I B GF) :=
  fits_ownIn h _

/-- The enabled tokens of a mask fit at every rank above zero, whatever the mask. -/
theorem fits_ownE {b : I} (hb : Rank.zero < b) : Fits b (Registry.ownE E : IProp I B GF) :=
  fits_ownIn hb _

theorem fits_pend {b : I} (h : S ⊆ below (.rank b)) :
    Fits b (Registry.pend S A : IProp I B GF) :=
  fits_ownGhostIn fun s hs =>
    funext fun i => ite_eq_right fun hS => hs (mem_below_rank.1 (h (s, i) hS.1))

end Instance

/-! ## Adequacy: the model half -/

section Adequacy
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The initial resource of a run over the domain `S`: the base `b`, every cell of `S`
unregistered, and the enabled tokens of every name, at the rank zero. -/
def initW (b : B) (S : NSet (IName I)) : World I B GF :=
  World.base b • (World.ghostIn (F := Over U RegF) (pendAt S ∅) •
    World.point Rank.zero
      (Component.inj (Cells.en NSet.univ : RegF (LabelAt B GF U (Rank.zero : I)))))

theorem initW_valid {b : B} {S : NSet (IName I)} (hb : ✓ b) : ✓ (initW b S : World I B GF) := by
  classical
  let f : (s : I) → RegF (LabelAt B GF U s) := fun s =>
    pendAt S ∅ s • if s = Rank.zero then (Cells.en NSet.univ : RegF (LabelAt B GF U s)) else unit
  have hf : (World.ghostIn (F := Over U RegF) f : World I B GF) =
      (World.ghostIn (F := Over U RegF) (pendAt S ∅) • World.point Rank.zero
        (Component.inj (Cells.en NSet.univ : RegF (LabelAt B GF U (Rank.zero : I)))) :
          World I B GF) :=
    World.ghostIn_eq_op_point (by dsimp only [f]; rw [ite_eq_left rfl])
      (fun s hs => by dsimp only [f]; rw [ite_eq_right hs, unit_right_id])
  rw [initW, ← hf, World.base_op_ghostIn_valid_iff]
  refine ⟨hb, fun r i => ?_⟩
  have hp : ✓ ((pendAt S ∅ r : RegF (LabelAt B GF U r)) i •
      (Cell.en : Cell (LabelAt B GF U r))) := by
    rw [pendAt, Cells.pend_apply]
    by_cases hS : i ∈ namesAt S r
    · rw [ite_eq_left ⟨hS, fun h => mem_empty (mem_namesAt.1 h)⟩]
      exact Cell.fresh_op_en_valid
    · rw [ite_eq_right (fun h => hS h.1), unit_left_id]
      exact valid_op_right _ _ Cell.fresh_op_en_valid
  dsimp only [f]
  rw [DiscreteFun.op_apply]
  by_cases hr : r = Rank.zero
  · rw [ite_eq_left hr, Cells.en_apply, ite_eq_left (NSet.mem_univ i)]
    exact hp
  · rw [ite_eq_right hr, DiscreteFun.unit_apply, unit_right_id]
    exact valid_op_left hp

theorem initial_ownBase {b : B} {S : NSet (IName I)} (hb : ✓ b) :
    Initial S (ownBase b : IProp I B GF) :=
  ⟨initW b S,
    ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩⟩

theorem fupd_soundness_mask {S : NSet (IName I)} {E : NSet Name}
    {d : Label I B GF U → IProp I B GF} {b : B} (hb : ✓ b) {φ : Prop}
    (h : ownBase b ⊢ fupd S d NSet.univ E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds (initial_ownBase hb) (bupd_exists_intro_trans d h)

/-- Adequacy of masked updates: a pure fact proved under a masked update over `S` from the full
mask, from the ownership of a valid base, is true. -/
theorem fupd_soundness {S : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownBase b ⊢ fupd S d NSet.univ NSet.univ iprop(⌜φ⌝)) : φ :=
  fupd_soundness_mask hb h

end Adequacy

end NoStepIndex

end
