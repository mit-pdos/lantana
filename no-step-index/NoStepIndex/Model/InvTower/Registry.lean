module

public import NoStepIndex.Model.Inv.Cells
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Soundness
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Ghost.In
public import NoStepIndex.Model.Ghost.Labels

/-! # The registry of invariants, as ghost state of the tower

The model of the registry interface (`Model/Inv/Registry.lean`) in the tower (`instRegistry`),
through which the invariant library and the program logic apply there. A world has it when the
ghost state of invariants is a component (`InvIn GF U`): at every rank, the cells of a registry
over the labels of that rank (`RegF`). The names are `IName I = I × Name` and the labels
`Label I B GF U`; a name admits the labels of its own rank. Every atom owns that ghost state: a
tag is the label of a cell at the rank of its name, and the enabled tokens and the unregistered
cells own a family at all ranks at once (`enAt`, `pendAt`). All ten laws hold with no condition
on the rest of the world. The last section is the model half of adequacy (`fupd_soundness`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred Iris.Std.LawfulSet
open ORA (core pcore unit)

universe w u v

/-- Names local to a rank. -/
abbrev Name := Nat

/-- The ghost state of the invariants of one rank, for the labels `K`: the cells of a registry,
a cell for every name. -/
abbrev RegF (K : Type w) : Type w := Cells K

/-- An invariant name: a rank and a name local to that rank. -/
abbrev IName (I : Type u) : Type u := I × Name

/-- The local names of the names of `E` of rank `r`. -/
def localAt {I : Type u} (E : NSet (IName I)) (r : I) : NSet Name := fun i => (r, i) ∈ E

theorem mem_localAt {I : Type u} {E : NSet (IName I)} {r : I} {i : Name} :
    i ∈ localAt E r ↔ (r, i) ∈ E :=
  .rfl

section Below
variable {I : Type u} [Rank I]

/-- The names of rank below `b`. -/
def below (b : I) : NSet (IName I) := fun k => k.1 < b

theorem mem_below {b : I} {k : IName I} : k ∈ below b ↔ k.1 < b :=
  .rfl

theorem below_mono {b b' : I} (h : b ≤ b') : below b ⊆ below b' :=
  fun _ hk => Std.lt_of_lt_of_le hk h

end Below

/-! ## The families of the registry -/

section Families
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF U : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The enabled tokens of the names in `E`, at the rank `r`. -/
def enAt (E : NSet (IName I)) (r : I) : RegF (LabelAt B GF U r) := Cells.en (localAt E r)

/-- Every name of `S` outside `A` is unregistered, at the rank `r`. -/
def pendAt (S A : NSet (IName I)) (r : I) : RegF (LabelAt B GF U r) :=
  Cells.pend (localAt S r) (localAt A r)

variable {E₁ E₂ S S' A A' : NSet (IName I)} {r : I} {i : Name}

theorem enAt_union (h : E₁ ## E₂) :
    (enAt (E₁ ∪ E₂) : (r : I) → RegF (LabelAt B GF U r)) =
      fun r => (enAt E₁ r : RegF (LabelAt B GF U r)) • enAt E₂ r :=
  funext fun _ => Cells.en_union fun _ => h _

theorem disjoint_of_valid_enAt
    (hv : ∀ r, ✓ (enAt E₁ r • enAt E₂ r : RegF (LabelAt B GF U r))) : E₁ ## E₂ :=
  fun k => Cells.disjoint_of_valid_en (hv k.1) k.2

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
  rw [Cells.pend_eq_op_single (S := localAt S r) (A := localAt A r) hS hA]
  congr 1
  exact Cells.pend_congr fun _ _ => by
    simp only [mem_localAt, mem_union, mem_singleton, Prod.ext_iff, true_and]

theorem pendAt_of_ne {s : I} (hs : s ≠ r) :
    (pendAt S A s : RegF (LabelAt B GF U s)) = pendAt S (A ∪ {(r, i)}) s :=
  Cells.pend_congr fun _ _ => by
    simp only [mem_localAt, mem_union, mem_singleton, Prod.ext_iff, hs, false_and, or_false]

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

/-- The disabled token of the name `i` of rank `r`. -/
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

/-- The registry of the tower. A name `(r, i)` takes a label of its own rank `r`, which is
stored in the cell of `i` at rank `r`. -/
instance instRegistry : Registry (IProp I B GF) (IName I) (Label I B GF U) where
  tag k c := iprop(⌜c.1 = k.1⌝ ∧ tagAt c.1 k.2 c.2)
  admits k c := c.1 = k.1
  ownE E := ownGhostIn (F := Over U RegF) (enAt E)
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
    rw [enAt_union h]
    exact ownGhostIn_op _ _
  ownE_disjoint :=
    (ownGhostIn_op _ _).2.trans <|
      ownGhostIn_valid.trans <| pure_mono disjoint_of_valid_enAt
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
      (a := Cells.single i (Cell.tag x)) $$ [Hp Ht]
    · isplitl [Hp]
      · iexact Hp
      · unfold tagAt; iexact Ht
    ipureintro
    exact Cells.mem_of_valid_pend_op_tag (A := localAt A s) hk hv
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
    isplitl [Hp]
    · iexact Hp
    isplitl [Ht]
    · isplit
      · ipureintro; rfl
      · unfold tagAt; iexact Ht
    · unfold disAt; iexact Hd

variable {r : I} {i : Name} {k : IName I} {c : Label I B GF U} {E S A : NSet (IName I)}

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

theorem fits_ownE {b : I} (h : E ⊆ below b) : Fits b (Registry.ownE E : IProp I B GF) :=
  fits_ownGhostIn fun s hs =>
    funext fun i => ite_eq_right fun hE => hs (mem_below.1 (h (s, i) hE))

theorem fits_pend {b : I} (h : S ⊆ below b) : Fits b (Registry.pend S A : IProp I B GF) :=
  fits_ownGhostIn fun s hs =>
    funext fun i => ite_eq_right fun hS => hs (mem_below.1 (h (s, i) hS.1))

end Instance

/-! ## Adequacy: the model half -/

section Adequacy
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The initial resource of a run over the domain `S`: the base `b`, every name of `S`
unregistered, and the enabled tokens of all of `S`. -/
def initW (b : B) (S : NSet (IName I)) : World I B GF :=
  World.base b • (World.ghostIn (F := Over U RegF) (pendAt S ∅) •
    World.ghostIn (F := Over U RegF) (enAt S))

theorem initW_valid {b : B} {S : NSet (IName I)} (hb : ✓ b) : ✓ (initW b S : World I B GF) := by
  rw [initW, World.ghostIn_op, World.base_op_ghostIn_valid_iff]
  refine ⟨hb, fun r i => ?_⟩
  rw [DiscreteFun.op_apply, pendAt, enAt, Cells.pend_apply, Cells.en_apply]
  by_cases hS : i ∈ localAt S r
  · rw [ite_eq_left ⟨hS, fun h => mem_empty (mem_localAt.1 h)⟩, ite_eq_left hS]
    exact Cell.fresh_op_en_valid
  · rw [ite_eq_right (fun h => hS h.1), ite_eq_right hS, unit_left_id]; exact unit_valid

theorem initial_ownBase {b : B} {S : NSet (IName I)} (hb : ✓ b) :
    Initial S (ownBase b : IProp I B GF) :=
  ⟨initW b S,
    ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩⟩

theorem fupd_soundness_mask {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownBase b ⊢ fupd S d S E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds (initial_ownBase hb) (bupd_exists_intro_trans d h)

/-- Adequacy of masked updates: a pure fact proved under a masked update over `S` from the full
mask, from the ownership of a valid base, is true. -/
theorem fupd_soundness {S : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownBase b ⊢ fupd S d S S iprop(⌜φ⌝)) : φ :=
  fupd_soundness_mask hb h

end Adequacy

end NoStepIndex

end
