module

public import NoStepIndex.Model.Inv.Cell
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Plain
public import NoStepIndex.Model.Ghost.In
public import NoStepIndex.Model.Ghost.Labels

/-! # The registry of invariants, as ghost state of the tower

The library of invariants (`NoStepIndex/Model/Inv/`) is written against an interface, the
registry. This file gives its instance in the tower, for any world that has the ghost state of
invariants as a component.

`RegF K` is that ghost state for a type `K` of labels: a cell for every name
(`NoStepIndex/Model/Inv/Cell.lean`). The world has it over labels: `[InvIn GF U]`, which
extends `GhostIn (Over U RegF) GF`. The names are `IName I = I × Name`, the labels
`Label I B GF U`.
Every atom of the registry is ownership of that ghost state:

* `tag (r, i) ⟨s, c⟩` is `⌜s = r⌝ ∧ tagAt s i c`, the label of the cell of `i` at rank `r`;
* `ownD (r, i)` is the disabled token of that cell;
* `ownE E` and `pend S A` own a family at all ranks at once (`enF E`, `pendF S A`): the enabled
  tokens of the names in `E`, and the unregistered cells of the names of `S` outside `A`.

All eleven laws hold, with no condition on the rest of the world. The last section is the model
half of adequacy. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe w u v

/-- Names local to a rank. -/
abbrev Name := Nat

/-- The ghost state of the invariants of one rank, for the labels `K`: a cell for every name. -/
abbrev RegF (K : Type w) : Type w := Name → Cell K

namespace RegF
variable {K : Type w}

/-- The registry whose only cell is `x`, at the name `i`. -/
def single (i : Name) (x : Cell K) : RegF K := fun j => if j = i then x else unit

variable {i j : Name} {x y : Cell K}

@[simp] theorem single_self (i : Name) (x : Cell K) : single i x i = x := by simp [single]

theorem single_of_ne (h : j ≠ i) (x : Cell K) : single i x j = unit := by simp [single, h]

theorem single_op (i : Name) (x y : Cell K) : single i x • single i y = single i (x • y) := by
  funext j
  change single i x j • single i y j = single i (x • y) j
  by_cases hj : j = i
  · subst hj; simp only [single_self]
  · rw [single_of_ne hj, single_of_ne hj, single_of_ne hj]; exact unit_left_id

theorem single_valid_iff : ✓ single i x ↔ ✓ x := by
  refine ⟨fun h => single_self i x ▸ h i, fun hx j => ?_⟩
  by_cases hj : j = i
  · subst hj; rw [single_self]; exact hx
  · rw [single_of_ne hj]; exact unit_valid

/-- The cell of a persistent element is persistent. -/
instance single_coreId (i : Name) (x : Cell K) [CoreId x] : CoreId (single i x) where
  core_id := by
    rw [ORA.pcore_eq_core]
    refine congrArg some (funext fun j => ?_)
    change core (single i x j) = single i x j
    by_cases hj : j = i
    · subst hj; rw [single_self]; exact core_eqv_self x
    · rw [single_of_ne hj]; exact core_unit

/-- An update of one cell. -/
theorem single_updV (h : x ~~> y) : UpdV (single i x) (· = single i y) := by
  intro z hz
  refine ⟨_, rfl, fun j => ?_⟩
  have hj := hz j
  by_cases e : j = i
  · subst e
    change ✓ (single j y j • z j)
    rw [single_self]
    have hj' : ✓ (x • z j) := by rw [← single_self j x]; exact hj
    obtain ⟨_, rfl, hv⟩ := UpdV.of_update h (z j) hj'
    exact hv
  · change ✓ (single i y j • z j)
    rw [single_of_ne e]
    have hj' : ✓ (single i x j • z j) := hj
    rwa [single_of_ne e] at hj'

end RegF

/-- An invariant name: a rank and a name local to that rank. -/
abbrev IName (I : Type u) : Type u := I × Name

section
variable {I : Type u} [Rank I]

/-- The cut at `b`: the names of rank below `b`. -/
def cut (b : I) : NSet (IName I) := fun k => k.1 < b

theorem cut_mono {a b : I} (h : a ≤ b) : NSet.Subset (cut a) (cut b) :=
  fun _ hk => Rank.lt_of_lt_of_le hk h

end

/-! ## The families of the registry -/

section Families
variable {I : Type u} [Rank I] {B : Type v} {GF U : Type (max u v) → Type (max u v)}

open Classical in
/-- The enabled tokens of the names in `E`. -/
def enF (E : NSet (IName I)) (r : I) : RegF (LabelAt B GF U r) :=
  fun i => if E (r, i) then Cell.en else unit

open Classical in
/-- Every name of `S` outside `A` is unregistered. -/
def pendF (S A : NSet (IName I)) (r : I) : RegF (LabelAt B GF U r) :=
  fun i => if S (r, i) ∧ ¬ A (r, i) then Cell.fresh else unit

variable {E E₁ E₂ S T A A' : NSet (IName I)} {r : I} {i : Name}

open Classical in
theorem enF_apply (E : NSet (IName I)) (r : I) (i : Name) :
    (enF E r : RegF (LabelAt B GF U r)) i = if E (r, i) then Cell.en else unit := rfl

open Classical in
theorem pendF_apply (S A : NSet (IName I)) (r : I) (i : Name) :
    (pendF S A r : RegF (LabelAt B GF U r)) i =
      if S (r, i) ∧ ¬ A (r, i) then Cell.fresh else unit := rfl

/-- No enabled token is the unit. -/
theorem enF_empty (r : I) : (enF NSet.empty r : RegF (LabelAt B GF U r)) = unit :=
  funext fun _ => ite_eq_right id

/-- The enabled tokens of a disjoint union compose. -/
theorem enF_union (h : NSet.Disjoint E₁ E₂) :
    (enF (NSet.union E₁ E₂) : (r : I) → RegF (LabelAt B GF U r)) =
      fun r => enF E₁ r • enF E₂ r := by
  funext r i
  change enF (NSet.union E₁ E₂) r i = enF E₁ r i • enF E₂ r i
  rw [enF_apply, enF_apply, enF_apply]
  by_cases h₁ : E₁ (r, i) <;> by_cases h₂ : E₂ (r, i)
  · exact (h _ h₁ h₂).elim
  all_goals simp [NSet.union, h₁, h₂, unit_left_id, unit_right_id]

/-- Valid enabled tokens are disjoint. -/
theorem disjoint_of_valid_enF
    (hv : ∀ r, ✓ (enF E₁ r • enF E₂ r : RegF (LabelAt B GF U r))) : NSet.Disjoint E₁ E₂ :=
  fun k h₁ h₂ => by
    have : ✓ ((enF E₁ k.1 : RegF (LabelAt B GF U k.1)) k.2 • enF E₂ k.1 k.2) := hv k.1 k.2
    rw [enF_apply, enF_apply, ite_eq_left h₁, ite_eq_left h₂] at this
    exact Cell.not_valid_en_op_en this

/-- `pendF S A` only depends on `A` inside `S`. -/
theorem pendF_congr (h : ∀ k, S k → (A k ↔ A' k)) :
    (pendF S A : (r : I) → RegF (LabelAt B GF U r)) = pendF S A' := by
  funext r i
  rw [pendF_apply, pendF_apply]
  by_cases hS : S (r, i)
  · rw [h _ hS]
  · rw [ite_eq_right (fun h => hS h.1), ite_eq_right (fun h => hS h.1)]

/-- The pending cells of a disjoint union of domains compose. -/
theorem pendF_union (h : NSet.Disjoint S T) :
    (pendF (NSet.union S T) A : (r : I) → RegF (LabelAt B GF U r)) =
      fun r => pendF S A r • pendF T A r := by
  funext r i
  change pendF (NSet.union S T) A r i = pendF S A r i • pendF T A r i
  rw [pendF_apply, pendF_apply, pendF_apply]
  by_cases h₁ : S (r, i) <;> by_cases h₂ : T (r, i)
  · exact (h _ h₁ h₂).elim
  all_goals by_cases hA : A (r, i) <;> simp [NSet.union, h₁, h₂, hA, unit_left_id, unit_right_id]

/-- A name of the domain that carries a label is not pending. -/
theorem mem_of_valid_pendF_op_tag {c : LabelAt B GF U r} (hS : S (r, i))
    (hv : ✓ (pendF S A r • RegF.single i (Cell.tag c))) : A (r, i) := by
  apply Classical.byContradiction
  intro hA
  have : ✓ ((pendF S A r : RegF (LabelAt B GF U r)) i • RegF.single i (Cell.tag c) i) := hv i
  rw [pendF_apply, RegF.single_self, ite_eq_left ⟨hS, hA⟩] at this
  exact Cell.not_valid_fresh_op_tag c this

/-- A pending name of the domain splits off its own fresh cell, at its rank. -/
theorem pendF_eq_op_single (hS : S (r, i)) (hA : ¬ A (r, i)) :
    (pendF S A r : RegF (LabelAt B GF U r)) =
      pendF S (NSet.union A (NSet.single (r, i))) r • RegF.single i Cell.fresh := by
  funext j
  change pendF S A r j = pendF S (NSet.union A (NSet.single (r, i))) r j
    • RegF.single i Cell.fresh j
  rw [pendF_apply, pendF_apply]
  by_cases hj : j = i
  · subst hj
    rw [RegF.single_self, ite_eq_left ⟨hS, hA⟩, ite_eq_right (fun h => h.2 (Or.inr rfl)),
      unit_left_id]
  · rw [RegF.single_of_ne hj, unit_right_id]
    congr 1
    exact propext (and_congr_right fun _ => not_congr
      ⟨Or.inl, fun h => h.resolve_right fun e => hj (Prod.ext_iff.mp e).2⟩)

/-- At the other ranks nothing changes. -/
theorem pendF_of_ne {s : I} (hs : s ≠ r) :
    (pendF S A s : RegF (LabelAt B GF U s)) =
      pendF S (NSet.union A (NSet.single (r, i))) s := by
  funext j
  rw [pendF_apply, pendF_apply]
  congr 1
  exact propext (and_congr_right fun _ => not_congr
    ⟨Or.inl, fun h => h.resolve_right fun e => hs (Prod.ext_iff.mp e).1⟩)

end Families

/-! ## The registry instance -/

/-- The world has the ghost state of invariants, over the labels of the signature `U`. The
signature is determined by the world: a world has one registry of invariants. -/
class InvIn (GF : Type w → Type w) [∀ X, UCMRA (GF X)] (U : outParam (Type w → Type w))
    extends GhostIn (Over U RegF) GF

namespace InvIn

variable {U G₁ G₂ : Type w → Type w} [∀ X, UCMRA (G₁ X)] [∀ X, UCMRA (G₂ X)]

/-- A world whose only ghost state is the registry has invariants. -/
instance refl : InvIn (Over U RegF) U := { toGhostIn := GhostIn.refl }

/-- A product has invariants when its left factor has. -/
instance left [InvIn G₁ U] : InvIn (GProd G₁ G₂) U := { toGhostIn := GhostIn.left }

/-- A product has invariants when its right factor has. -/
instance right [InvIn G₂ U] : InvIn (GProd G₁ G₂) U := { toGhostIn := GhostIn.right }

end InvIn

section Instance
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- Name `i` of rank `r` is registered with the label `c`. -/
def tagAt (r : I) (i : Name) (c : LabelAt B GF U r) : IProp I B GF :=
  ownIn (F := Over U RegF) r (RegF.single i (Cell.tag c))

/-- The point world of the label `c` of the name `i` of rank `r`. -/
def World.tagPoint (r : I) (i : Name) (c : LabelAt B GF U r) : World I B GF :=
  World.point r (GhostIn.inj (F := Over U RegF) (RegF.single i (Cell.tag c)))

/-- The point world of the label `y` of the name `i` of rank `r` owns that label. -/
theorem tagAt_holds_point {r : I} {i : Name} {y : LabelAt B GF U r} :
    (tagAt r i y).holds (World.tagPoint r i y) :=
  ⟨World.point_valid_iff.2 (GhostIn.valid_inj_iff.2
    (RegF.single_valid_iff.2 (Cell.tag_valid y))), ord_refl _⟩

/-- The point world of the label `y` of the name `i` of rank `r` owns no other label of rank `r`:
a label of rank `r` owned there is `y`, at `i`. -/
theorem eq_of_tagAt_holds_point {r : I} {i j : Name} {x y : LabelAt B GF U r}
    (h : (tagAt r j x).holds (World.tagPoint r i y)) : j = i ∧ x = y := by
  have h₁ := (World.ord_iff.mp h.2).2 r
  unfold World.tagPoint at h₁
  rw [World.point_snd_self, World.point_snd_self] at h₁
  have h₂ := GhostIn.ord_of_inj_ord (F := Over U RegF) (GF := GF) h₁ j
  rw [RegF.single_self] at h₂
  by_cases hj : j = i
  · subst hj
    rw [RegF.single_self] at h₂
    exact ⟨rfl, Cell.eq_of_tag_inc_tag (OrdInc.ord_inc h₂)⟩
  · rw [RegF.single_of_ne hj] at h₂
    exact (Cell.not_tag_ord_unit x h₂).elim

/-- The disabled token of the name `i` of rank `r`. -/
def disAt (r : I) (i : Name) : IProp I B GF :=
  ownIn (F := Over U RegF) r (RegF.single i (Cell.dis : Cell (LabelAt B GF U r)))

/-- A label is persistent. -/
instance tagAt_persistent (r : I) (i : Name) (c : LabelAt B GF U r) :
    Persistent (tagAt r i c : IProp I B GF) :=
  inferInstanceAs (Persistent (ownIn (F := Over U RegF) r (RegF.single i (Cell.tag c))))

/-- Two labels of one name agree. -/
theorem tagAt_agree {r : I} {i : Name} {c c' : LabelAt B GF U r} :
    (tagAt r i c ∗ tagAt r i c' : IProp I B GF) ⊢ ⌜c = c'⌝ :=
  (ownIn_op (F := Over U RegF)).2.trans <| ownIn_valid.trans <| pure_mono fun hv => by
    rw [RegF.single_op, RegF.single_valid_iff] at hv
    exact Cell.tag_agree hv

/-- The registry of the tower. A name `(r, i)` takes a label of its own rank `r`, which is
stored in the cell of `i` at rank `r`. -/
instance instRegistry : Registry (IProp I B GF) (IName I) (Label I B GF U) where
  tag k c := iprop(⌜c.1 = k.1⌝ ∧ tagAt c.1 k.2 c.2)
  admits k c := c.1 = k.1
  ownE E := ownGhostIn (F := Over U RegF) (enF E)
  ownD k := disAt k.1 k.2
  pend S A := ownGhostIn (F := Over U RegF) (pendF S A)
  tag_persistent _ _ := inferInstance
  tag_agree {k c c'} := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    obtain ⟨s', x'⟩ := c'
    iintro ⟨⟨%hs, H⟩, ⟨%hs', H'⟩⟩
    subst hs hs'
    ihave %h := tagAt_agree $$ [H H']
    · isplitl [H]
      · iexact H
      · iexact H'
    ipureintro
    exact Sigma.ext rfl (heq_of_eq h)
  tag_admits := and_elim_l
  ownE_empty := by
    rw [show (enF NSet.empty : (r : I) → RegF (LabelAt B GF U r)) = fun r => unit from
      funext enF_empty]
    exact ownGhostIn_unit (F := Over U RegF)
  ownE_union h := by
    rw [enF_union h]
    exact ownGhostIn_op (F := Over U RegF) _ _
  ownE_disjoint :=
    (ownGhostIn_op (F := Over U RegF) _ _).2.trans <|
      ownGhostIn_valid.trans <| pure_mono disjoint_of_valid_enF
  ownD_exclusive := by
    refine (ownIn_op (F := Over U RegF)).2.trans (ownIn_valid.trans (pure_elim' fun hv => ?_))
    rw [RegF.single_op, RegF.single_valid_iff] at hv
    exact (Cell.not_valid_dis_op_dis hv).elim
  pend_congr h := by
    rw [pendF_congr h]
  pend_union h := by
    rw [pendF_union h]
    exact ownGhostIn_op (F := Over U RegF) _ _
  pend_tag {S A k c} hk := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    change iprop(ownGhostIn (F := Over U RegF) (pendF S A) ∗ (⌜s = r⌝ ∧ tagAt s i x)) ⊢ _
    iintro ⟨Hp, %hs, Ht⟩
    subst hs
    ihave %hv := ownGhostIn_ownIn_valid (F := Over U RegF) (r := s)
      (a := RegF.single i (Cell.tag x)) $$ [Hp Ht]
    · isplitl [Hp]
      · iexact Hp
      · unfold tagAt; iexact Ht
    ipureintro
    exact mem_of_valid_pendF_op_tag hk hv
  pend_alloc {S A k c} hk hA hadm := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    subst hadm
    change ownGhostIn (F := Over U RegF) (pendF S A) ⊢ _
    iintro H
    icases (ownGhostIn_split (F := Over U RegF) (pendF_eq_op_single hk hA)
      (fun s hs => pendF_of_ne hs)).1 $$ H with ⟨Hp, Hf⟩
    have hup : UpdV (RegF.single i (Cell.fresh : Cell (LabelAt B GF U s)))
        (· = (RegF.single i (Cell.tag x) : RegF (LabelAt B GF U s)) •
          (RegF.single i Cell.dis : RegF (LabelAt B GF U s))) := by
      rw [RegF.single_op]; exact RegF.single_updV (Cell.fresh_update_tag x)
    imod ownIn_updV_eq (F := Over U RegF) hup $$ Hf with Ht
    icases (ownIn_op (F := Over U RegF)).1 $$ Ht with ⟨Ht, Hd⟩
    imodintro
    isplitl [Hp]
    · iexact Hp
    isplitl [Ht]
    · isplit
      · ipureintro; rfl
      · unfold tagAt; iexact Ht
    · unfold disAt; iexact Hd

variable {r : I} {i : Name} {k : IName I} {c : Label I B GF U} {E S A : NSet (IName I)}

/-- A tag of a name with a label of its own rank is ownership of the label in the name's cell. -/
theorem tag_mk {x : LabelAt B GF U r} :
    Registry.tag (PROP := IProp I B GF) (r, i) ⟨r, x⟩ ⊣⊢ tagAt r i x :=
  ⟨and_elim_r, and_intro (pure_intro rfl) .rfl⟩

/-- A tag forces the label to have the rank of the name. -/
theorem tag_rank : Registry.tag (PROP := IProp I B GF) k c ⊢ ⌜c.1 = k.1⌝ := and_elim_l

/-- Two tags of one name with labels of the name's rank agree on the labels at that rank. -/
theorem tag_agree_mk {x y : LabelAt B GF U r} :
    Registry.tag (PROP := IProp I B GF) (r, i) ⟨r, x⟩ ∗ Registry.tag (r, i) ⟨r, y⟩ ⊢ ⌜x = y⌝ :=
  (sep_mono tag_mk.1 tag_mk.1).trans tagAt_agree

/-- A name admits the labels of its own rank. -/
theorem admits_iff : Registry.admits (PROP := IProp I B GF) k c ↔ c.1 = k.1 := .rfl

/-! ## Where the atoms fit -/

/-- A label of rank `r` fits at every rank above `r`. -/
theorem fits_tagAt {b : I} (h : r < b) (x : LabelAt B GF U r) :
    Fits b (tagAt r i x : IProp I B GF) :=
  fits_ownIn (F := Over U RegF) h _

/-- The enabled tokens of names below `b` fit at `b`. -/
theorem fits_ownE {b : I} (h : NSet.Subset E (cut b)) :
    Fits b (Registry.ownE E : IProp I B GF) :=
  fits_ownGhostIn (F := Over U RegF) fun s hs =>
    funext fun i => ite_eq_right fun hE => hs (h (s, i) hE)

/-- The pending cells of a domain below `b` fit at `b`. -/
theorem fits_pend {b : I} (h : NSet.Subset S (cut b)) :
    Fits b (Registry.pend S A : IProp I B GF) :=
  fits_ownGhostIn (F := Over U RegF) fun s hs =>
    funext fun i => ite_eq_right fun hS => hs (h (s, i) hS.1)

end Instance

/-! ## Adequacy: the model half -/

section Adequacy
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The initial resource of a run over the domain `S`: the base `b`, every name of `S`
unregistered, and the enabled tokens of all of `S`. -/
def initW (b : B) (S : NSet (IName I)) : World I B GF :=
  World.base b • (World.ghostIn (F := Over U RegF) (pendF S NSet.empty) •
    World.ghostIn (F := Over U RegF) (enF S))

/-- An unregistered name with its enabled token is valid. -/
private theorem Cell.fresh_op_en_valid {K : Type _} : ✓ (Cell.fresh • Cell.en : Cell K) :=
  ⟨trivial, trivial, trivial⟩

/-- The initial resource is valid if its base is. -/
theorem initW_valid {b : B} {S : NSet (IName I)} (hb : ✓ b) : ✓ (initW b S : World I B GF) := by
  unfold initW
  rw [World.ghostIn_op]
  refine ⟨?_, fun r => ?_⟩
  · change ✓ (b • unit)
    rw [unit_right_id]; exact hb
  · rw [World.op_snd]
    change ✓ (unit • GhostIn.inj (F := Over U RegF) (GF := GF)
      ((pendF S NSet.empty r : RegF (LabelAt B GF U r)) • (enF S r : RegF (LabelAt B GF U r))))
    rw [unit_left_id]
    refine GhostIn.valid_inj_iff.2 fun i => ?_
    change ✓ ((pendF S NSet.empty r : RegF (LabelAt B GF U r)) i •
      (enF S r : RegF (LabelAt B GF U r)) i)
    rw [pendF_apply, enF_apply]
    by_cases hS : S (r, i)
    · rw [ite_eq_left ⟨hS, id⟩, ite_eq_left hS]; exact Cell.fresh_op_en_valid
    · rw [ite_eq_right (fun h => hS h.1), ite_eq_right hS, unit_left_id]; exact unit_valid

/-- The initial resource satisfies ownership of its base, the pending cells and the enabled tokens
of the whole domain. -/
theorem initW_holds {b : B} {S : NSet (IName I)} (hb : ✓ b) :
    (iprop(ownBase b ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) :
      IProp I B GF).holds (initW b S) :=
  ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩

/-- The initial resource satisfies ownership of its base, world satisfaction with no name
registered, and the enabled tokens of the whole domain. -/
theorem initW_holds_wsat {b : B} {S : NSet (IName I)} {d : Label I B GF U → IProp I B GF}
    (hb : ✓ b) :
    (iprop(ownBase b ∗ wsat S d ∗ Registry.ownE S) : IProp I B GF).holds (initW b S) :=
  entails_iff.mp (sep_mono_right (sep_mono_left wsat_of_pend)) _ (initW_holds hb)

/-- Adequacy of masked updates ending at any mask: a pure fact proved under a masked update over
the domain `S`, from the full mask `S` to any mask `E`, from ownership of a valid base resource,
is true. -/
theorem fupd_soundness_mask {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownBase b ⊢ fupd S d S E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds ⟨_, initW_holds hb⟩ h

/-- Adequacy of masked updates. -/
theorem fupd_soundness {S : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownBase b ⊢ fupd S d S S iprop(⌜φ⌝)) : φ :=
  fupd_soundness_mask hb h

end Adequacy

end NoStepIndex

end

end
