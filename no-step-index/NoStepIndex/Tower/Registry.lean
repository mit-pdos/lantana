/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.IProp
public import NoStepIndex.Inv.Invariants

/-! # The registry of the tower

The model of the registry interface (`NoStepIndex/Inv/Registry.lean`) in the propositions of the
tower, `IProp I B U`, with the names `IName I = I × Name` and the labels
`Label I B U = (r : I) × LabelAt B U r`, `LabelAt B U r = Carrier B U r ⊕ U (Carrier B U r)`
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §4).

Every atom is ownership of a resource of the world, and every resource is built from the cells of
`NoStepIndex/Algebra/Cell.lean`:

* `tag (r, i) ⟨s, c⟩` is `⌜s = r⌝ ∧ tagAt s i c`: the label must have the rank of the name, and
  then the cell of the name `i` at rank `r` carries the label `c` (`tag_mk`);
* `ownE E` owns `enW E`, the enabled tokens of the names in `E`;
* `ownD (r, i)` owns the disabled token of the cell of `i` at rank `r`;
* `pend S A` owns `pendW S A`, the cells `Cell.fresh` (pending label and disabled token) of the
  names of `S` outside `A`;
* `admits (r, i) ⟨s, c⟩` is `s = r`.

All ten laws hold unconditionally; no law needs a side condition beyond those of the interface.
Nothing here needs the base algebra to be discrete. In the model, the point world of the label of
one name owns that label (`tagAt_holds_cell`) and no other label of its rank
(`eq_of_tagAt_holds_cell`).

The resources of a domain inside the cut at `b` live below `b` (`enW_livesBelow`,
`pendW_livesBelow`).

The last section is the model half of adequacy: the initial resource `initW b S` (a valid base
`b`, every name of the domain `S` unregistered, the full mask `S` enabled) is valid
(`initW_valid`) and satisfies world satisfaction with no name registered (`wsat_of_pend`), so a
pure fact proved under a masked update from ownership of a valid base is true
(`fupd_soundness`, and `fupd_soundness_mask` for an update that ends at any mask). The forms of
these for any logic `Pred M` with a registry are `fupd_soundness_of_holds` and
`fupd_soundness_of_holds_mask`; in such a logic a family of masked updates of pure facts is a
masked update of their conjunction (`fupd_forall_pure`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe u

/-! ## Updates of one cell, and of the base -/

section Cell

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

namespace World

/-- An update of one cell is an update of its point world. -/
theorem cell_update {r : I} {i : Name} {x y : Cell (LabelAt B U r)} (h : x ~~> y) :
    cell r i x ~~> (cell r i y : World I B U) := by
  refine Update.total.mpr fun n z hz => ⟨hz.1, fun s j => ?_⟩
  have hzs := hz.2 s j
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj
      have hzs' : ✓{n} (x • z.2 s j) := by rw [← cell_apply_self s j x]; exact hzs
      change ✓{n} ((cell s j y).2 s j • z.2 s j)
      rw [cell_apply_self]
      exact Update.total.mp h n _ hzs'
    · change ✓{n} ((cell s i y).2 s j • z.2 s j)
      rw [cell_apply_of_ne _ hj]
      have : ✓{n} ((cell s i x).2 s j • z.2 s j) := hzs
      rwa [cell_apply_of_ne _ hj] at this
  · change ✓{n} ((cell r i y).2 s j • z.2 s j)
    rw [cell_snd_of_ne hs]
    have : ✓{n} ((cell r i x).2 s j • z.2 s j) := hzs
    rwa [cell_snd_of_ne hs] at this

/-- An update of the base is an update of its base world. -/
theorem base_update {b b' : B} (h : b ~~> b') :
    (World.base b : World I B U) ~~> World.base b' :=
  Update.prod (World.base b) h Update.id

/-- A non-deterministic update of the base is one of its base world. -/
theorem base_updateP {b : B} {P : B → Prop} (h : b ~~>: P) :
    (base b : World I B U) ~~>: fun w => ∃ b', w = base b' ∧ P b' :=
  UpdateP.prod (Q := (· = unit)) h (UpdateP.id rfl) fun b' _ hb' e => ⟨b', by rw [e]; rfl, hb'⟩

theorem base_ord_mono {b₁ b₂ : B} (h : b₁ ≼ₒ b₂) : (base b₁ : World I B U) ≼ₒ base b₂ :=
  ⟨h, ord_refl _⟩

instance base_coreId (b : B) [CoreId b] : CoreId (base b : World I B U) :=
  ⟨by rw [pcore_eq, base_core, core_eqv_self]⟩

/-- The point world of a persistent cell is persistent. -/
instance cell_coreId {r : I} {i : Name} (x : Cell (LabelAt B U r)) [CoreId x] :
    CoreId (cell r i x : World I B U) :=
  ⟨by rw [pcore_eq, cell_core, core_eqv_self]⟩

end World

end Cell

/-! ## The resources of the registry -/

section Resources

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- Name `i` of rank `r` is registered with the label `c` (a label of rank `r`). -/
def tagAt (r : I) (i : Name) (c : LabelAt B U r) : IProp I B U :=
  ownM (World.cell r i (Cell.tag c))

open Classical in
/-- The resource of the enabled tokens of the names in `E`. -/
def enW (E : NSet (IName I)) : World I B U :=
  World.ofRegs fun r i => if E (r, i) then Cell.en else unit

open Classical in
/-- The resource saying that every name of `S` outside `A` is unregistered. -/
def pendW (S A : NSet (IName I)) : World I B U :=
  World.ofRegs fun r i => if S (r, i) ∧ ¬ A (r, i) then Cell.fresh else unit

omit [UCMRA B] in
/-- Two worlds are equal if their bases and all their cells are. -/
private theorem world_ext {w w' : World I B U} (h₁ : w.1 = w'.1)
    (h₂ : ∀ r i, w.2 r i = w'.2 r i) : w = w' :=
  Prod.ext h₁ (funext fun r => funext fun i => h₂ r i)

variable {E E₁ E₂ S T A A' : NSet (IName I)}

open Classical in
/-- The cell of `(r, i)` in `enW E`. -/
theorem enW_apply (E : NSet (IName I)) (r : I) (i : Name) :
    (enW E : World I B U).2 r i = if E (r, i) then Cell.en else unit := rfl

open Classical in
/-- The cell of `(r, i)` in `pendW S A`. -/
theorem pendW_apply (S A : NSet (IName I)) (r : I) (i : Name) :
    (pendW S A : World I B U).2 r i = if S (r, i) ∧ ¬ A (r, i) then Cell.fresh else unit := rfl

/-- `enW E` has the unit base. -/
theorem enW_fst (E : NSet (IName I)) : (enW E : World I B U).1 = unit := rfl

/-- `pendW S A` has the unit base. -/
theorem pendW_fst (S A : NSet (IName I)) : (pendW S A : World I B U).1 = unit := rfl

/-- No enabled token is the unit. -/
theorem enW_empty : (enW NSet.empty : World I B U) = unit :=
  world_ext rfl fun _ _ => ite_eq_right id

/-- The enabled tokens of a disjoint union compose. -/
theorem enW_union (h : NSet.Disjoint E₁ E₂) :
    (enW (NSet.union E₁ E₂) : World I B U) = (enW E₁ • enW E₂ : World I B U) := by
  refine world_ext unit_left_id.symm fun r i => ?_
  rw [World.op_apply, enW_apply, enW_apply, enW_apply]
  by_cases h₁ : E₁ (r, i) <;> by_cases h₂ : E₂ (r, i)
  · exact (h _ h₁ h₂).elim
  all_goals simp [NSet.union, h₁, h₂, unit_left_id, unit_right_id]

/-- Valid enabled tokens are disjoint. -/
theorem disjoint_of_valid_enW_op (hv : ✓ (enW E₁ • enW E₂ : World I B U)) :
    NSet.Disjoint E₁ E₂ := fun k h₁ h₂ => by
  have := hv.2 k.1 k.2
  rw [World.op_apply, enW_apply, enW_apply, ite_eq_left h₁, ite_eq_left h₂] at this
  exact Cell.not_valid_en_op_en this

/-- `pendW S A` only depends on `A` inside `S`. -/
theorem pendW_congr (h : ∀ k, S k → (A k ↔ A' k)) :
    (pendW S A : World I B U) = pendW S A' := by
  refine world_ext rfl fun r i => ?_
  rw [pendW_apply, pendW_apply]
  by_cases hS : S (r, i)
  · rw [h _ hS]
  · rw [ite_eq_right (fun h => hS h.1), ite_eq_right (fun h => hS h.1)]

/-- The pending cells of a disjoint union of domains compose. -/
theorem pendW_union (h : NSet.Disjoint S T) :
    (pendW (NSet.union S T) A : World I B U) = (pendW S A • pendW T A : World I B U) := by
  refine world_ext unit_left_id.symm fun r i => ?_
  rw [World.op_apply, pendW_apply, pendW_apply, pendW_apply]
  by_cases h₁ : S (r, i) <;> by_cases h₂ : T (r, i)
  · exact (h _ h₁ h₂).elim
  all_goals by_cases hA : A (r, i) <;> simp [NSet.union, h₁, h₂, hA, unit_left_id, unit_right_id]

/-- A name of the domain that carries a label is not pending. -/
theorem mem_of_valid_pendW_op_cell_tag {r : I} {i : Name} {c : LabelAt B U r}
    (hS : S (r, i)) (hv : ✓ (pendW S A • World.cell r i (Cell.tag c))) : A (r, i) := by
  apply Classical.byContradiction
  intro hA
  have := hv.2 r i
  rw [World.op_apply, pendW_apply, World.cell_apply_self, ite_eq_left ⟨hS, hA⟩] at this
  exact Cell.not_valid_fresh_op_tag c this

/-- A pending name of the domain splits off its own fresh cell. -/
theorem pendW_eq_op_cell_fresh {r : I} {i : Name} (hS : S (r, i)) (hA : ¬ A (r, i)) :
    (pendW S A : World I B U) =
      (pendW S (NSet.union A (NSet.single (r, i))) : World I B U) • World.cell r i Cell.fresh := by
  refine world_ext unit_left_id.symm fun s j => ?_
  rw [World.op_apply, pendW_apply, pendW_apply]
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj
      rw [World.cell_apply_self, ite_eq_left ⟨hS, hA⟩,
        ite_eq_right (fun h => h.2 (Or.inr rfl)), unit_left_id]
    · rw [World.cell_apply_of_ne _ hj, unit_right_id]
      congr 1
      exact propext (and_congr_right fun _ => not_congr
        ⟨Or.inl, fun h => h.resolve_right fun e => hj (Prod.ext_iff.mp e).2⟩)
  · have : (World.cell r i Cell.fresh : World I B U).2 s j = unit := by
      rw [World.cell_snd_of_ne hs]; rfl
    rw [this, unit_right_id]
    congr 1
    exact propext (and_congr_right fun _ => not_congr
      ⟨Or.inl, fun h => h.resolve_right fun e => hs (Prod.ext_iff.mp e).1⟩)

end Resources

/-! ## The registry instance -/

section Instance

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- A label is persistent. -/
instance tagAt_persistent (r : I) (i : Name) (c : LabelAt B U r) :
    Persistent (tagAt r i c) := by
  unfold tagAt; infer_instance

/-- Two labels of one name agree. -/
theorem tagAt_agree {r : I} {i : Name} {c c' : LabelAt B U r} :
    tagAt r i c ∗ tagAt r i c' ⊢ ⌜c = c'⌝ :=
  (ownM_op _ _).2.trans <| (ownM_valid _).trans <| pure_mono fun hv => by
    rw [World.cell_op, World.cell_valid_iff] at hv
    exact Cell.tag_agree hv

/-- The point world of the label `y` of the name `i` of rank `r` owns that label. -/
theorem tagAt_holds_cell {r : I} {i : Name} {y : LabelAt B U r} :
    (tagAt r i y).holds (World.cell r i (Cell.tag y)) :=
  ⟨World.cell_valid_iff.2 (Cell.tag_valid y), ord_refl _⟩

/-- The point world of the label `y` of the name `i` of rank `r` owns no other label of rank `r`:
a label of rank `r` owned there is `y`, at `i`. -/
theorem eq_of_tagAt_holds_cell {r : I} {i j : Name} {x y : LabelAt B U r}
    (h : (tagAt r j x).holds (World.cell r i (Cell.tag y))) : j = i ∧ x = y := by
  have hinc := World.cell_inc_iff.1 (OrdInc.ord_inc h.2)
  by_cases hj : j = i
  · subst hj
    rw [World.cell_apply_self] at hinc
    exact ⟨rfl, Cell.eq_of_tag_inc_tag hinc⟩
  · rw [World.cell_apply_of_ne _ hj] at hinc
    exact (Cell.not_tag_inc_unit x hinc).elim

/-- The registry of the tower. A name `(r, i)` takes a label of its own rank `r`, which is stored
in the cell of `i` at rank `r`. -/
instance instRegistry : Registry (IProp I B U) (IName I) (Label I B U) where
  tag k c := iprop(⌜c.1 = k.1⌝ ∧ tagAt c.1 k.2 c.2)
  admits k c := c.1 = k.1
  ownE E := ownM (enW E)
  ownD k := ownM (World.cell k.1 k.2 Cell.dis)
  pend S A := ownM (pendW S A)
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
  ownE_empty := by
    rw [enW_empty]
    exact emp_entails_iff.mpr ⟨unit_valid, ord_refl _⟩
  ownE_union h := by
    rw [enW_union h]
    exact ownM_op _ _
  ownE_disjoint :=
    (ownM_op _ _).2.trans <| (ownM_valid _).trans <| pure_mono disjoint_of_valid_enW_op
  ownD_exclusive := by
    refine (ownM_op _ _).2.trans (ownM_invalid _ ?_)
    rw [World.cell_op, World.cell_valid_iff]
    exact Cell.not_valid_dis_op_dis
  pend_congr h := by
    rw [pendW_congr h]
  pend_union h := by
    rw [pendW_union h]
    exact ownM_op _ _
  pend_tag {S A k c} hk := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    change iprop(ownM (pendW S A) ∗ (⌜s = r⌝ ∧ ownM (World.cell s i (Cell.tag x)))) ⊢ _
    iintro ⟨Hp, %hs, Ht⟩
    subst hs
    ihave %hv := ownM_valid _ $$ [Hp Ht]
    · iapply (ownM_op _ _).2
      isplitl [Hp]
      · iexact Hp
      · iexact Ht
    ipureintro
    exact mem_of_valid_pendW_op_cell_tag hk hv
  pend_alloc {S A k c} hk hA hadm := by
    obtain ⟨r, i⟩ := k
    obtain ⟨s, x⟩ := c
    subst hadm
    change ownM (pendW S A) ⊢ _
    rw [pendW_eq_op_cell_fresh hk hA]
    iintro H
    icases (ownM_op _ _).1 $$ H with ⟨Hp, Hf⟩
    have hup : World.cell s i Cell.fresh ~~>
        (World.cell s i (Cell.tag x) : World I B U) • World.cell s i Cell.dis := by
      rw [World.cell_op]; exact World.cell_update (Cell.fresh_update_tag x)
    imod bupd_ownM_update hup $$ Hf with Ht
    icases (ownM_op _ _).1 $$ Ht with ⟨Ht, Hd⟩
    imodintro
    isplitl [Hp]
    · iexact Hp
    isplitl [Ht]
    · isplit
      · ipureintro; rfl
      · unfold tagAt; iexact Ht
    · iexact Hd

variable {r : I} {i : Name} {k : IName I} {c : Label I B U} {E S A : NSet (IName I)}

/-- The unfolding of a tag: the label has the rank of the name, and labels the name's cell. -/
theorem tag_def :
    Registry.tag k c = iprop(⌜c.1 = k.1⌝ ∧ tagAt (B := B) (U := U) c.1 k.2 c.2) := rfl

/-- A tag of a name with a label of its own rank is ownership of the label in the name's cell. -/
theorem tag_mk {x : LabelAt B U r} :
    Registry.tag (PROP := IProp I B U) (r, i) ⟨r, x⟩ ⊣⊢ tagAt r i x :=
  ⟨and_elim_r, and_intro (pure_intro rfl) .rfl⟩

/-- A tag forces the label to have the rank of the name. -/
theorem tag_rank : Registry.tag (PROP := IProp I B U) k c ⊢ ⌜c.1 = k.1⌝ := and_elim_l

/-- Two tags of one name with labels of the name's rank agree on the labels at that rank. -/
theorem tag_agree_mk {x y : LabelAt B U r} :
    Registry.tag (PROP := IProp I B U) (r, i) ⟨r, x⟩ ∗ Registry.tag (r, i) ⟨r, y⟩ ⊢ ⌜x = y⌝ :=
  (sep_mono tag_mk.1 tag_mk.1).trans tagAt_agree

/-- A name admits the labels of its own rank. -/
theorem admits_iff : Registry.admits (PROP := IProp I B U) k c ↔ c.1 = k.1 := .rfl

/-- The unfolding of the enabled tokens of a mask. -/
theorem ownE_def : Registry.ownE (PROP := IProp I B U) E = ownM (enW E) := rfl

/-- The unfolding of the disabled token of a name. -/
theorem ownD_def :
    Registry.ownD (PROP := IProp I B U) k = ownM (World.cell k.1 k.2 Cell.dis) := rfl

/-- The unfolding of the pending cells of a domain. -/
theorem pend_def : Registry.pend (PROP := IProp I B U) S A = ownM (pendW S A) := rfl

end Instance

/-! ## Where the resources live -/

section LivesBelow

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- A world of unit base whose registries are units from rank `b` on lives below `b`. -/
private theorem ofRegs_livesBelow_of_unit {b : I} {f : (r : I) → Name → Cell (LabelAt B U r)}
    (hf : ∀ r i, ¬ r < b → f r i = unit) : LivesBelow b (World.ofRegs f) := by
  unfold LivesBelow
  rw [sect_eq_glue]
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < b
  · rw [glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs]
    exact (funext fun i => hf s i hs).symm

/-- The enabled tokens of names below `b` live below `b`. -/
theorem enW_livesBelow {b : I} {E : NSet (IName I)} (h : NSet.Subset E (cut b)) :
    LivesBelow b (enW E : World I B U) :=
  ofRegs_livesBelow_of_unit fun r i hr => ite_eq_right fun hE => hr (h (r, i) hE)

/-- The pending cells of a domain below `b` live below `b`. -/
theorem pendW_livesBelow {b : I} {S A : NSet (IName I)} (h : NSet.Subset S (cut b)) :
    LivesBelow b (pendW S A : World I B U) :=
  ofRegs_livesBelow_of_unit fun r i hr => ite_eq_right fun hS => hr (h (r, i) hS.1)

end LivesBelow

/-! ## Adequacy: the model half -/

section Adequacy

/-- With no name registered yet, world satisfaction over a domain `S` is the pending cells of all
of `S`. This holds for any registry. -/
theorem wsat_of_pend {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _}
    [Registry PROP Nm K] {S : NSet Nm} {d : K → PROP} :
    Registry.pend S NSet.empty ⊢ wsat S d := by
  rw [wsat_eq]
  iintro Hp
  iexists []
  isplitr
  · ipureintro
    exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  isplitl [Hp]
  · iapply Registry.pend_congr ?_ $$ Hp
    intro k _
    simp [NSet.empty]
  · iapply BigSepL.bigSepL_nil.2
    iempintro

/-- Adequacy of masked updates in any logic `Pred M` with a registry: a pure fact proved under a
masked update over the domain `S`, with the full mask `S`, from a premise `P` that holds together
with the pending cells and the enabled tokens of all of `S`, is true. -/
theorem fupd_soundness_of_holds {M : Type _} [UCMRA M] {Nm K : Type _}
    [Registry (Pred M) Nm K] {S : NSet Nm} {d : K → Pred M} {P : Pred M} {φ : Prop}
    (hP : ∃ w, (iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) : Pred M).holds w)
    (h : P ⊢ fupd S d S S iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) ⊢ (|==> ⌜φ⌝ : Pred M) := by
    have h' := h
    unfold fupd at h'
    iintro ⟨HP, Hp, HE⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    ihave Hu := h' $$ HP
    imod Hu $$ [Hw HE] with ⟨_, _, %hφ⟩
    · isplitl [Hw]
      · iexact Hw
      · iexact HE
    imodintro
    ipureintro
    exact hφ
  obtain ⟨hv, hf⟩ := bupd_holds.mp (H w hw)
  obtain ⟨_, _, hx⟩ := hf unit (by rw [unit_right_id]; exact hv)
  exact hx.1

/-- Adequacy of masked updates in any logic `Pred M` with a registry, for an update that ends at
any mask `E`: a pure fact proved under a masked update over the domain `S`, from the full mask
`S`, from a premise `P` that holds together with the pending cells and the enabled tokens of all
of `S`, is true. -/
theorem fupd_soundness_of_holds_mask {M : Type _} [UCMRA M] {Nm K : Type _}
    [Registry (Pred M) Nm K] {S E : NSet Nm} {d : K → Pred M} {P : Pred M} {φ : Prop}
    (hP : ∃ w, (iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) : Pred M).holds w)
    (h : P ⊢ fupd S d S E iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) ⊢ (|==> ⌜φ⌝ : Pred M) := by
    have h' := h
    unfold fupd at h'
    iintro ⟨HP, Hp, HE⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    ihave Hu := h' $$ HP
    imod Hu $$ [Hw HE] with ⟨_, _, %hφ⟩
    · isplitl [Hw]
      · iexact Hw
      · iexact HE
    imodintro
    ipureintro
    exact hφ
  obtain ⟨hv, hf⟩ := bupd_holds.mp (H w hw)
  obtain ⟨_, _, hx⟩ := hf unit (by rw [unit_right_id]; exact hv)
  exact hx.1

/-- In any logic `Pred M` with a registry, a family of masked updates of pure facts, with an
unchanged mask, is a masked update of the conjunction of the facts: a masked update of a pure fact
that holds at all proves the fact, as the update is supplied a valid world. -/
theorem fupd_forall_pure {M : Type _} [UCMRA M] {Nm K : Type _} [Registry (Pred M) Nm K]
    {S E : NSet Nm} {d : K → Pred M} {α : Sort _} {φ : α → Prop} :
    (iprop(∀ x, fupd S d E E iprop(⌜φ x⌝)) : Pred M) ⊢ fupd S d E E iprop(⌜∀ x, φ x⌝) := by
  intro w hw
  obtain ⟨hwv, hall⟩ := forall_holds.mp hw
  refine wand_holds.mpr ⟨hwv, fun y hwy hy => ?_⟩
  have hφ : ∀ x, φ x := fun x => by
    obtain ⟨hv, hf⟩ := bupd_holds.mp ((wand_holds.mp (hall x)).2 y hwy hy)
    obtain ⟨z, _, hz⟩ := hf unit (by rw [unit_right_id]; exact hv)
    have hel : iprop(wsat S d ∗ Registry.ownE E ∗ ⌜φ x⌝) ⊢ (iprop(⌜φ x⌝) : Pred M) :=
      sep_elim_right.trans sep_elim_right
    exact (hel z hz).1
  have H : iprop(wsat S d ∗ Registry.ownE E) ⊢
      (iprop(|==> (wsat S d ∗ Registry.ownE E ∗ ⌜∀ x, φ x⌝)) : Pred M) := by
    iintro ⟨Hw, HE⟩
    imodintro
    isplitl [Hw]
    · iexact Hw
    isplitl [HE]
    · iexact HE
    · ipureintro
      exact hφ
  exact Pred.mono _ (H y hy) (IncOrd.inc_ord (inc_op_right w y)) hwy

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- The initial resource of a run over the domain `S`: the base `b`, every name of `S`
unregistered, and the enabled tokens of all of `S`. -/
def initW (b : B) (S : NSet (IName I)) : World I B U :=
  World.base b • (pendW S NSet.empty • enW S)

/-- An unregistered name with its enabled token is valid. -/
private theorem cell_fresh_op_en_valid {K : Type u} : ✓ (Cell.fresh • Cell.en : Cell K) :=
  ⟨trivial, trivial, trivial⟩

/-- The initial resource is valid if its base is. -/
theorem initW_valid {b : B} {S : NSet (IName I)} (hb : ✓ b) : ✓ (initW b S : World I B U) := by
  refine ⟨?_, fun r i => ?_⟩
  · change ✓ (b • (unit • unit))
    rw [unit_left_id, unit_right_id]; exact hb
  · change ✓ (unit • ((pendW S NSet.empty : World I B U).2 r i • (enW S : World I B U).2 r i))
    rw [unit_left_id, pendW_apply, enW_apply]
    by_cases hS : S (r, i)
    · rw [ite_eq_left ⟨hS, id⟩, ite_eq_left hS]; exact cell_fresh_op_en_valid
    · rw [ite_eq_right (fun h => hS h.1), ite_eq_right hS, unit_left_id]; exact unit_valid

/-- The initial resource satisfies ownership of its base, the pending cells and the enabled tokens
of the whole domain. -/
theorem initW_holds {b : B} {S : NSet (IName I)} (hb : ✓ b) :
    (iprop(ownM (World.base b) ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) :
      IProp I B U).holds (initW b S) :=
  ((ownM_op _ _).1.trans (sep_mono_right (ownM_op _ _).1)) _ ⟨initW_valid hb, ord_refl _⟩

/-- The initial resource satisfies ownership of its base, world satisfaction with no name
registered, and the enabled tokens of the whole domain. -/
theorem initW_holds_wsat {b : B} {S : NSet (IName I)} {d : Label I B U → IProp I B U} (hb : ✓ b) :
    (iprop(ownM (World.base b) ∗ wsat S d ∗ Registry.ownE S) : IProp I B U).holds (initW b S) :=
  entails_iff.mp (sep_mono_right (sep_mono_left wsat_of_pend)) _ (initW_holds hb)

/-- Adequacy of masked updates: a pure fact proved under a masked update over the domain `S`, with
the full mask `S`, from ownership of a valid base resource, is true. -/
theorem fupd_soundness {S : NSet (IName I)} {d : Label I B U → IProp I B U} {b : B} (hb : ✓ b)
    {φ : Prop} (h : ownM (World.base b) ⊢ fupd S d S S iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds ⟨_, initW_holds hb⟩ h

/-- Adequacy of masked updates ending at any mask: a pure fact proved under a masked update over
the domain `S`, from the full mask `S` to any mask `E`, from ownership of a valid base resource,
is true. -/
theorem fupd_soundness_mask {S E : NSet (IName I)} {d : Label I B U → IProp I B U} {b : B}
    (hb : ✓ b) {φ : Prop} (h : ownM (World.base b) ⊢ fupd S d S E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_of_holds_mask ⟨_, initW_holds hb⟩ h

end Adequacy

/-! ## Non-vacuity

At ranks `Nat`, the base `Unit` and no application labels (`U := fun _ => Empty`): allocate an
invariant at rank `0` in the namespace of the even names, at the trivial decoder, and read off a
pure fact through `fupd_soundness`. -/

section Example

/-- Every finite list of names is bounded in its local names. -/
private theorem exists_bound (l : List (IName Nat)) : ∃ m : Nat, ∀ k ∈ l, k.2 < m := by
  induction l with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons k l ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max (k.2 + 1) m, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hm k' hk') (Nat.le_max_right _ _)

/-- Allocate an invariant at rank `0` in the namespace of the even names (with an empty body, at
the trivial decoder), open and close it, and conclude that the namespace is inhabited. -/
example : ∃ k : IName Nat, k.1 = 0 ∧ k.2 % 2 = 0 := by
  let S : NSet (IName Nat) := cut 1
  let N : NSet (IName Nat) := fun k => k.1 = 0 ∧ k.2 % 2 = 0
  let d : Label Nat Unit (fun _ => Empty) → IProp Nat Unit (fun _ => Empty) :=
    fun _ => iprop(True)
  let c : Label Nat Unit (fun _ => Empty) := ⟨0, .inl (ofPred fun _ => True)⟩
  have hfresh : ∀ l : List (IName Nat), ∃ k, k ∉ l ∧ S k ∧ N k ∧
      Registry.admits (PROP := IProp Nat Unit (fun _ => Empty)) k c := by
    intro l
    obtain ⟨m, hm⟩ := exists_bound l
    refine ⟨(0, 2 * m), fun hk => ?_, Nat.zero_lt_one, ⟨rfl, Nat.mul_mod_right 2 m⟩, rfl⟩
    have : 2 * m < m := hm _ hk
    omega
  have hNS : NSet.Subset N S := fun k hk => show k.1 < 1 from hk.1 ▸ Nat.zero_lt_one
  refine fupd_soundness (S := S) (d := d) (b := ()) trivial ?_
  iintro _
  imod inv_alloc (S := S) (d := d) (E := S) (N := N) (c := c) hfresh $$ [] with #Hinv
  · ipureintro; trivial
  imod inv_acc (d := d) hNS hNS $$ Hinv with ⟨Hd, Hclose⟩
  imod Hclose $$ Hd
  unfold inv
  icases Hinv with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk⟩

end Example

end NoStepIndex

end
