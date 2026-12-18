module

public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Soundness

/-! # What fits at no rank

Two limits of storage. The handle of an invariant at a label of rank `r` does not fit at `r`
(`not_fits_invAt`): it holds at the point world of its tag and not at the unit world, so the proof
of a proposition stored at `r` cannot assume the handle of the invariant that stores it. And a
masked update under the top, to `False`, fits at no rank (`not_fits_fupd_top`): it holds vacuously
at the point world of an unregistered cell of every rank, and not at the unit world
(`fupd_soundness_mask`), so what is stored is stated under a rank, where it fits
(`fits_fupd`, `Model/Inv/Fits.lean`). The facts about the tag at a point world that these use are
also those of the examples of `Examples/Model/Limits/`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA Pred Iris.Std.LawfulSet
open ORA (unit)

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## The tag at a point world -/

section Tag

variable {r : I} {i j : Name} {x y : LabelAt B GF U r}

/-- The point world of the label `x` of the cell `(r, i)`. -/
def World.tagPoint (r : I) (i : Name) (x : LabelAt B GF U r) : World I B GF :=
  World.point r (Component.inj (Cells.single i (Cell.tag x)))

theorem tagAt_holds_point : (tagAt r i x).holds (World.tagPoint r i x) :=
  ownOf_holds_inj ((discreteFunSingleton_valid_iff _).2 (Cell.tag_valid x))

theorem tagAt_not_holds_unit : ¬(tagAt r i x).holds (unit : World I B GF) := fun h => by
  have h₂ := ord_unit_of_ownOf_holds h i
  simp only [discreteFunSingleton_self] at h₂
  exact Cell.not_tag_ord_unit x h₂

theorem tagAt_not_holds_sect {u : WorldBelow B GF r} : ¬(tagAt r i x).holds (sect r u) :=
  fun hw => by
    have h₂ := ord_unit_of_ownIn_holds_sect hw i
    simp only [discreteFunSingleton_self] at h₂
    exact Cell.not_tag_ord_unit x h₂

theorem eq_of_tagAt_holds_point (h : (tagAt r j x).holds (World.tagPoint r i y)) :
    j = i ∧ x = y := by
  have h₂ := ord_of_ownOf_holds h j
  simp only [discreteFunSingleton_self] at h₂
  by_cases hj : j = i
  · subst hj
    simp only [discreteFunSingleton_self] at h₂
    exact ⟨rfl, Cell.eq_of_tag_inc_tag (OrdInc.ord_inc h₂)⟩
  · simp only [discreteFunSingleton_of_ne _ (Ne.symm hj)] at h₂
    exact (Cell.not_tag_ord_unit x h₂).elim

end Tag

/-! ## A handle at the rank of its label -/

section Handle

variable {N : NSet Name} {r : I} {x : LabelAt B GF U r}

theorem invAt_holds_cell {i : Name} (hi : i ∈ N) : (invAt N r x).holds (World.tagPoint r i x) :=
  invAt_of_tagAt hi _ tagAt_holds_point

/-- The handle of an invariant at a label of rank `r` does not fit at `r`: it holds at the point
world of its tag and not at the unit world. -/
theorem not_fits_invAt (hN : ∃ i, i ∈ N) : ¬Fits r (invAt N r x) := by
  obtain ⟨i, hi⟩ := hN
  refine not_fits_of_point (invAt_holds_cell hi) fun hu => ?_
  unfold invAt at hu
  obtain ⟨j, hj⟩ := Pred.exists_holds.mp hu
  exact tagAt_not_holds_unit ((sep_elim_right : _ ⊢ tagAt r j x) _ hj)

end Handle

/-! ## A masked update under the top -/

section Top

variable {d : Label I B GF U → IProp I B GF} {E₁ E₂ : NSet Name}

/-- The unregistered cell `(r, i)`, owned alone, refutes world satisfaction over a set of cells
that has that cell: the cell is unregistered there too, or registered, with a tag. -/
private theorem fresh_wsat {S : NSet (IName I)} {r : I} {i : Name} (hk : (r, i) ∈ S) :
    ownIn (F := Over U RegF) r (Cells.single i (Cell.fresh : Cell (LabelAt B GF U r))) ∗
      wsat S d ⊢ (False : IProp I B GF) := by
  unfold wsat
  iintro ⟨Hf, %l, %hl, Hp, Hl⟩
  by_cases hkl : (r, i) ∈ l
  · icases BigSepL.bigSepL_mem_acc (Φ := wsatEntry d) hkl $$ Hl with ⟨⟨%x, #Ht, -⟩, -⟩
    ihave %hv := (ownOf_op.2.trans ownOf_valid :
      ownIn (F := Over U RegF) r (Cells.single i Cell.fresh) ∗
        ownIn (F := Over U RegF) r (Cells.single i (Cell.tag x)) ⊢ _) $$ [$Hf Ht]
    · unfold tagAt; iexact Ht
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact (Cell.not_valid_fresh_op_tag x hv).elim
  · have hvalid : pend S (ofList l) ∗
        ownIn (F := Over U RegF) r (Cells.single i (Cell.fresh : Cell (LabelAt B GF U r))) ⊢
          ⌜✓ ((pendAt S (ofList l) r : RegF (LabelAt B GF U r)) • Cells.single i Cell.fresh)⌝ :=
      ownGhostIn_ownIn_valid
    ihave %hv := hvalid $$ [$Hp $Hf]
    have hv' := hv i
    rw [DiscreteFun.op_apply, pendAt_apply_fresh hk (fun h => hkl (mem_ofList.2 h))] at hv'
    simp only [discreteFunSingleton_self] at hv'
    exact (Cell.not_valid_fresh_op_fresh hv').elim

/-- A masked update to `False` under a bound that contains a rank `r ≥ b` does not fit at `b`:
it holds vacuously at the point world of an unregistered cell of rank `r`, and not at the unit
world (`fupd_soundness_mask`). -/
theorem not_fits_fupd_of_rankIn {β : Bound I} {b r : I} [RankIn r β] (hb : b ≤ r) :
    ¬Fits b (fupd β d E₁ E₂ iprop(⌜False⌝)) := by
  refine fun h => not_fits_of_point
    (a := Component.inj (Cells.single 0 (Cell.fresh : Cell (LabelAt B GF U r)))) ?_ (fun hu => ?_)
    (h.mono hb)
  · refine (?_ : ownIn (F := Over U RegF) r (Cells.single 0 Cell.fresh) ⊢ _) _
      (ownOf_holds_inj
        ((discreteFunSingleton_valid_iff _).2 (valid_op_left Cell.fresh_op_en_valid)))
    unfold fupd
    iintro Hf ⟨Hw, -⟩
    iexfalso
    iapply fresh_wsat (RankIn.mem 0) $$ [$Hf $Hw]
  · have h₀ : ⊢ fupd β d E₁ E₂ (iprop(⌜False⌝) : IProp I B GF) := Pred.emp_entails_iff.2 hu
    have h₁ : ⊢ fupd β d NSet.univ E₂ (iprop(⌜False⌝) : IProp I B GF) :=
      (fupd_ownE_diff (NSet.subset_univ E₁)).trans <| fupd_elim <|
        (Affine.affine (P := iprop(ownE (NSet.univ \ E₁)))).trans h₀
    exact fupd_soundness_mask (b := (unit : B)) unit_valid
      ((Affine.affine (P := ownBase (unit : B))).trans h₁)

/-- **The limit.** A masked update under the top, to `False`, from any mask to any mask, at any
decoder, fits at no rank: what is stored is stated under a rank. -/
theorem not_fits_fupd_top (b : I) : ¬Fits b (fupd ⊤ d E₁ E₂ iprop(⌜False⌝)) :=
  not_fits_fupd_of_rankIn (r := b) (Std.le_refl b)

end Top

end NoStepIndex

end
