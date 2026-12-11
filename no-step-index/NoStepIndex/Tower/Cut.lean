/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.Decoder
public import NoStepIndex.Tower.FitsFix
public import NoStepIndex.Tower.Floor

/-! # What fits at a cut

The cut at `b` is the set of the names of rank below `b` (`cut`). This file shows that the
invariant machinery over the cut at `b` only observes the world below `b`
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §4 and §5); it mentions no
program:

* the registry's atoms of names below `b` (`fits_tag`, `fits_ownE`, `fits_ownD`, `fits_pend`)
  and invariants in a namespace below `b` (`fits_inv`); conversely the floor at `r` of a
  proposition that owns a tag of a name of rank `r` is `False` (`floor_of_entails_exists_tag`),
  so such a proposition, if satisfiable, does not fit at `r` (`not_fits_of_entails_exists_tag`,
  and `not_fits_of_entails_tag` when the name is known);
* world satisfaction over the cut at `b`, at the decoder of a stratified interpretation
  (`fits_wsat`): each registered name has a rank `r < b` and its decoded label fits at
  `Rank.succ r ≤ b`;
* masked updates over the cut at `b` with masks below `b` (`fits_fupd`).

So a masked update over a cut can be stored in an invariant at that cut or above. It is then
reused over any larger domain (`fupd_mono_domain`, `NoStepIndex/Inv/FUpd.lean`), in particular
over a larger cut and over the whole domain `NSet.univ` (`fupd_cut_mono`, `fupd_cut_univ`).

Finally rank inference (`HasRank`, `NoStepIndex/Tower/HasRank.lean`) is extended to masked updates
over a cut `cut a`: the rank found is the maximum of `a` and the rank of the postcondition,
provided the masks are below `a` (`MaskBelow`, found by instance search for the masks built from
`cut a` by difference and union; `HasRank.fupd`). The same for weakest preconditions over a cut
is in `NoStepIndex/Tower/WeakestPre.lean`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry

universe u

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-! ## Reuse over a larger cut -/

section CutMono

variable {d : Label I B U → IProp I B U} {a b : I} {E₁ E₂ : NSet (IName I)}
  {P : IProp I B U}

/-- Every cut is contained in the whole domain. -/
theorem cut_subset_univ (a : I) : NSet.Subset (cut a) NSet.univ := fun _ _ => trivial

/-- A masked update over a cut is one over any larger cut. -/
theorem fupd_cut_mono (h : a ≤ b) : fupd (cut a) d E₁ E₂ P ⊢ fupd (cut b) d E₁ E₂ P :=
  fupd_mono_domain (cut_mono h)

/-- A masked update over a cut is one over the whole domain. -/
theorem fupd_cut_univ : fupd (cut a) d E₁ E₂ P ⊢ fupd NSet.univ d E₁ E₂ P :=
  fupd_mono_domain (cut_subset_univ a)

end CutMono

/-! ## The atoms of the registry -/

section Atoms

variable {b : I} {k : IName I} {c : Label I B U} {E S A N : NSet (IName I)}

/-- A tag holds only for a label of the rank of the name. -/
theorem rank_eq_of_tag_holds {w : World I B U}
    (h : (Registry.tag (PROP := IProp I B U) k c).holds w) : c.1 = k.1 :=
  (Pred.and_holds.mp h).1.1

/-- A label of a name of rank `s < b` fits at `b`. -/
theorem fits_tagAt {s : I} (hs : s < b) (i : Name) (x : LabelAt B U s) :
    Fits b (tagAt s i x) :=
  fits_ownM (livesBelow_cell hs i _)

/-- The tag of a name below `b` fits at `b`. -/
theorem fits_tag (hk : k.1 < b) : Fits b (Registry.tag (PROP := IProp I B U) k c) :=
  fits_pure_and fun (e : c.1 = k.1) => fits_tagAt (e ▸ hk) k.2 c.2

/-- **The floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`**: the
truncation below `r` erases the cells of rank `r`. -/
theorem floor_of_entails_exists_tag {r : I} {P : IProp I B U}
    (hP : P ⊢ ∃ (k : IName I) (c : Label I B U), ⌜k.1 = r⌝ ∧ Registry.tag k c) :
    floor r P ⊢ iprop(False) := fun w hw => by
  obtain ⟨-, hP'⟩ := floor_holds_sect.mp hw
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp (hP _ hP')
  obtain ⟨⟨s, x⟩, hc⟩ := Pred.exists_holds.mp hk
  obtain ⟨hkr, ht⟩ := Pred.and_holds.mp hc
  obtain ⟨hkr, -⟩ := Pred.pure_holds.mp hkr
  subst hkr
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact (Cell.not_tag_ord_unit x h).elim

/-- A proposition that holds somewhere and owns a tag of some name of rank `r` (as an invariant
handle in a namespace of rank `r` does) does not fit at `r`: it would be its own floor at `r`,
which is `False` (`floor_of_entails_exists_tag`). -/
theorem not_fits_of_entails_exists_tag {r : I} {P : IProp I B U}
    (hP : P ⊢ ∃ (k : IName I) (c : Label I B U), ⌜k.1 = r⌝ ∧ Registry.tag k c)
    {w : World I B U} (hw : P.holds w) : ¬Fits r P := fun hF => by
  have h := floor_of_entails_exists_tag hP
  rw [floor_of_fits hF] at h
  exact Pred.false_holds (h _ hw)

/-- A proposition that holds somewhere and owns a tag of the name `k` does not fit at the rank of
`k`: the tag lives in the registry of rank `k.1`, which the projection below `k.1` forgets. So
such a proposition is the lift of no raw predicate of rank `k.1` (`fits_iff_exists_lift`). -/
theorem not_fits_of_entails_tag {P : IProp I B U} (hP : P ⊢ ∃ c, Registry.tag k c)
    {w : World I B U} (hw : P.holds w) : ¬Fits k.1 P := by
  intro hF
  have hv : ✓ w := P.holds_valid hw
  have hs : ✓ sect k.1 (proj k.1 w) := sect_valid (proj_valid hv)
  obtain ⟨⟨s, x⟩, ht⟩ := Pred.exists_holds.mp (hP _ (hF _ _ hv hs (proj_sect_proj k.1 w).symm hw))
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact Cell.not_tag_ord_unit x h

/-- The enabled tokens of a mask below `b` fit at `b`. -/
theorem fits_ownE (h : NSet.Subset E (cut b)) : Fits b (Registry.ownE (PROP := IProp I B U) E) :=
  fits_ownM (enW_livesBelow h)

/-- The disabled token of a name below `b` fits at `b`. -/
theorem fits_ownD (hk : k.1 < b) : Fits b (Registry.ownD (PROP := IProp I B U) k) :=
  fits_ownM (livesBelow_cell hk k.2 _)

/-- The pending cells of a domain below `b` fit at `b`. -/
theorem fits_pend (h : NSet.Subset S (cut b)) :
    Fits b (Registry.pend (PROP := IProp I B U) S A) :=
  fits_ownM (pendW_livesBelow h)

/-- An invariant in a namespace below `b` fits at `b`, whatever its label. -/
theorem fits_inv (h : NSet.Subset N (cut b)) : Fits b (inv (PROP := IProp I B U) N c) :=
  Fits.exists fun k => fits_pure_sep fun hk => fits_tag (h k hk)

end Atoms

/-! ## World satisfaction and masked updates -/

section WSat

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {b : I} {k : IName I}
  {S E₁ E₂ : NSet (IName I)} {P : IProp I B U}

/-- The entry of world satisfaction of a name below `b` fits at `b`: its decoded label has the
rank `r < b` of the name, so it fits at `Rank.succ r ≤ b`. -/
theorem fits_wsatEntry [Stratified D] (hk : k.1 < b) : Fits b (wsatEntry (dec D) k) := by
  refine Fits.exists fun c => ?_
  by_cases e : c.1 = k.1
  · have hc : Fits b (dec D c) := (fits_dec c).mono (Rank.succ_le_of_lt (e ▸ hk))
    exact (fits_tag hk).sep ((hc.sep (fits_ownD hk)).or
      (fits_ownE (NSet.single_subset (S := cut b) hk)))
  · exact fits_of_forall_not_holds
      (sep_not_holds_of_left fun _ hw => e (rank_eq_of_tag_holds hw)) b

/-- World satisfaction over a domain below `b` fits at `b`. -/
theorem fits_wsat_of [Stratified D] (hS : NSet.Subset S (cut b)) : Fits b (wsat S (dec D)) := by
  rw [wsat_eq]
  exact Fits.exists fun l => fits_pure_sep fun hl =>
    (fits_pend hS).sep (Fits.bigSepL_mem fun _ k hk => fits_wsatEntry (hS k (hl.2 k hk)))

/-- World satisfaction over the cut at `b` fits at `b`. -/
theorem fits_wsat [Stratified D] : Fits b (wsat (cut b) (dec D)) :=
  fits_wsat_of (NSet.Subset.refl _)

/-- A masked update whose world satisfaction, masks and postcondition fit at `b` fits at `b`. -/
theorem fits_fupd_of {S : NSet (IName I)} {d : Label I B U → IProp I B U}
    (hw : Fits b (wsat S d)) (h₁ : NSet.Subset E₁ (cut b)) (h₂ : NSet.Subset E₂ (cut b))
    (hP : Fits b P) : Fits b (fupd S d E₁ E₂ P) :=
  (hw.sep (fits_ownE h₁)).wand (hw.sep ((fits_ownE h₂).sep hP)).bupd

/-- A masked update over the cut at `b`, with masks below `b` and a postcondition that fits at
`b`, fits at `b`. -/
theorem fits_fupd [Stratified D] (h₁ : NSet.Subset E₁ (cut b)) (h₂ : NSet.Subset E₂ (cut b))
    (hP : Fits b P) : Fits b (fupd (cut b) (dec D) E₁ E₂ P) :=
  fits_fupd_of fits_wsat h₁ h₂ hP

end WSat

/-! ## Rank inference for masked updates -/

/-- The mask `E` is a set of names of rank below `a`. Instance search finds it for the cut at `a`,
the empty mask, and differences and unions of such masks; other masks need a local instance
(`MaskBelow.mk`). -/
class MaskBelow (E : NSet (IName I)) (a : I) : Prop where
  /-- The mask is contained in the cut. -/
  subset : NSet.Subset E (cut a)

namespace MaskBelow

instance cut (a : I) : MaskBelow (NoStepIndex.cut a) a := ⟨NSet.Subset.refl _⟩

instance empty (a : I) : MaskBelow (NSet.empty : NSet (IName I)) a := ⟨NSet.empty_subset _⟩

instance diff {E F : NSet (IName I)} {a : I} [h : MaskBelow E a] : MaskBelow (NSet.diff E F) a :=
  ⟨(NSet.diff_subset E F).trans h.subset⟩

instance union {E F : NSet (IName I)} {a : I} [hE : MaskBelow E a] [hF : MaskBelow F a] :
    MaskBelow (NSet.union E F) a :=
  ⟨fun k hk => hk.elim (hE.subset k) (hF.subset k)⟩

/-- A mask below `a` is below every rank above `a`. -/
theorem mono {E : NSet (IName I)} {a b : I} [h : MaskBelow E a] (hab : a ≤ b) :
    NSet.Subset E (NoStepIndex.cut b) :=
  h.subset.trans (cut_mono hab)

end MaskBelow

namespace HasRank

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {a r t : I}
  {E₁ E₂ : NSet (IName I)} {P : IProp I B U}

/-- A masked update over the cut at `a` with masks below `a` has the rank of the maximum of `a`
and the rank of its postcondition. -/
instance fupd [Stratified D] [HasRank P r] [MaskBelow E₁ a] [MaskBelow E₂ a]
    [e : RankEq (Rank.max a r) t] : HasRank (NoStepIndex.fupd (cut a) (dec D) E₁ E₂ P) t :=
  ⟨e.eq ▸ fits_fupd_of (fits_wsat_of (cut_mono (Rank.le_max_left a r)))
    (MaskBelow.mono (Rank.le_max_left a r)) (MaskBelow.mono (Rank.le_max_left a r))
    (fits_of_le (Rank.le_max_right a r))⟩

end HasRank

end

end NoStepIndex

end
