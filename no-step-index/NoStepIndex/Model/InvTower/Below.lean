import NoStepIndex.Model.InvTower.Registry
import NoStepIndex.Model.Tower.Floor

/-! # What fits over the names below a rank

`below b` is the set of the names of rank below `b` (`Model/InvTower/Registry.lean`). This file
shows that the invariant machinery over the names below `b` only observes the world below `b`
(`docs/two-foundations.md` §2), and mentions no program:

* the registry's atoms of names below `b` (`fits_tag`, `fits_ownE`, `fits_ownD`, `fits_pend`)
  and invariants in a namespace below `b` (`fits_inv`); conversely the floor at `r` of a
  proposition that owns a tag of a name of rank `r` is `False` (`floor_of_entails_exists_tag`);
* world satisfaction over the names below `b` (`fits_wsat`), at a decoder that *fits below `b`*
  (`DecBelow`): the meaning of every label of a rank below `b` fits at `b`. A stratified
  interpretation fits below every rank (`DecBelow.of_stratified`: a label of rank `r < b` fits at
  `Rank.succ r ≤ b`); a decoder that reads a knowledge fits below `b` at a knowledge that fits at
  `b` (`DecBelow.dec_of_fits`);
* masked updates over the names below `b` with masks below `b` (`fits_fupd`).

So a masked update over the names below `b` can be stored in an invariant at `b` or above. It is
then reused over any larger domain (`fupd_mono_domain`, `Model/Inv/FUpd.lean`), in particular
over the names below a larger rank (`fupd_below_mono`).

Finally rank inference (`HasRank`, `Model/Tower/HasRank.lean`) is extended to masked
updates over `below a`: the rank found is the maximum of `a` and the rank of the postcondition,
provided the decoder fits below `a` (`DecBelow`, found for a stratified interpretation) and the
masks are below `a` (`MaskBelow`, found by instance search for the masks built from `below a` by
difference and union; `HasRank.fupd`).

The same for weakest preconditions over the names below a rank is in
`ProgramLogic/Ranks/WeakestPre.lean`. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Reuse over the names below a larger rank -/

section BelowMono

variable {d : Label I B GF U → IProp I B GF} {a b : I} {E₁ E₂ : NSet (IName I)}
  {P : IProp I B GF}

/-- A masked update over the names below a rank is one over the names below any larger rank. -/
theorem fupd_below_mono (h : a ≤ b) : fupd (below a) d E₁ E₂ P ⊢ fupd (below b) d E₁ E₂ P :=
  fupd_mono_domain (below_mono h)

end BelowMono

/-! ## The atoms of the registry -/

section Atoms

variable {b : I} {k : IName I} {c : Label I B GF U} {E S A N : NSet (IName I)}

/-- A tag holds only for a label of the rank of the name. -/
theorem rank_eq_of_tag_holds {w : World I B GF}
    (h : (Registry.tag (PROP := IProp I B GF) k c).holds w) : c.1 = k.1 :=
  (Pred.and_holds.mp h).1.1

/-- The tag of a name below `b` fits at `b`. -/
theorem fits_tag (hk : k.1 < b) : Fits b (Registry.tag (PROP := IProp I B GF) k c) :=
  fits_pure_and fun (e : c.1 = k.1) => fits_tagAt (e ▸ hk) c.2

/-- **The floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`**: the
truncation below `r` erases the cells of rank `r`. -/
theorem floor_of_entails_exists_tag {r : I} {P : IProp I B GF}
    (hP : P ⊢ ∃ (k : IName I) (c : Label I B GF U), ⌜k.1 = r⌝ ∧ Registry.tag k c) :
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
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1
  change (World.point _ _).2 _ ≼ₒ _ at h
  rw [World.point_snd_self, sect_eq_glue, glue_snd_of_not_lt _ _ Std.lt_irrefl] at h
  have h' : Slots.single k.2 (Cell.tag x) ≼ₒ unit :=
    Component.ord_of_inj_ord (B := GF (Carrier B GF k.1)) (by rw [Component.inj_unit]; exact h)
  have h'' := h' k.2
  rw [Slots.single_self] at h''
  exact (Cell.not_tag_ord_unit x h'').elim

/-- The disabled token of a name below `b` fits at `b`. -/
theorem fits_ownD (hk : k.1 < b) : Fits b (Registry.ownD (PROP := IProp I B GF) k) :=
  fits_ownIn (F := Over U RegF) hk _

/-- An invariant in a namespace below `b` fits at `b`, whatever its label. -/
theorem fits_inv (h : NSet.Subset N (below b)) : Fits b (inv (PROP := IProp I B GF) N c) :=
  Fits.exists fun k => fits_pure_sep fun hk => fits_tag (h k hk)

end Atoms

/-! ## World satisfaction and masked updates -/

section WSat

variable {d : Label I B GF U → IProp I B GF} {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
  {b : I} {k : IName I} {S E₁ E₂ : NSet (IName I)} {P : IProp I B GF}

omit [InvIn GF U] in
/-- The decoder `d` fits below `b`: the meaning of every label of a rank below `b` fits at `b`.
This is what world satisfaction over the names below `b` asks of its decoder (`fits_wsat`). A
stratified interpretation `D` (`Model/Ghost/Labels.lean`) gives it for `dec D` at every rank
(`DecBelow.of_stratified`); a decoder that is not stratified, such as one that reads a knowledge
which fits at `b` only, can still fit below `b` (`DecBelow.dec_of_fits`). It is not monotone in
`b`: the labels of the ranks between `b` and a larger rank are not covered. -/
class DecBelow (d : Label I B GF U → IProp I B GF) (b : I) : Prop where
  /-- The meaning of a label of a rank below `b` fits at `b`. -/
  fits : ∀ c : Label I B GF U, c.1 < b → Fits b (d c)

omit [InvIn GF U] in
/-- The decoder `dec D` fits below `b` when the meaning of every name of a rank below `b` fits at
`b`: a native label of a rank `r < b` fits at `r`. -/
theorem DecBelow.dec_of_fits (h : ∀ r u, r < b → Fits b (D r u)) : DecBelow (dec D) b :=
  ⟨fun c hc => by
    obtain ⟨r, p | u⟩ := c
    · exact (fits_lift r p).mono (Std.le_of_lt hc)
    · exact h r u hc⟩

omit [InvIn GF U] in
/-- A stratified interpretation fits below every rank: a label of a rank `r < b` fits at
`Rank.succ r ≤ b` (`fits_dec`). -/
instance DecBelow.of_stratified [Stratified D] : DecBelow (dec D) b :=
  ⟨fun c hc => (fits_dec c).mono (Rank.succ_le_of_lt hc)⟩

/-- The entry of world satisfaction of a name below `b` fits at `b`: its label has the rank of the
name, below `b`. -/
theorem fits_wsatEntry [DecBelow d b] (hk : k.1 < b) : Fits b (wsatEntry d k) := by
  refine Fits.exists fun c => ?_
  by_cases e : c.1 = k.1
  · exact (fits_tag hk).sep (((DecBelow.fits c (e ▸ hk)).sep (fits_ownD hk)).or
      (fits_ownE (NSet.single_subset (S := below b) hk)))
  · exact fits_of_forall_not_holds
      (sep_not_holds_of_left fun _ hw => e (rank_eq_of_tag_holds hw)) b

/-- World satisfaction over a domain below `b` fits at `b`. -/
theorem fits_wsat_of [DecBelow d b] (hS : NSet.Subset S (below b)) : Fits b (wsat S d) := by
  unfold wsat
  exact Fits.exists fun l => fits_pure_sep fun hl =>
    (fits_pend hS).sep (Fits.bigSepL_mem fun _ k hk => fits_wsatEntry (hS k (hl.2 k hk)))

/-- World satisfaction over the names below `b` fits at `b`. -/
theorem fits_wsat [DecBelow d b] : Fits b (wsat (below b) d) :=
  fits_wsat_of (NSet.Subset.refl _)

/-- A masked update whose world satisfaction, masks and postcondition fit at `b` fits at `b`. -/
theorem fits_fupd_of (hw : Fits b (wsat S d)) (h₁ : NSet.Subset E₁ (below b))
    (h₂ : NSet.Subset E₂ (below b)) (hP : Fits b P) : Fits b (fupd S d E₁ E₂ P) :=
  (hw.sep (fits_ownE h₁)).wand (hw.sep ((fits_ownE h₂).sep hP)).bupd

/-- A masked update over the names below `b`, with masks below `b` and a postcondition that fits
at `b`, fits at `b`. -/
theorem fits_fupd [DecBelow d b] (h₁ : NSet.Subset E₁ (below b)) (h₂ : NSet.Subset E₂ (below b))
    (hP : Fits b P) : Fits b (fupd (below b) d E₁ E₂ P) :=
  fits_fupd_of fits_wsat h₁ h₂ hP

end WSat

/-! ## Rank inference for masked updates -/

/-- The mask `E` is a set of names of rank below `a`. Instance search finds it for `below a`,
the empty mask, and differences and unions of such masks; other masks need a local instance
(`MaskBelow.mk`). -/
class MaskBelow (E : NSet (IName I)) (a : I) : Prop where
  /-- The mask is contained in `below a`. -/
  subset : NSet.Subset E (below a)

namespace MaskBelow

/-- The mask `below a` is below `a`. -/
instance refl (a : I) : MaskBelow (below a) a := ⟨NSet.Subset.refl _⟩

/-- The empty mask is below every rank. -/
instance empty (a : I) : MaskBelow (NSet.empty : NSet (IName I)) a := ⟨NSet.empty_subset _⟩

/-- A difference of a mask below `a` is below `a`. -/
instance diff {E F : NSet (IName I)} {a : I} [h : MaskBelow E a] : MaskBelow (NSet.diff E F) a :=
  ⟨(NSet.diff_subset E F).trans h.subset⟩

/-- The union of two masks below `a` is below `a`. -/
instance union {E F : NSet (IName I)} {a : I} [hE : MaskBelow E a] [hF : MaskBelow F a] :
    MaskBelow (NSet.union E F) a :=
  ⟨fun k hk => hk.elim (hE.subset k) (hF.subset k)⟩

/-- A mask below `a` is below every rank above `a`. -/
theorem mono {E : NSet (IName I)} {a b : I} [h : MaskBelow E a] (hab : a ≤ b) :
    NSet.Subset E (NoStepIndex.below b) :=
  h.subset.trans (below_mono hab)

end MaskBelow

namespace HasRank

variable {d : Label I B GF U → IProp I B GF} {a r t : I}
  {E₁ E₂ : NSet (IName I)} {P : IProp I B GF}

/-- A masked update over the names below `a`, at a decoder that fits below `a`, with masks below
`a`, has the rank of the maximum of `a` and the rank of its postcondition. -/
instance fupd [DecBelow d a] [HasRank P r] [MaskBelow E₁ a] [MaskBelow E₂ a]
    [e : RankEq (max a r) t] : HasRank (NoStepIndex.fupd (below a) d E₁ E₂ P) t :=
  ⟨e.eq ▸ fits_fupd_of (fits_wsat.mono Std.left_le_max)
    (MaskBelow.mono Std.left_le_max) (MaskBelow.mono Std.left_le_max)
    (fits_of_le Std.right_le_max)⟩

end HasRank

end

end NoStepIndex

end
