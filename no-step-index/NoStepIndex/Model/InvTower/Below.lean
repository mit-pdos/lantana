module

public import NoStepIndex.Model.InvTower.Registry
public import NoStepIndex.Model.Tower.Floor

/-! # What fits over the names below a rank

The invariant machinery over `below b`, the names of rank below `b`, observes only the world
below `b` (`docs/two-foundations.md` §2): the atoms of those names, world satisfaction at a
decoder that fits below `b` (`DecBelow`), and masked updates with masks below `b` (`fits_fupd`).
So a masked update over the names below `b` can be stored in an invariant at `b` or above, and
reused over the names below a larger rank (`fupd_below_mono`). Rank inference extends to masked
updates over `below b` (`HasRank.fupd`), with masks found below `b` by instance search
(`MaskBelow`). Conversely the floor at `r` of a proposition that owns a tag of rank `r` is
`False` (`floor_of_entails_exists_tag`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Reuse over the names below a larger rank -/

section BelowMono

variable {d : Label I B GF U → IProp I B GF} {b b' : I} {E₁ E₂ : NSet (IName I)}
  {P : IProp I B GF}

theorem fupd_below_mono (h : b ≤ b') : fupd (below b) d E₁ E₂ P ⊢ fupd (below b') d E₁ E₂ P :=
  fupd_mono_domain (below_mono h)

end BelowMono

/-! ## The atoms of the registry -/

section Atoms

variable {b : I} {k : IName I} {c : Label I B GF U} {N : NSet (IName I)}

theorem rank_eq_of_tag_holds {w : World I B GF}
    (h : (Registry.tag (PROP := IProp I B GF) k c).holds w) : c.1 = k.1 :=
  (Pred.and_holds.mp h).1.1

theorem fits_tag (hk : k.1 < b) : Fits b (Registry.tag (PROP := IProp I B GF) k c) :=
  fits_pure_and fun (e : c.1 = k.1) => fits_tagAt (e ▸ hk) c.2

/-- The floor at `r` of a proposition that owns a tag of a name of rank `r` is `False`: the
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
  exact (tagAt_not_holds_sect ho).elim

theorem fits_ownD (hk : k.1 < b) : Fits b (Registry.ownD (PROP := IProp I B GF) k) :=
  fits_ownIn (F := Over U RegF) hk _

theorem fits_inv (h : NSet.Subset N (below b)) : Fits b (inv (PROP := IProp I B GF) N c) :=
  Fits.exists fun k => fits_pure_sep fun hk => fits_tag (h k hk)

end Atoms

/-! ## World satisfaction and masked updates -/

section WSat

variable {d : Label I B GF U → IProp I B GF} {D : (r : I) → LabelAt B GF U r → IProp I B GF}
  {b : I} {k : IName I} {S E₁ E₂ : NSet (IName I)} {P : IProp I B GF}

omit [InvIn GF U] in
/-- The decoder `d` fits below `b`: the meaning of every label of a rank below `b` fits at `b`.
It is not monotone in `b`: the labels of the ranks between `b` and a larger rank are not covered.
-/
class DecBelow (d : Label I B GF U → IProp I B GF) (b : I) : Prop where
  /-- The meaning of a label of a rank below `b` fits at `b`. -/
  fits : ∀ c : Label I B GF U, c.1 < b → Fits b (d c)

omit [InvIn GF U] in
theorem DecBelow.dec_of_fits (h : ∀ r x, r < b → Fits b (D r x)) : DecBelow (dec D) b :=
  ⟨fun ⟨r, x⟩ hc => h r x hc⟩

/-- A local bound on the labels of `U'` gives one on their extension by the native labels. -/
theorem DecBelow.extend_of_fits {U' : Type (max u v) → Type (max u v)}
    {D' : (r : I) → LabelAt B GF U' r → IProp I B GF} (h : ∀ r x, r < b → Fits b (D' r x)) :
    DecBelow (dec (WithNative.extend D')) b :=
  DecBelow.dec_of_fits fun r x hr => match x with
    | .inl p => (fits_lift r p).mono (Std.le_of_lt hr)
    | .inr x => h r x hr

omit [InvIn GF U] in
instance DecBelow.of_stratified [Stratified D] : DecBelow (dec D) b :=
  ⟨fun c hc => (fits_dec c).mono (Rank.succ_le_of_lt hc)⟩

theorem fits_wsatEntry [DecBelow d b] (hk : k.1 < b) : Fits b (wsatEntry d k) := by
  refine Fits.exists fun c => ?_
  by_cases e : c.1 = k.1
  · exact (fits_tag hk).sep (((DecBelow.fits c (e ▸ hk)).sep (fits_ownD hk)).or
      (fits_ownE (NSet.single_subset (S := below b) hk)))
  · exact fits_of_forall_not_holds
      (sep_not_holds_of_left fun _ hw => e (rank_eq_of_tag_holds hw)) b

theorem fits_wsat_of_subset [DecBelow d b] (hS : NSet.Subset S (below b)) : Fits b (wsat S d) := by
  unfold wsat
  exact Fits.exists fun l => fits_pure_sep fun hl =>
    (fits_pend hS).sep (Fits.bigSepL_mem fun _ k hk => fits_wsatEntry (hS k (hl.2 k hk)))

theorem fits_wsat [DecBelow d b] : Fits b (wsat (below b) d) :=
  fits_wsat_of_subset (NSet.Subset.refl _)

theorem fits_fupd_of_fits_wsat (hw : Fits b (wsat S d)) (h₁ : NSet.Subset E₁ (below b))
    (h₂ : NSet.Subset E₂ (below b)) (hP : Fits b P) : Fits b (fupd S d E₁ E₂ P) :=
  (hw.sep (fits_ownE h₁)).wand (hw.sep ((fits_ownE h₂).sep hP)).bupd

/-- A masked update over the names below `b`, with masks below `b` and a postcondition that fits
at `b`, fits at `b`. -/
theorem fits_fupd [DecBelow d b] (h₁ : NSet.Subset E₁ (below b)) (h₂ : NSet.Subset E₂ (below b))
    (hP : Fits b P) : Fits b (fupd (below b) d E₁ E₂ P) :=
  fits_fupd_of_fits_wsat fits_wsat h₁ h₂ hP

end WSat

/-! ## Rank inference for masked updates -/

/-- The mask `E` is a set of names of rank below `b`, found by instance search for `below b`, the
empty mask, differences and unions. -/
class MaskBelow (E : NSet (IName I)) (b : I) : Prop where
  /-- The mask is contained in `below b`. -/
  subset : NSet.Subset E (below b)

namespace MaskBelow

instance refl (b : I) : MaskBelow (below b) b := ⟨NSet.Subset.refl _⟩

instance empty (b : I) : MaskBelow (NSet.empty : NSet (IName I)) b := ⟨NSet.empty_subset _⟩

instance diff {E E' : NSet (IName I)} {b : I} [h : MaskBelow E b] :
    MaskBelow (NSet.diff E E') b :=
  ⟨(NSet.diff_subset E E').trans h.subset⟩

instance union {E E' : NSet (IName I)} {b : I} [hE : MaskBelow E b] [hE' : MaskBelow E' b] :
    MaskBelow (NSet.union E E') b :=
  ⟨fun k hk => hk.elim (hE.subset k) (hE'.subset k)⟩

theorem mono {E : NSet (IName I)} {b b' : I} [h : MaskBelow E b] (hb : b ≤ b') :
    NSet.Subset E (NoStepIndex.below b') :=
  h.subset.trans (below_mono hb)

end MaskBelow

namespace HasRank

variable {d : Label I B GF U → IProp I B GF} {b r t : I}
  {E₁ E₂ : NSet (IName I)} {P : IProp I B GF}

instance fupd [DecBelow d b] [HasRank P r] [MaskBelow E₁ b] [MaskBelow E₂ b]
    [e : RankEq (max b r) t] : HasRank (NoStepIndex.fupd (below b) d E₁ E₂ P) t :=
  ⟨e.eq ▸ fits_fupd_of_fits_wsat (fits_wsat.mono Std.left_le_max)
    (MaskBelow.mono Std.left_le_max) (MaskBelow.mono Std.left_le_max)
    (fits_of_le Std.right_le_max)⟩

end HasRank

end NoStepIndex

end
